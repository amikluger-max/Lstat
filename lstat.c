/*
 * lstat - ultra-light live battery + system monitor for Debian live USB
 *
 * - Pure C, libc only. No ncurses, no stdio, no malloc.
 * - All /proc and /sys files are opened ONCE; each refresh is a handful of pread() calls.
 * - One write() per frame. Zero disk writes (safe for a USB stick, works with toram).
 *
 * Build:
 *   gcc -Os -s -flto -fno-asynchronous-unwind-tables -fno-stack-protector \
 *       -Wl,--gc-sections -o lstat lstat.c
 *
 * Usage:
 *   ./lstat            live view, 1 s refresh
 *   ./lstat -i 500     refresh every 500 ms (min 100)
 *   ./lstat -1         print one frame and exit (also automatic when piped)
 *   q or Ctrl-C        quit
 */
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <string.h>
#include <sys/statfs.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#define NA   INT64_MIN
#define MAXC 64
#define MAXZ 16
#define MAXB 2

#define C0 "\033[0m"
#define CB "\033[1;36m"
#define CG "\033[32m"
#define CY "\033[33m"
#define CR "\033[31m"
#define CD "\033[2m"

/* ---------- output buffer (one write per frame) ---------- */
static char ob[16384];
static int on, live;

static void pc(char c) { if (on < (int)sizeof ob) ob[on++] = c; }
static void ps(const char *s) { while (*s) pc(*s++); }
static void pw(uint64_t v, int w) {
    char t[20]; int i = 0;
    do { t[i++] = '0' + v % 10; v /= 10; } while (v);
    for (int k = i; k < w; k++) pc(' ');
    while (i) pc(t[--i]);
}
static void pu(uint64_t v) { pw(v, 0); }
/* v is value * 10^dec */
static void pf(int64_t v, int dec) {
    if (v < 0) { pc('-'); v = -v; }
    uint64_t p = 1;
    for (int i = 0; i < dec; i++) p *= 10;
    pu((uint64_t)v / p);
    if (dec) {
        pc('.');
        uint64_t f = (uint64_t)v % p;
        for (uint64_t q = p / 10; q; q /= 10) pc('0' + f / q % 10);
    }
}
static void ph(uint64_t b) {                  /* human bytes */
    const char *u = " KMGT";
    uint64_t t = b * 10; int i = 0;
    while (t >= 10240 && i < 4) { t /= 1024; i++; }
    if (!i) { pu(b); pc('B'); } else { pf((int64_t)t, 1); pc(u[i]); }
}
static void nl(void) { if (live) ps("\033[K"); pc('\n'); }
static void pp(int p) { pw(p / 10, 3); pc('.'); pc('0' + p % 10); pc('%'); }
static void pdur(uint64_t m) {
    if (m >= 1440) { pu(m / 1440); ps("d "); }
    pu(m / 60 % 24); ps("h ");
    if (m % 60 < 10) pc('0');
    pu(m % 60); pc('m');
}
static void bar(int p, int inv) {             /* p in tenths of percent */
    if (p < 0) p = 0;
    if (p > 1000) p = 1000;
    int bad = inv ? 1000 - p : p;
    ps(bad >= 850 ? CR : bad >= 600 ? CY : CG);
    pc('[');
    int n = (p * 20 + 500) / 1000;
    for (int i = 0; i < 20; i++) pc(i < n ? '#' : '.');
    pc(']');
    ps(C0);
}
static void flush_out(void) {
    int o = 0;
    while (o < on) {
        ssize_t w = write(1, ob + o, on - o);
        if (w < 0) { if (errno == EINTR) continue; break; }
        o += (int)w;
    }
    on = 0;
}

/* ---------- file helpers ---------- */
static int op(int dfd, const char *p) { return openat(dfd, p, O_RDONLY | O_CLOEXEC); }
static ssize_t rd(int fd, char *b, size_t n) {
    if (fd < 0) return -1;
    ssize_t r = pread(fd, b, n - 1, 0);
    if (r < 0) return -1;
    b[r] = 0;
    return r;
}
static int64_t num(const char *s) {
    while (*s == ' ') s++;
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    int64_t v = 0;
    while (*s >= '0' && *s <= '9') v = v * 10 + (*s++ - '0');
    return neg ? -v : v;
}
static int64_t rdn(int fd, int64_t def) {
    char b[32];
    return rd(fd, b, sizeof b) > 0 ? num(b) : def;
}
static void mkp(char *o, const char *pre, int n, const char *post) {
    while (*pre) *o++ = *pre++;
    char t[8]; int i = 0;
    do { t[i++] = '0' + n % 10; n /= 10; } while (n);
    while (i) *o++ = t[--i];
    while (*post) *o++ = *post++;
    *o = 0;
}

static volatile sig_atomic_t quit;
static void onsig(int s) { (void)s; quit = 1; }

static uint64_t now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

/* ---------- power supply ---------- */
enum { F_CAP, F_STAT, F_EN, F_EF, F_ED, F_PW, F_CH, F_CF, F_CD, F_CUR, F_V, F_CYC, F_TMP, F_N };
static const char *fname[F_N] = {
    "capacity", "status", "energy_now", "energy_full", "energy_full_design",
    "power_now", "charge_now", "charge_full", "charge_full_design",
    "current_now", "voltage_now", "cycle_count", "temp"
};
typedef struct { int f[F_N]; char name[24]; } Bat;
static Bat bat[MAXB];
static int nb, fd_ac = -1;

static void find_power(void) {
    int pd = open("/sys/class/power_supply", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (pd < 0) return;
    DIR *d = fdopendir(pd);
    if (!d) { close(pd); return; }
    struct dirent *e;
    while ((e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        int sd = openat(pd, e->d_name, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        if (sd < 0) continue;
        char b[16] = {0};
        int t = op(sd, "type");
        rd(t, b, sizeof b);
        if (t >= 0) close(t);
        if (!memcmp(b, "Battery", 7) && nb < MAXB) {
            char sc[16] = {0};
            int s = op(sd, "scope");                /* skip wireless mice etc. */
            rd(s, sc, sizeof sc);
            if (s >= 0) close(s);
            if (memcmp(sc, "Device", 6)) {
                Bat *x = &bat[nb++];
                for (int i = 0; i < F_N; i++) x->f[i] = op(sd, fname[i]);
                int k = 0;
                while (e->d_name[k] && k < 23) { x->name[k] = e->d_name[k]; k++; }
                x->name[k] = 0;
            }
        } else if (fd_ac < 0 && !memcmp(b, "Mains", 5)) {
            fd_ac = op(sd, "online");
        }
        close(sd);
    }
    closedir(d);
}

static void show_bat(const Bat *b) {
    char st[24]; st[0] = 0;
    rd(b->f[F_STAT], st, sizeof st);
    for (char *q = st; *q; q++) if (*q == '\n') { *q = 0; break; }

    int64_t cap = rdn(b->f[F_CAP], NA), v = rdn(b->f[F_V], NA);
    int64_t en = rdn(b->f[F_EN], NA), ef = rdn(b->f[F_EF], NA), ed = rdn(b->f[F_ED], NA);
    int64_t pwr = rdn(b->f[F_PW], NA);
    if (en == NA && v != NA) {                      /* charge-based (uAh) -> uWh */
        int64_t a = rdn(b->f[F_CH], NA), c = rdn(b->f[F_CF], NA), d = rdn(b->f[F_CD], NA);
        if (a != NA) en = a * v / 1000000;
        if (c != NA) ef = c * v / 1000000;
        if (d != NA) ed = d * v / 1000000;
    }
    if (pwr == NA) {
        int64_t cu = rdn(b->f[F_CUR], NA);
        if (cu != NA && v != NA) pwr = cu * v / 1000000;
    }
    if (pwr != NA && pwr < 0) pwr = -pwr;
    if (cap == NA && en != NA && ef > 0) cap = en * 100 / ef;

    int dis = !memcmp(st, "Discharging", 11), chg = !memcmp(st, "Charging", 8);

    ps(" "); ps(CB); ps("BAT "); ps(b->name); ps(C0); pc(' ');
    if (cap != NA) { bar((int)cap * 10, 1); pc(' '); pp((int)cap * 10); } else ps("n/a");
    pc(' '); ps(dis ? CY : chg ? CG : CD); ps(st[0] ? st : "Unknown"); ps(C0);
    nl();

    ps("   ");
    if (pwr != NA) { ps("Power "); pf(pwr / 10000, 2); ps(" W  "); }
    if (v != NA)   { ps("Volt ");  pf(v / 10000, 2);   ps(" V  "); }
    int64_t t = rdn(b->f[F_TMP], NA);
    if (t != NA)   { ps("Temp ");  pf(t, 1);           ps("C"); }
    nl();

    ps("   ");
    if (pwr > 0 && en != NA) {
        if (dis) { ps("Left "); pdur((uint64_t)(en * 60 / pwr)); ps("  "); }
        else if (chg && ef != NA && ef > en) { ps("Full in "); pdur((uint64_t)((ef - en) * 60 / pwr)); ps("  "); }
    }
    if (en != NA && ef != NA) { ps("Energy "); pf(en / 10000, 2); pc('/'); pf(ef / 10000, 2); ps(" Wh  "); }
    if (ef > 0 && ed > 0) { ps("Health "); pf(ef * 1000 / ed, 1); ps("%  "); }
    int64_t cy = rdn(b->f[F_CYC], NA);
    if (cy > 0) { ps("Cycles "); pu((uint64_t)cy); }
    nl();
}

/* ---------- CPU ---------- */
static int fd_stat = -1, fd_mem = -1, fd_net = -1, fd_up = -1, fd_load = -1;
static char sbuf[32768], mbuf[8192], nbuf[16384];
static uint64_t pt[MAXC + 1], pi[MAXC + 1];
static int ncpu, cpu_pct[MAXC + 1];

static void cpu_update(void) {
    if (rd(fd_stat, sbuf, sizeof sbuf) <= 0) return;
    char *p = sbuf;
    while (p[0] == 'c' && p[1] == 'p' && p[2] == 'u') {
        char *q = p + 3; int idx;
        if (*q == ' ') idx = 0;
        else { int k = 0; while (*q >= '0' && *q <= '9') k = k * 10 + (*q++ - '0'); idx = k + 1; }
        uint64_t f[8] = {0};
        for (int i = 0; i < 8; i++) {
            while (*q == ' ') q++;
            uint64_t v = 0;
            while (*q >= '0' && *q <= '9') v = v * 10 + (*q++ - '0');
            f[i] = v;
        }
        uint64_t tot = 0;
        for (int i = 0; i < 8; i++) tot += f[i];
        uint64_t idle = f[3] + f[4];
        if (idx <= MAXC) {
            uint64_t dt = tot - pt[idx], di = idle - pi[idx];
            cpu_pct[idx] = (dt && di <= dt) ? (int)((dt - di) * 1000 / dt) : 0;
            pt[idx] = tot; pi[idx] = idle;
            if (idx > ncpu) ncpu = idx;
        }
        while (*p && *p != '\n') p++;
        if (*p) p++;
    }
}

/* ---------- memory ---------- */
static uint64_t mt, ma, swt, swf, shm;
static void mem_update(void) {
    if (rd(fd_mem, mbuf, sizeof mbuf) <= 0) return;
    char *p = mbuf;
    while (*p) {
        if      (!memcmp(p, "MemTotal:", 9))      mt  = (uint64_t)num(p + 9);
        else if (!memcmp(p, "MemAvailable:", 13)) ma  = (uint64_t)num(p + 13);
        else if (!memcmp(p, "SwapTotal:", 10))    swt = (uint64_t)num(p + 10);
        else if (!memcmp(p, "SwapFree:", 9))      swf = (uint64_t)num(p + 9);
        else if (!memcmp(p, "Shmem:", 6))         shm = (uint64_t)num(p + 6);
        while (*p && *p != '\n') p++;
        if (*p) p++;
    }
}

/* ---------- network ---------- */
static uint64_t prx, ptx, rxr, txr, pnet_t;
static void net_update(uint64_t t_ms) {
    uint64_t rx = 0, tx = 0;
    if (rd(fd_net, nbuf, sizeof nbuf) > 0) {
        char *p = nbuf;
        for (int h = 0; h < 2; h++) { while (*p && *p != '\n') p++; if (*p) p++; }
        while (*p) {
            while (*p == ' ') p++;
            char *name = p;
            while (*p && *p != ':' && *p != '\n') p++;
            if (*p == ':') {
                int lo = (p - name == 2 && name[0] == 'l' && name[1] == 'o');
                p++;
                uint64_t f[9];
                for (int i = 0; i < 9; i++) {
                    while (*p == ' ') p++;
                    uint64_t v = 0;
                    while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0');
                    f[i] = v;
                }
                if (!lo) { rx += f[0]; tx += f[8]; }
            }
            while (*p && *p != '\n') p++;
            if (*p) p++;
        }
    }
    if (pnet_t && t_ms > pnet_t) {
        uint64_t dt = t_ms - pnet_t;
        rxr = rx >= prx ? (rx - prx) * 1000 / dt : 0;
        txr = tx >= ptx ? (tx - ptx) * 1000 / dt : 0;
    }
    prx = rx; ptx = tx; pnet_t = t_ms;
}

/* ---------- temps / freq ---------- */
static int fz[MAXZ], nz, ff[MAXC], nf;
static void open_sensors(void) {
    char p[64];
    int td = open("/sys/class/thermal", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (td >= 0) {
        for (int i = 0; i < MAXZ; i++) {
            mkp(p, "thermal_zone", i, "/temp");
            int fd = op(td, p);
            if (fd >= 0) fz[nz++] = fd;
        }
        close(td);
    }
    int cd = open("/sys/devices/system/cpu", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (cd >= 0) {
        for (int i = 0; i < MAXC; i++) {
            mkp(p, "cpu", i, "/cpufreq/scaling_cur_freq");
            int fd = op(cd, p);
            if (fd >= 0) ff[nf++] = fd;
        }
        close(cd);
    }
}

/* ---------- storage ---------- */
static void disk_line(const char *label, const char *path, const char *alt) {
    struct statfs s;
    if (statfs(path, &s) && (!alt || statfs(alt, &s))) return;
    uint64_t tot = (uint64_t)s.f_blocks * s.f_bsize;
    uint64_t fr = (uint64_t)s.f_bavail * s.f_bsize;
    if (!tot) return;
    uint64_t used = tot - (uint64_t)s.f_bfree * s.f_bsize;
    (void)fr;
    int p = (int)(used * 1000 / tot);
    ps(" "); ps(CB); ps(label); ps(C0); pc(' ');
    bar(p, 0); pc(' '); pp(p); pc(' ');
    ph(used); pc('/'); ph(tot);
    nl();
}

/* ---------- render ---------- */
static void render(int ms) {
    char b[64];
    if (live) ps("\033[H");

    /* header */
    ps(" "); ps(CB); ps("LIVE MONITOR"); ps(C0);
    if (rd(fd_up, b, sizeof b) > 0) { ps("  up "); pdur((uint64_t)num(b) / 60); }
    if (rd(fd_load, b, sizeof b) > 0) {
        int sp = 0, k = 0;
        ps("  load ");
        while (b[k] && sp < 3) { if (b[k] == ' ') sp++; if (sp < 3) pc(b[k]); k++; }
    }
    nl();

    /* power */
    if (!nb) { ps(" "); ps(CD); ps("No battery detected (desktop / VM?)"); ps(C0); nl(); }
    for (int i = 0; i < nb; i++) show_bat(&bat[i]);
    if (fd_ac >= 0) {
        int64_t on_ = rdn(fd_ac, NA);
        ps("   AC: "); ps(on_ == 1 ? CG "online" C0 : CY "offline" C0); nl();
    }

    /* cpu */
    ps(" "); ps(CB); ps("CPU "); ps(C0); pc(' ');
    bar(cpu_pct[0], 0); pc(' '); pp(cpu_pct[0]);
    uint64_t sum = 0; int k = 0;
    for (int i = 0; i < nf; i++) { int64_t f = rdn(ff[i], NA); if (f > 0) { sum += (uint64_t)f; k++; } }
    if (k) { ps("  "); pu(sum / k / 1000); ps(" MHz"); }
    int64_t tmax = 0;
    for (int i = 0; i < nz; i++) { int64_t t = rdn(fz[i], NA); if (t > tmax) tmax = t; }
    if (tmax > 0) { ps("  "); ps(tmax >= 85000 ? CR : tmax >= 70000 ? CY : CG); pf(tmax / 100, 1); ps("C" C0); }
    nl();
    ps("  ");
    for (int c = 1; c <= ncpu && c <= 32; c++) {
        int p = cpu_pct[c] / 10;
        ps(p >= 85 ? CR : p >= 60 ? CY : CG);
        pw((uint64_t)p, 4);
        ps(C0);
        if (c % 16 == 0 && c < ncpu) { nl(); ps("  "); }
    }
    nl();

    /* memory */
    if (mt) {
        uint64_t used = mt - ma;
        int p = (int)(used * 1000 / mt);
        ps(" "); ps(CB); ps("MEM "); ps(C0); pc(' ');
        bar(p, 0); pc(' '); pp(p); pc(' ');
        pu(used / 1024); pc('/'); pu(mt / 1024); ps(" MiB");
        ps("  shm "); pu(shm / 1024); pc('M');
        nl();
        ps(" "); ps(CB); ps("SWAP"); ps(C0); pc(' ');
        if (swt) {
            int sp = (int)((swt - swf) * 1000 / swt);
            bar(sp, 0); pc(' '); pp(sp); pc(' ');
            pu((swt - swf) / 1024); pc('/'); pu(swt / 1024); ps(" MiB");
        } else { ps(CD); ps("off"); ps(C0); }
        nl();
    }

    /* storage: in live mode '/' is usually a RAM overlay, medium = the USB stick */
    disk_line("ROOT", "/", 0);
    disk_line("USB ", "/run/live/medium", "/lib/live/mount/medium");

    /* net */
    ps(" "); ps(CB); ps("NET "); ps(C0); ps("  down "); ph(rxr); ps("/s   up "); ph(txr); ps("/s");
    nl();

    ps(" "); ps(CD); ps("q quit  |  every "); pu((uint64_t)ms); ps(" ms"); ps(C0);
    nl();
    if (live) ps("\033[J");
    flush_out();
}

/* ---------- loop ---------- */
static int raw;
static void wait_ms(uint64_t ms) {
    struct pollfd p = { .fd = 0, .events = POLLIN };
    uint64_t end = now_ms() + ms;
    for (;;) {
        uint64_t n = now_ms();
        if (quit || n >= end) return;
        int r = poll(&p, raw ? 1 : 0, (int)(end - n));
        if (r > 0) {
            char c[16];
            ssize_t k = read(0, c, sizeof c);
            if (k <= 0) { raw = 0; continue; }
            for (ssize_t i = 0; i < k; i++) if (c[i] == 'q' || c[i] == 'Q') quit = 1;
        }
    }
}

int main(int argc, char **argv) {
    int ms = 1000, once = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-1")) once = 1;
        else if (!strcmp(argv[i], "-i") && i + 1 < argc) ms = (int)num(argv[++i]);
        else { static const char u[] = "usage: lstat [-i ms] [-1]\n"; if (write(2, u, sizeof u - 1) < 0) {} return 1; }
    }
    if (ms < 100) ms = 100;
    live = isatty(1) && !once;

    fd_stat = open("/proc/stat", O_RDONLY | O_CLOEXEC);
    fd_mem  = open("/proc/meminfo", O_RDONLY | O_CLOEXEC);
    fd_net  = open("/proc/net/dev", O_RDONLY | O_CLOEXEC);
    fd_up   = open("/proc/uptime", O_RDONLY | O_CLOEXEC);
    fd_load = open("/proc/loadavg", O_RDONLY | O_CLOEXEC);
    find_power();
    open_sensors();

    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = onsig;                      /* no SA_RESTART: poll() wakes up */
    sigaction(SIGINT, &sa, 0);
    sigaction(SIGTERM, &sa, 0);
    sigaction(SIGHUP, &sa, 0);

    struct termios old, nw;
    if (live && tcgetattr(0, &old) == 0) {
        nw = old;
        nw.c_lflag &= ~(tcflag_t)(ICANON | ECHO);
        nw.c_cc[VMIN] = 1; nw.c_cc[VTIME] = 0;
        tcsetattr(0, TCSANOW, &nw);
        raw = 1;
    }
    if (live) { ps("\033[?1049h\033[?25l"); flush_out(); }

    /* prime counters so the first frame shows real deltas */
    cpu_update(); net_update(now_ms());
    wait_ms(once ? 300 : 250);

    uint64_t next = now_ms();
    do {
        uint64_t t = now_ms();
        cpu_update(); mem_update(); net_update(t);
        render(ms);
        if (once) break;
        next += (uint64_t)ms;
        uint64_t n = now_ms();
        if (next > n) wait_ms(next - n); else next = n;
    } while (!quit);

    if (live) { ps("\033[?25h\033[?1049l"); flush_out(); }
    if (raw) tcsetattr(0, TCSANOW, &old);
    return 0;
}
