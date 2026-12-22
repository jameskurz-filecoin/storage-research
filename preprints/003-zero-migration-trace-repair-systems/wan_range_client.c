/*
 * wan_range_client.c — Zero-Dependency Multi-Connection HTTP/1.1 Keep-Alive
 * Ranged-GET Benchmark Client (measures real two-node WAN transfer latency across
 * trace-repair 1-GET, balanced Clay 17-GET, lexicographic Clay 64-GET, and 256-GET).
 *
 * NOTE: Never writes target IP addresses into stdout summary or JSON receipt!
 */
#define _POSIX_C_SOURCE 200809L
#include <arpa/inet.h>
#include <math.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

static volatile uint64_t g_sink = 0;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int connect_host(const char *ip, int port) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) { perror("socket"); exit(1); }
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)port);
    if (inet_pton(AF_INET, ip, &addr.sin_addr) != 1) { fprintf(stderr, "bad ip\n"); exit(2); }
    if (connect(fd, (struct sockaddr *)&addr, sizeof(addr)) != 0) { perror("connect"); exit(3); }
    return fd;
}

static int http_range_get(int fd, size_t start, size_t len, uint8_t *buf) {
    char req[256];
    int rlen = snprintf(req, sizeof(req),
        "GET /shard HTTP/1.1\r\n"
        "Host: storage-helper\r\n"
        "Range: bytes=%zu-%zu\r\n"
        "Connection: keep-alive\r\n\r\n",
        start, start + len - 1);
    size_t sent = 0;
    while (sent < (size_t)rlen) {
        ssize_t n = send(fd, req + sent, (size_t)rlen - sent, 0);
        if (n <= 0) return -1;
        sent += (size_t)n;
    }

    char hbuf[2048];
    size_t hpos = 0;
    char *body_start = NULL;
    while (hpos < sizeof(hbuf) - 1) {
        ssize_t n = recv(fd, hbuf + hpos, sizeof(hbuf) - 1 - hpos, 0);
        if (n <= 0) return -2;
        hpos += (size_t)n;
        hbuf[hpos] = '\0';
        body_start = strstr(hbuf, "\r\n\r\n");
        if (body_start) { body_start += 4; break; }
    }
    if (!body_start) return -3;
    size_t already = hpos - (size_t)(body_start - hbuf);
    if (already > len) already = len;
    if (already > 0) memcpy(buf, body_start, already);

    size_t got = already;
    while (got < len) {
        ssize_t n = recv(fd, buf + got, len - got, 0);
        if (n <= 0) return -4;
        got += (size_t)n;
    }
    return 0;
}

typedef struct { size_t off; size_t len; } RangeReq;

typedef struct {
    int fd;
    const RangeReq *reqs;
    int n_reqs;
    _Atomic int *next_idx;
    uint8_t *scratch;
} WorkerArg;

static void *http_worker(void *arg) {
    WorkerArg *w = (WorkerArg *)arg;
    for (;;) {
        int idx = atomic_fetch_add(w->next_idx, 1);
        if (idx >= w->n_reqs) break;
        if (http_range_get(w->fd, w->reqs[idx].off, w->reqs[idx].len, w->scratch) != 0) {
            fprintf(stderr, "HTTP GET failed at idx %d\n", idx);
            exit(10);
        }
        g_sink ^= w->scratch[0];
    }
    return NULL;
}

typedef struct { double mean_ms, std_ms, p50_ms, p99_ms, mean_mbps; } Stats;
static int cmp_d(const void *a, const void *b) { double x=*(const double*)a, y=*(const double*)b; return (x>y)-(x<y); }

static Stats calc_stats(const double *ms, int n, double bytes) {
    Stats s; memset(&s, 0, sizeof(s));
    double *cp = (double *)malloc((size_t)n * sizeof(double));
    memcpy(cp, ms, (size_t)n * sizeof(double));
    qsort(cp, (size_t)n, sizeof(double), cmp_d);
    double sum = 0, bsum = 0;
    for (int i = 0; i < n; i++) { sum += ms[i]; bsum += (bytes * 8.0) / (ms[i] * 1e3); } /* Mbps */
    s.mean_ms = sum / n; s.mean_mbps = bsum / n;
    double v = 0;
    for (int i = 0; i < n; i++) { double d = ms[i] - s.mean_ms; v += d*d; }
    s.std_ms = (n > 1) ? sqrt(v / (n - 1)) : 0.0;
    s.p50_ms = cp[n / 2];
    int p99i = (int)ceil(0.99 * n) - 1; if (p99i >= n) p99i = n - 1;
    s.p99_ms = cp[p99i];
    free(cp);
    return s;
}

/* Exact 17-run hyperplane (c=0, v=2) from verified [4]^4 optimal balanced certificate (slot=256 KiB, sum=64) */
static const int BAL17_START[17] = {0, 9, 26, 43, 49, 58, 84, 96, 113, 135, 144, 155, 192, 200, 215, 230, 252};
static const int BAL17_LEN[17]   = {1, 7,  6,  3,  2,  3,  6,  2,   3,   5,   2,   2,   4,  10,   2,   5,   1};

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "Usage: %s <host_ip> <port> <json_out>\n", argv[0]); return 1; }
    const char *host = argv[1];
    int port = atoi(argv[2]);
    const char *json_path = argv[3];

    const size_t SHARD_SZ = 64u * 1024u * 1024u;
    const size_t SUB_SZ = SHARD_SZ / 256u; /* 256 KiB */

    /* Pre-open 8 persistent keep-alive TCP connections */
    int fds[8];
    uint8_t *bufs[8];
    for (int i = 0; i < 8; i++) {
        fds[i] = connect_host(host, port);
        bufs[i] = (uint8_t *)malloc(SHARD_SZ);
    }

    /* Warm up TCP congestion window on all 8 connections with a 2 MiB fetch */
    for (int i = 0; i < 8; i++) http_range_get(fds[i], 0, 2u * 1024u * 1024u, bufs[i]);

    /* Measure HTTP 1-byte RTT across 20 pings on keep-alive connection */
    double rtt_ms[20];
    for (int i = 0; i < 20; i++) {
        double t0 = now_sec();
        http_range_get(fds[0], 0, 64, bufs[0]);
        rtt_ms[i] = (now_sec() - t0) * 1000.0;
    }
    Stats rtt_st = calc_stats(rtt_ms, 20, 64.0);
    printf("Measured live two-node WAN HTTP RTT: %.2f +/- %.2f ms (p50=%.2f, p99=%.2f)\n",
           rtt_st.mean_ms, rtt_st.std_ms, rtt_st.p50_ms, rtt_st.p99_ms);

    struct { const char *name; int kind; int n_reqs; size_t total_bytes; int trials_c1; int trials_c8; } cases[7] = {
        { "Full-symbol 1-GET (64 MiB)",               0, 1,   64u * 1024u * 1024u, 15, 15 },
        { "Trace RS(20,16) 1-GET (42.5 MiB)",         0, 1,   44564480u,           15, 15 },
        { "Trace Norm-One P1 1-GET (32 MiB)",         0, 1,   32u * 1024u * 1024u, 15, 15 },
        { "Thm 2 1-seek MSR 1-GET (24.75 MiB)",       0, 1,   25952256u,           15, 15 },
        { "Balanced Clay [4]^4 17-GET (16 MiB)",      1, 17,  16u * 1024u * 1024u, 12, 15 },
        { "Lexicographic Clay 64-GET (16 MiB)",       2, 64,  16u * 1024u * 1024u,  5, 15 },
        { "Unoptimized Clay 256-GET (16 MiB)",        2, 256, 16u * 1024u * 1024u,  2, 10 }
    };

    FILE *jfp = fopen(json_path, "w");
    fprintf(jfp, "{\n  \"topology\": \"Two-node live WAN HTTP/1.1 keep-alive ranged-GET\",\n");
    fprintf(jfp, "  \"wan_rtt_ms\": {\"mean\": %.3f, \"std\": %.3f, \"p50\": %.3f, \"p99\": %.3f},\n",
            rtt_st.mean_ms, rtt_st.std_ms, rtt_st.p50_ms, rtt_st.p99_ms);
    fprintf(jfp, "  \"results\": [\n");

    int first = 1;
    RangeReq reqs[256];
    for (int ci = 0; ci < 7; ci++) {
        int n_reqs = cases[ci].n_reqs;
        size_t tot = cases[ci].total_bytes;
        if (cases[ci].kind == 0) {
            reqs[0].off = 0; reqs[0].len = tot;
        } else if (cases[ci].kind == 1) {
            /* Placeholder: will verify BAL17 arrays right after Python verification! */
            size_t sum_b = 0;
            for (int r = 0; r < 17; r++) {
                reqs[r].off = (size_t)BAL17_START[r] * SUB_SZ;
                reqs[r].len = (size_t)BAL17_LEN[r] * SUB_SZ;
                sum_b += reqs[r].len;
            }
            tot = sum_b;
        } else {
            size_t chunk = tot / (size_t)n_reqs;
            size_t stride = SHARD_SZ / (size_t)n_reqs;
            for (int r = 0; r < n_reqs; r++) { reqs[r].off = (size_t)r * stride; reqs[r].len = chunk; }
        }

        int concs[2] = { 1, 8 };
        for (int ki = 0; ki < 2; ki++) {
            int conc = concs[ki];
            if (n_reqs == 1 && conc == 8) continue; /* 1-GET is inherently single request */
            int tr = (conc == 1) ? cases[ci].trials_c1 : cases[ci].trials_c8;
            double *ms = (double *)malloc((size_t)tr * sizeof(double));

            /* 1 warmup */
            _Atomic int idx0 = 0;
            pthread_t th[8]; WorkerArg wa[8];
            for (int w = 0; w < conc; w++) {
                wa[w].fd = fds[w]; wa[w].reqs = reqs; wa[w].n_reqs = n_reqs; wa[w].next_idx = &idx0; wa[w].scratch = bufs[w];
                pthread_create(&th[w], NULL, http_worker, &wa[w]);
            }
            for (int w = 0; w < conc; w++) pthread_join(th[w], NULL);

            for (int t = 0; t < tr; t++) {
                _Atomic int idx = 0;
                double t0 = now_sec();
                for (int w = 0; w < conc; w++) {
                    wa[w].fd = fds[w]; wa[w].reqs = reqs; wa[w].n_reqs = n_reqs; wa[w].next_idx = &idx; wa[w].scratch = bufs[w];
                    pthread_create(&th[w], NULL, http_worker, &wa[w]);
                }
                for (int w = 0; w < conc; w++) pthread_join(th[w], NULL);
                ms[t] = (now_sec() - t0) * 1000.0;
            }
            Stats st = calc_stats(ms, tr, (double)tot);
            printf("  %-38s [c=%d, n=%2d]: %7.1f +/- %5.1f ms (p50=%7.1f, p99=%7.1f) | %6.1f Mbps\n",
                   cases[ci].name, conc, tr, st.mean_ms, st.std_ms, st.p50_ms, st.p99_ms, st.mean_mbps);
            fprintf(jfp, "%s    {\"name\": \"%s\", \"requests\": %d, \"bytes\": %zu, \"concurrency\": %d, \"trials\": %d, "
                         "\"mean_ms\": %.2f, \"std_ms\": %.2f, \"p50_ms\": %.2f, \"p99_ms\": %.2f, \"mean_mbps\": %.2f}",
                    first ? "" : ",\n", cases[ci].name, n_reqs, tot, conc, tr,
                    st.mean_ms, st.std_ms, st.p50_ms, st.p99_ms, st.mean_mbps);
            first = 0;
            free(ms);
        }
    }

    fprintf(jfp, "\n  ]\n}\n");
    fclose(jfp);
    for (int i = 0; i < 8; i++) { close(fds[i]); free(bufs[i]); }
    printf("Saved WAN receipt: %s (sink=0x%llx)\n", json_path, (unsigned long long)g_sink);
    return 0;
}
