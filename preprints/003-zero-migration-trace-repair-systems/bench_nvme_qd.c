/*
 * bench_nvme_qd.c — Multi-Queue-Depth (QD = 1, 4, 16, 32) Uncached O_DIRECT Linux io_uring
 * PCIe NVMe Seek Microbenchmark on a 64 MiB Shard (Zero external dependencies: raw io_uring syscalls).
 *
 * Measures s = 1 (64 MiB full trace scan), s = 1 (24.75 MiB Thm 2 single-seek MSR read),
 * and s = 4, 16, 64, 256 (16 MiB scattered optimal-access MSR reads) across QD = 1, 4, 16, 32
 * (30 trials each, reporting mean +/- SD, p50, p99 in ms and GB/s).
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/io_uring.h>
#include <math.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

static volatile uint64_t g_sink = 0;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int io_uring_setup(unsigned entries, struct io_uring_params *p) {
    return (int)syscall(__NR_io_uring_setup, entries, p);
}
static int io_uring_enter(int fd, unsigned to_submit, unsigned min_complete, unsigned flags) {
    return (int)syscall(__NR_io_uring_enter, fd, to_submit, min_complete, flags, NULL, 0);
}

typedef struct {
    int ring_fd;
    unsigned *sq_head, *sq_tail, *sq_mask, *sq_array;
    struct io_uring_sqe *sqes;
    unsigned *cq_head, *cq_tail, *cq_mask;
    struct io_uring_cqe *cqes;
    void *sq_ptr, *cq_ptr;
    size_t sq_sz, cq_sz, sqes_sz;
} Uring;

static void uring_init(Uring *u, unsigned entries) {
    struct io_uring_params p;
    memset(&p, 0, sizeof(p));
    int fd = io_uring_setup(entries, &p);
    if (fd < 0) { perror("io_uring_setup"); exit(10); }
    u->ring_fd = fd;

    u->sq_sz = p.sq_off.array + p.sq_entries * sizeof(unsigned);
    u->cq_sz = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
    if (p.features & IORING_FEAT_SINGLE_MMAP) {
        if (u->cq_sz > u->sq_sz) u->sq_sz = u->cq_sz;
        u->cq_sz = u->sq_sz;
    }
    u->sq_ptr = mmap(NULL, u->sq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQ_RING);
    if (u->sq_ptr == MAP_FAILED) { perror("mmap sq"); exit(11); }
    if (p.features & IORING_FEAT_SINGLE_MMAP) u->cq_ptr = u->sq_ptr;
    else {
        u->cq_ptr = mmap(NULL, u->cq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_CQ_RING);
        if (u->cq_ptr == MAP_FAILED) { perror("mmap cq"); exit(12); }
    }
    u->sqes_sz = p.sq_entries * sizeof(struct io_uring_sqe);
    u->sqes = (struct io_uring_sqe *)mmap(NULL, u->sqes_sz, PROT_READ | PROT_WRITE,
                                          MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQES);
    if (u->sqes == MAP_FAILED) { perror("mmap sqes"); exit(13); }

    u->sq_head  = (unsigned *)((char *)u->sq_ptr + p.sq_off.head);
    u->sq_tail  = (unsigned *)((char *)u->sq_ptr + p.sq_off.tail);
    u->sq_mask  = (unsigned *)((char *)u->sq_ptr + p.sq_off.ring_mask);
    u->sq_array = (unsigned *)((char *)u->sq_ptr + p.sq_off.array);
    u->cq_head  = (unsigned *)((char *)u->cq_ptr + p.cq_off.head);
    u->cq_tail  = (unsigned *)((char *)u->cq_ptr + p.cq_off.tail);
    u->cq_mask  = (unsigned *)((char *)u->cq_ptr + p.cq_off.ring_mask);
    u->cqes     = (struct io_uring_cqe *)((char *)u->cq_ptr + p.cq_off.cqes);
}

static void uring_close(Uring *u) {
    munmap(u->sqes, u->sqes_sz);
    if (u->cq_ptr != u->sq_ptr) munmap(u->cq_ptr, u->cq_sz);
    munmap(u->sq_ptr, u->sq_sz);
    close(u->ring_fd);
}

/* Issue `n_ops` O_DIRECT reads keeping up to `qd` in flight simultaneously */
typedef struct { uint64_t off; uint32_t len; uint8_t *dst; } ReadOp;

static void uring_run_ops(Uring *u, int fd, const ReadOp *ops, int n_ops, int qd) {
    int next_sub = 0, completed = 0, inflight = 0;
    while (completed < n_ops) {
        int submitted_now = 0;
        unsigned tail = *u->sq_tail;
        while (inflight < qd && next_sub < n_ops) {
            unsigned idx = tail & *u->sq_mask;
            struct io_uring_sqe *sqe = &u->sqes[idx];
            memset(sqe, 0, sizeof(*sqe));
            sqe->opcode = IORING_OP_READ;
            sqe->fd = fd;
            sqe->off = ops[next_sub].off;
            sqe->addr = (uint64_t)(uintptr_t)ops[next_sub].dst;
            sqe->len = ops[next_sub].len;
            sqe->user_data = (uint64_t)next_sub;
            u->sq_array[idx] = idx;
            tail++;
            next_sub++;
            inflight++;
            submitted_now++;
        }
        if (submitted_now > 0) {
            atomic_store_explicit((_Atomic unsigned *)u->sq_tail, tail, memory_order_release);
        }
        int ret = io_uring_enter(u->ring_fd, (unsigned)submitted_now, 1, IORING_ENTER_GETEVENTS);
        if (ret < 0) {
            if (errno == EINTR) continue;
            perror("io_uring_enter"); exit(14);
        }
        unsigned head = *u->cq_head;
        unsigned ctail = atomic_load_explicit((_Atomic unsigned *)u->cq_tail, memory_order_acquire);
        while (head != ctail) {
            struct io_uring_cqe *cqe = &u->cqes[head & *u->cq_mask];
            if (cqe->res < 0) { fprintf(stderr, "cqe err=%d\n", cqe->res); exit(15); }
            int op_i = (int)cqe->user_data;
            if ((uint32_t)cqe->res != ops[op_i].len) {
                fprintf(stderr, "short read %d != %u\n", cqe->res, ops[op_i].len); exit(16);
            }
            head++;
            completed++;
            inflight--;
        }
        atomic_store_explicit((_Atomic unsigned *)u->cq_head, head, memory_order_release);
    }
}

typedef struct { double mean_ms, std_ms, p50_ms, p99_ms, mean_gbps, std_gbps; } Stats;
static int cmp_d(const void *a, const void *b) { double x=*(const double*)a, y=*(const double*)b; return (x>y)-(x<y); }

static Stats calc_stats(const double *ms, int n, double bytes) {
    Stats s; memset(&s, 0, sizeof(s));
    double *cp = (double *)malloc((size_t)n * sizeof(double));
    memcpy(cp, ms, (size_t)n * sizeof(double));
    qsort(cp, (size_t)n, sizeof(double), cmp_d);
    double sum = 0, gsum = 0;
    for (int i = 0; i < n; i++) { sum += ms[i]; gsum += bytes / (ms[i] * 1e6); }
    s.mean_ms = sum / n; s.mean_gbps = gsum / n;
    double v = 0, gv = 0;
    for (int i = 0; i < n; i++) {
        double d = ms[i] - s.mean_ms; v += d*d;
        double g = bytes / (ms[i] * 1e6) - s.mean_gbps; gv += g*g;
    }
    s.std_ms = (n > 1) ? sqrt(v / (n - 1)) : 0.0;
    s.std_gbps = (n > 1) ? sqrt(gv / (n - 1)) : 0.0;
    s.p50_ms = cp[n / 2];
    int p99i = (int)ceil(0.99 * n) - 1; if (p99i >= n) p99i = n - 1;
    s.p99_ms = cp[p99i];
    free(cp);
    return s;
}

int main(int argc, char **argv) {
    const char *path = "/tmp/nvme_qd_test.bin";
    const char *json_path = "/tmp/zen5_nvme_qd_receipt.json";
    int trials = 30;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_path = argv[++i];
        else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) trials = atoi(argv[++i]);
    }

    const size_t FILE_SZ = 64u * 1024u * 1024u;
    uint8_t *buf = NULL;
    if (posix_memalign((void **)&buf, 4096, FILE_SZ) != 0) { perror("memalign"); return 1; }
    for (size_t i = 0; i < FILE_SZ; i++) buf[i] = (uint8_t)((i * 131u) ^ (i >> 9));

    int wfd = open(path, O_CREAT | O_TRUNC | O_WRONLY | O_DIRECT, 0644);
    if (wfd < 0) { perror("open O_DIRECT write"); return 2; }
    for (size_t off = 0; off < FILE_SZ; off += 4u * 1024u * 1024u) {
        ssize_t n = write(wfd, buf + off, 4u * 1024u * 1024u);
        if (n != (ssize_t)(4u * 1024u * 1024u)) { perror("write"); return 3; }
    }
    fsync(wfd); close(wfd);

    int rfd = open(path, O_RDONLY | O_DIRECT);
    if (rfd < 0) { perror("open O_DIRECT read"); return 4; }

    Uring ring;
    uring_init(&ring, 256);

    /* Exact 17-run hyperplane (c=0, v=2) from verified [4]^4 optimal balanced certificate (slot=256 KiB, sum=64) */
    static const int BAL17_START[17] = {0, 9, 26, 43, 49, 58, 84, 96, 113, 135, 144, 155, 192, 200, 215, 230, 252};
    static const int BAL17_LEN[17]   = {1, 7,  6,  3,  2,  3,  6,  2,   3,   5,   2,   2,   4,  10,   2,   5,   1};

    int qds[4] = { 1, 4, 16, 32 };
    struct { const char *name; int runs; size_t total_bytes; int kind; } patterns[6] = {
        { "1-seek full shard (64 MiB, s=1)",       1,   64u * 1024u * 1024u, 1 }, /* contiguous, pipelined when QD>1 */
        { "Thm 2 1-seek MSR (24.75 MiB, s=1)",     1,   25952256u,           1 },
        { "Opt-access 4-run scatter (16 MiB)",     4,   16u * 1024u * 1024u, 0 },
        { "Balanced Clay [4]^4 17-run (16 MiB)",   17,  16u * 1024u * 1024u, 2 }, /* exact 17-run [4]^4 certificate */
        { "Lexicographic Clay 64-run (16 MiB)",    64,  16u * 1024u * 1024u, 0 },
        { "Unoptimized Clay 256-run (16 MiB)",     256, 16u * 1024u * 1024u, 0 }
    };

    FILE *jfp = fopen(json_path, "w");
    fprintf(jfp, "{\n  \"mode\": \"Linux io_uring + O_DIRECT (64 MiB shard)\",\n  \"trials\": %d,\n  \"results\": [\n", trials);

    printf("====================================================================================================\n");
    printf("Direct Uncached Linux io_uring + O_DIRECT NVMe Benchmark (64 MiB shard, %d trials)\n", trials);
    printf("====================================================================================================\n");

    ReadOp ops[512];
    double *samples = (double *)malloc((size_t)trials * sizeof(double));
    int first_row = 1;

    for (int pi = 0; pi < 6; pi++) {
        printf("\n--- %s ---\n", patterns[pi].name);
        for (int qi = 0; qi < 4; qi++) {
            int qd = qds[qi];
            int n_ops = 0;
            size_t tot = patterns[pi].total_bytes;

            if (patterns[pi].kind == 1) {
                /* Contiguous sequential scan: 1 single IO at QD=1, or contiguous sub-blocks pipelined at QD */
                int n_parts = (qd == 1) ? 1 : (qd > 64 ? 64 : qd);
                size_t base_chunk = (tot / (size_t)n_parts) & ~(size_t)4095u;
                size_t off = 0;
                for (int i = 0; i < n_parts; i++) {
                    size_t len = (i == n_parts - 1) ? (tot - off) : base_chunk;
                    ops[n_ops].off = off; ops[n_ops].len = (uint32_t)len; ops[n_ops].dst = buf + off;
                    off += len; n_ops++;
                }
            } else if (patterns[pi].kind == 2) {
                /* Exact 17-run [4]^4 balanced Clay intervals (256 KiB per sub-chunk) */
                const size_t SUB_SZ = FILE_SZ / 256u;
                size_t dst_off = 0;
                for (int r = 0; r < 17; r++) {
                    size_t len = (size_t)BAL17_LEN[r] * SUB_SZ;
                    ops[n_ops].off = (uint64_t)((size_t)BAL17_START[r] * SUB_SZ);
                    ops[n_ops].len = (uint32_t)len;
                    ops[n_ops].dst = buf + dst_off;
                    dst_off += len; n_ops++;
                }
                tot = dst_off;
            } else {
                int runs = patterns[pi].runs;
                size_t chunk = (tot / (size_t)runs) & ~(size_t)4095u;
                size_t stride = FILE_SZ / (size_t)runs;
                tot = chunk * (size_t)runs;
                for (int r = 0; r < runs; r++) {
                    ops[n_ops].off = (uint64_t)((size_t)r * stride);
                    ops[n_ops].len = (uint32_t)chunk;
                    ops[n_ops].dst = buf + (size_t)r * chunk;
                    n_ops++;
                }
            }

            /* Warmup */
            uring_run_ops(&ring, rfd, ops, n_ops, qd);
            for (int t = 0; t < trials; t++) {
                double t0 = now_sec();
                uring_run_ops(&ring, rfd, ops, n_ops, qd);
                samples[t] = (now_sec() - t0) * 1000.0;
                g_sink ^= buf[(size_t)(t * 4096) % tot];
            }
            Stats st = calc_stats(samples, trials, (double)tot);
            printf("  QD=%2d (%3d ops): %6.3f +/- %.3f ms (p50=%6.3f, p99=%6.3f) | %5.2f GB/s\n",
                   qd, n_ops, st.mean_ms, st.std_ms, st.p50_ms, st.p99_ms, st.mean_gbps);

            fprintf(jfp, "%s    {\"pattern\": \"%s\", \"runs\": %d, \"bytes\": %zu, \"qd\": %d, \"n_ops\": %d, "
                         "\"mean_ms\": %.4f, \"std_ms\": %.4f, \"p50_ms\": %.4f, \"p99_ms\": %.4f, \"mean_gbps\": %.3f}",
                    first_row ? "" : ",\n",
                    patterns[pi].name, patterns[pi].runs, tot, qd, n_ops,
                    st.mean_ms, st.std_ms, st.p50_ms, st.p99_ms, st.mean_gbps);
            first_row = 0;
        }
    }

    fprintf(jfp, "\n  ]\n}\n");
    fclose(jfp);
    free(samples);
    uring_close(&ring);
    close(rfd);
    unlink(path);
    free(buf);
    printf("\nSaved receipt: %s (sink=0x%llx)\n", json_path, (unsigned long long)g_sink);
    return 0;
}
