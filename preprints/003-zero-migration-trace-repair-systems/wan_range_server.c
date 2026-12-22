/*
 * wan_range_server.c — Zero-Dependency Multi-Threaded C11 HTTP/1.1 Keep-Alive
 * Ranged-GET Object-Store Shard Server (serves a 64 MiB shard from RAM via Range: bytes=s-e).
 */
#define _POSIX_C_SOURCE 200809L
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

static uint8_t *g_shard = NULL;
static const size_t SHARD_SZ = 64u * 1024u * 1024u;

static int send_all(int fd, const uint8_t *buf, size_t len) {
    size_t sent = 0;
    while (sent < len) {
        ssize_t n = send(fd, buf + sent, len - sent, MSG_NOSIGNAL);
        if (n <= 0) return -1;
        sent += (size_t)n;
    }
    return 0;
}

static void *client_thread(void *arg) {
    int fd = *(int *)arg;
    free(arg);
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

    char req[4096];
    for (;;) {
        size_t pos = 0;
        int found = 0;
        while (pos < sizeof(req) - 1) {
            ssize_t n = recv(fd, req + pos, sizeof(req) - 1 - pos, 0);
            if (n <= 0) goto done;
            pos += (size_t)n;
            req[pos] = '\0';
            if (strstr(req, "\r\n\r\n") != NULL) { found = 1; break; }
        }
        if (!found) goto done;

        size_t start = 0, end = SHARD_SZ - 1;
        char *rp = strstr(req, "Range: bytes=");
        if (rp) {
            unsigned long long s = 0, e = 0;
            if (sscanf(rp + 13, "%llu-%llu", &s, &e) == 2 && s <= e && e < SHARD_SZ) {
                start = (size_t)s; end = (size_t)e;
            }
        }
        size_t len = end - start + 1;
        char hdr[256];
        int hlen = snprintf(hdr, sizeof(hdr),
            "HTTP/1.1 206 Partial Content\r\n"
            "Content-Length: %zu\r\n"
            "Content-Range: bytes %zu-%zu/%zu\r\n"
            "Connection: keep-alive\r\n\r\n",
            len, start, end, SHARD_SZ);
        if (send_all(fd, (const uint8_t *)hdr, (size_t)hlen) != 0) goto done;
        if (send_all(fd, g_shard + start, len) != 0) goto done;
    }
done:
    close(fd);
    return NULL;
}

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);
    int port = (argc > 1) ? atoi(argv[1]) : 18443;
    g_shard = (uint8_t *)malloc(SHARD_SZ);
    for (size_t i = 0; i < SHARD_SZ; i++) g_shard[i] = (uint8_t)((i * 131u) ^ (i >> 9));

    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    int one = 1;
    setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = INADDR_ANY;
    addr.sin_port = htons((uint16_t)port);
    if (bind(lfd, (struct sockaddr *)&addr, sizeof(addr)) != 0) { perror("bind"); return 1; }
    if (listen(lfd, 64) != 0) { perror("listen"); return 2; }
    printf("READY on port %d\n", port);
    fflush(stdout);

    for (;;) {
        int cfd = accept(lfd, NULL, NULL);
        if (cfd < 0) continue;
        int *p = (int *)malloc(sizeof(int));
        *p = cfd;
        pthread_t th;
        pthread_create(&th, NULL, client_thread, p);
        pthread_detach(th);
    }
    return 0;
}
