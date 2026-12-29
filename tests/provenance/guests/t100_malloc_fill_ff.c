/* Verify default 0xff uninitialized payload fill on malloc and grown realloc
 * tails (matching QASAN's allocator payload fill), while preserving calloc
 * zeroing, realloc prefixes, and BINRADAR_MALLOC_FILL_FF=0 opt-out. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int check_all(const unsigned char *p, size_t n, unsigned char expected)
{
    for (size_t i = 0; i < n; i++) {
        if (p[i] != expected) return 1;
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 100;
    const char *mode = argv[1];
    fprintf(stderr, "t100 malloc-fill mode=%s\n", mode);

    if (!strcmp(mode, "on")) {
        unsigned char *m = malloc(32);
        if (!m || check_all(m, 32, 0xff)) return 101;
        free(m);

        unsigned char *c = calloc(4, 8);
        if (!c || check_all(c, 32, 0x00)) return 102;
        free(c);

        unsigned char *rn = realloc(NULL, 24);
        if (!rn || check_all(rn, 24, 0xff)) return 103;
        free(rn);

        unsigned char *r = malloc(16);
        if (!r || check_all(r, 16, 0xff)) return 104;
        memset(r, 0x42, 16);
        unsigned char *r2 = realloc(r, 64);
        if (!r2 || check_all(r2, 16, 0x42) || check_all(r2 + 16, 48, 0xff)) {
            return 105;
        }
        unsigned char *r3 = realloc(r2, 65536);
        if (!r3 || check_all(r3, 16, 0x42) || check_all(r3 + 64, 65536 - 64, 0xff)) {
            return 106;
        }
        free(r3);

        void *z = malloc(0);
        z = realloc(z, 0);
        free(z);
        return 0;
    }

    if (!strcmp(mode, "off")) {
        /* Large allocation uses fresh zero-filled pages in glibc; with
         * BINRADAR_MALLOC_FILL_FF=0 the tracer must not overwrite them. */
        unsigned char *big = malloc(256 * 1024);
        if (!big || check_all(big, 64, 0x00)) return 107;
        free(big);

        unsigned char *c = calloc(4, 8);
        if (!c || check_all(c, 32, 0x00)) return 108;
        free(c);
        return 0;
    }

    return 109;
}
