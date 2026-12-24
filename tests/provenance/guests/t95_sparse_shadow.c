/* Exercise libc shadow copies/fills and syscall clearing with absent upper
 * tables. Fixed guest mappings make each sparse subtree independent of ASLR. */
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <unistd.h>

static char *map_at(uintptr_t base)
{
    void *p = mmap((void *)base, 0x60000, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (p != (void *)base) {
        exit(101);
    }
    return p;
}

static void seed(int fd, char *dst, size_t size)
{
    if (read(fd, dst, size) != (ssize_t)size) {
        exit(102);
    }
}

int main(int argc, char **argv)
{
    const size_t size = 130059;
    const size_t offsets[] = {0, 15, 16, 127, 128, 65551, 65663, 130058};
    const char *path = getenv("SYMBOLIC_TESTCASE_NAME");
    if (argc != 2 || !path) {
        return 103;
    }
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        return 104;
    }

    if (!strcmp(argv[1], "clear-fill") || !strcmp(argv[1], "clear-syscall")) {
        /* The head's entire 4-GiB subtree has no tags, but the tail does. */
        char *raw = map_at(0x5ffff0000UL);
        char *dst = raw + 0xfff8;
        size_t count = !strcmp(argv[1], "clear-fill") ? size : sizeof(struct timeval);
        seed(fd, dst + count - 1, 2);
        if (dst[count - 1] != 'A') {
            return 105;
        }
        if (count == size) {
            memset(dst, 'A', count);
            if (dst[count - 1] != 'A') {
                return 106;
            }
        } else {
            if (syscall(SYS_gettimeofday, dst, NULL) != 0) {
                return 107;
            }
            /* tv_usec is a nonnegative value below one million. Its top
             * byte is zero; the old symbolic byte must have been cleared. */
            if (dst[count - 1] != 0) {
                return 108;
            }
        }
        /* The byte just outside the output must retain its dependency. */
        if (dst[count] != 'A') {
            return 110;
        }
        return 0;
    }

    char *dst_base = map_at(0x300000000UL);
    char *dst = dst_base + 0xfff0;
    if (!strcmp(argv[1], "sparse-source")) {
        char *src = map_at(0x7ffff0000UL) + 0xff80;
        seed(fd, src + size - 1, 1);
        memmove(dst, src, size);
        if (dst[0] != 0) {
            return 109;
        }
        if (dst[size - 1] != 'A') {
            return 110;
        }
        return 0;
    }
    if (!strcmp(argv[1], "fill")) {
        char value;
        seed(fd, &value, 1);
        memset(dst, value, size);
    } else {
        if (!strcmp(argv[1], "copy-existing-l2")) {
            /* Allocate only an unrelated leaf in the destination subtree. */
            seed(fd, dst_base + 0x50000, 1);
        }
        char *src = map_at(0x200000000UL) + 0xff80;
        seed(fd, src, size);
        memmove(dst, src, size);
        if (!strcmp(argv[1], "copy-existing-l2") && dst_base[0x50000] != 'A') {
            return 111;
        }
    }
    /* Branch dependencies on both sides of each source/destination boundary
     * and at the last byte expose missing or overrun shadow leaves. */
    for (size_t i = 0; i < sizeof(offsets) / sizeof(offsets[0]); ++i) {
        if (dst[offsets[i]] != 'A') {
            return 112;
        }
    }
    return 0;
}
