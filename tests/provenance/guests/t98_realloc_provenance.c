/* Real libc realloc transports pointer metadata inside a container.  The
 * consumer is write(-1, address, 1): native execution returns EBADF without
 * reading the address, while the tracer checks the request's bounds/lifetime.
 * No out-of-bounds or retired payload is dereferenced by this fixture. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>

__attribute__((noinline))
static long request(uintptr_t address)
{
    long result = SYS_write;
    __asm__ volatile(".global t98_request\nt98_request:\n\tsyscall"
                     : "+a"(result)
                     : "D"(-1L), "S"(address), "d"(1L)
                     : "rcx", "r11", "cc", "memory");
    return result;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 100;
    const char *mode = argv[1];
    int self = strstr(mode, "self") != NULL;
    int zero = !strcmp(mode, "zero");
    unsigned char *target = malloc(16);
    uintptr_t *container = !strcmp(mode, "null") ? realloc(NULL, 64) : malloc(64);
    void *blocker = malloc(64);
    if (!target || !container || !blocker) return 101;
    /* Capture the one-past offset in the payload itself. This isolates tag
     * transport from the conservative memory-RMW invalidation boundary. */
    container[3] = self || zero ? (uintptr_t)container : (uintptr_t)(target + 16);
    uintptr_t before = (uintptr_t)container;
    uintptr_t saved = container[3];
    uintptr_t *resized;
    if (!strncmp(mode, "move", 4)) {
        resized = realloc(container, 65536);
        if (!resized || (uintptr_t)resized == before) return 102;
    } else if (!strncmp(mode, "same", 4)) {
        resized = realloc(container, 64);
        if (!resized || (uintptr_t)resized != before) return 103;
    } else if (!strcmp(mode, "shrink")) {
        resized = realloc(container, 32);
        if (!resized) return 104;
    } else if (!strcmp(mode, "fail")) {
        resized = realloc(container, SIZE_MAX / 2 + 1);
        if (resized) return 105;
        resized = container;
    } else if (zero) {
        resized = realloc(container, 0);
    } else if (!strcmp(mode, "null")) {
        resized = container;
    } else {
        return 106;
    }
    fprintf(stderr, "t98 metadata-only case=%s\n", mode);
    uintptr_t address = zero ? saved : resized[3];
    long result = request(address);
    free(resized);
    free(blocker);
    free(target);
    return result == -EBADF ? 0 : 107;
}
