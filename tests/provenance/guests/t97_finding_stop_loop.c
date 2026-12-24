/* Metadata-only request violations: no out-of-bounds byte is read or written.
 * Full-pipe cases would block forever if host dispatch precedes the stop. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <unistd.h>

int main(int argc, char **argv)
{
    char *p = malloc(12);
    if (!p) return 1;
    uintptr_t address = (uintptr_t)p + 8;
    if (argc > 1 && argv[1][0] == 'f') {
        /* Same concrete pointer, but no pointer-sized shadow transfer. */
        volatile uintptr_t slot;
        ((volatile uint32_t *)&slot)[0] = (uint32_t)address;
        ((volatile uint32_t *)&slot)[1] = (uint32_t)(address >> 32);
        address = slot;
    }
    long fd = -1, number = SYS_write, length = 8;
    struct iovec vector = {.iov_base = (void *)address, .iov_len = 8};
    if (argc > 1 && (argv[1][0] == 'b' || argv[1][0] == 'v')) {
        int pipes[2];
        char fill[4096] = {0};
        if (pipe(pipes) || fcntl(pipes[1], F_SETPIPE_SZ, sizeof(fill)) != sizeof(fill) ||
            write(pipes[1], fill, sizeof(fill)) != sizeof(fill)) return 2;
        fd = pipes[1];
        if (argv[1][0] == 'v') {
            number = SYS_writev;
            address = (uintptr_t)&vector;
            length = 1;
        }
    }
    long result;
    __asm__ volatile(".global finding_loop_request_pc\n"
                     "finding_loop_request_pc: syscall"
                     : "=a"(result)
                     : "0"(number), "D"(fd), "S"(address), "d"(length)
                     : "rcx", "r11", "memory");
    for (;;) __asm__ volatile("" : : "r"(result) : "memory");
}
