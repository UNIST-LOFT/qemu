/* End-to-end provenance propagation checks for:
 *   - 64-bit reg-mem ADD/SUB (tagged memory operand or tagged destination)
 *   - SSE/SIMD scalar and vector access checks and 64-bit XMM lane copies
 *   - libc model return-pointer propagation (memset) and aligned memcpy slot
 *     tag relocation, plus negative invalidation controls. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static volatile uint64_t sink_u64;
static volatile uint8_t sink_u8;

int main(int argc, char **argv)
{
    if (argc != 2) {
        return 100;
    }
    const char *mode = argv[1];

    if (!strcmp(mode, "add-mem-ptr")) {
        char *p = malloc(8);
        if (!p) return 101;
        volatile uintptr_t slot = (uintptr_t)p;
        uintptr_t res = 8;
        __asm__ volatile("addq %1, %0" : "+r"(res) : "m"(slot) : "cc");
        sink_u8 = *(volatile uint8_t *)res;
        return 0;
    }

    if (!strcmp(mode, "add-mem-off")) {
        char *p = malloc(8);
        if (!p) return 101;
        volatile uintptr_t off = 8;
        uintptr_t res = (uintptr_t)p;
        __asm__ volatile("addq %1, %0" : "+r"(res) : "m"(off) : "cc");
        sink_u8 = *(volatile uint8_t *)res;
        return 0;
    }

    if (!strcmp(mode, "sub-mem-off")) {
        char *p = malloc(8);
        if (!p) return 101;
        volatile uintptr_t off = 1;
        uintptr_t res = (uintptr_t)p;
        __asm__ volatile("subq %1, %0" : "+r"(res) : "m"(off) : "cc");
        sink_u8 = *(volatile uint8_t *)res;
        return 0;
    }

    if (!strcmp(mode, "sub-mem-ptr-clears")) {
        char *p = malloc(16);
        if (!p) return 101;
        volatile uintptr_t ptr_slot = (uintptr_t)p;
        uintptr_t res = 2 * (uintptr_t)p;
        __asm__ volatile("subq %1, %0" : "+r"(res) : "m"(ptr_slot) : "cc");
        free(p);
        /* res == p numerically, but subtracting a pointer from an untagged
         * integer must invalidate provenance (no numeric UAF). */
        sink_u8 = *(volatile uint8_t *)res;
        return 0;
    }

    if (!strcmp(mode, "simd-store-zero")) {
        double *p = calloc(0, 16);
        if (!p) return 101;
        double val = 1.5;
        __asm__ volatile("movsd %1, %%xmm0; movsd %%xmm0, 8(%0)"
                         : : "r"(p), "m"(val) : "xmm0", "memory");
        return 0;
    }

    if (!strcmp(mode, "xmm-pack-copy")) {
        char *p = malloc(8);
        if (!p) return 101;
        uintptr_t spill[2] __attribute__((aligned(16)));
        uintptr_t dst[2] __attribute__((aligned(16)));
        uintptr_t dummy = 0x1234;
        __asm__ volatile(
            "movq %2, %%xmm0\n\t"
            "movq %3, %%xmm1\n\t"
            "punpcklqdq %%xmm1, %%xmm0\n\t"
            "movaps %%xmm0, %0\n\t"
            "movdqa %0, %%xmm2\n\t"
            "movups %%xmm2, %1\n\t"
            : "=m"(spill), "=m"(dst)
            : "r"(dummy), "r"(p)
            : "xmm0", "xmm1", "xmm2", "memory");
        volatile char *q = (volatile char *)dst[1];
        sink_u8 = q[8];
        return 0;
    }

    if (!strcmp(mode, "xmm-arith-clears")) {
        char *p = malloc(16);
        if (!p) return 101;
        uintptr_t out = 0;
        __asm__ volatile(
            "movq %1, %%xmm0\n\t"
            "pxor %%xmm1, %%xmm1\n\t"
            "por %%xmm1, %%xmm0\n\t"
            "movq %%xmm0, %0\n\t"
            : "=m"(out)
            : "r"(p)
            : "xmm0", "xmm1", "memory");
        free(p);
        /* por is a non-copy SIMD op and must clear XMM provenance. */
        sink_u8 = *(volatile uint8_t *)out;
        return 0;
    }

    if (!strcmp(mode, "memset-return-uaf")) {
        char *p = malloc(32);
        if (!p) return 101;
        char *q = memset(p, 0, 32);
        free(p);
        sink_u8 = *(volatile uint8_t *)q;
        return 0;
    }

    if (!strcmp(mode, "memcpy-slot-reloc")) {
        double *p = calloc(0, 16);
        if (!p) return 101;
        void *src_slot = p;
        void *dst_slot = NULL;
        memcpy(&dst_slot, &src_slot, sizeof(void *));
        double val = 2.5;
        __asm__ volatile("movsd %1, %%xmm0; movsd %%xmm0, 8(%0)"
                         : : "r"(dst_slot), "m"(val) : "xmm0", "memory");
        return 0;
    }

    if (!strcmp(mode, "memcpy-unaligned-clears")) {
        char *p = malloc(16);
        if (!p) return 101;
        unsigned char raw[16];
        uintptr_t addr = (uintptr_t)p;
        memcpy(raw + 1, &addr, sizeof(addr));
        void *dst_slot = p;
        memcpy(&dst_slot, raw + 1, sizeof(dst_slot));
        free(p);
        /* Unaligned source carries no tag and must invalidate dst_slot. */
        sink_u8 = *(volatile uint8_t *)dst_slot;
        sink_u64 = (uintptr_t)dst_slot;
        return 0;
    }

    return 102;
}
