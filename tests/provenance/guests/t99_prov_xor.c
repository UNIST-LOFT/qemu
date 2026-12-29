/* Metadata-only provenance checks. write(-1, address, 1) cannot transfer any
 * payload: native execution returns EBADF, while tagged out-of-object requests
 * stop in the tracer before host dispatch. No candidate address is dereferenced.
 * Raw bytes pin all three 64-bit immediate XOR encodings, including imm32 forms
 * which an assembler would normally shorten. Native/memcheck-off controls also
 * check the concrete result and arithmetic flags independently of provenance. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>

#define SITE(name) ".global t99_" #name "\nt99_" #name ":\n\t"
#define XOR83(mask) ".byte 0x48,0x83,0xf6," #mask "\n\t"
#define XOR81(mask) ".byte 0x48,0x81,0xf6\n\t.long " #mask "\n\t"
#define XOR35(mask) ".byte 0x48,0x35\n\t.long " #mask "\n\t"
#define ACC_BEGIN "movq %%rsi,%%rax\n\t"
#define ACC_END(name) SITE(name##_copy) "movq %%rax,%%rsi\n\t"

/* Memory flag outputs avoid pushfq touching a compiler-owned red-zone slot. */
#define CASE_WIDTH(name, setup, operation, finish, carry, allow_efault, bit)  \
__attribute__((noinline))                                                   \
static int name(uintptr_t value, uintptr_t expected)                         \
{                                                                          \
    unsigned char cf, of, zf, sf, pf;                                       \
    volatile uintptr_t slot = 0;                                           \
    long result;                                                           \
    __asm__ volatile(setup SITE(name) operation                             \
                     "setc %[cf]\n\tseto %[of]\n\tsetz %[zf]\n\t"            \
                     "sets %[sf]\n\tsetp %[pf]\n\t" finish                    \
                     "movl $1,%%eax\n\t"                                  \
                     SITE(name##_request) "syscall"                         \
                     : "+S"(value), "=a"(result), [cf] "=m"(cf),           \
                       [of] "=m"(of), [zf] "=m"(zf), [sf] "=m"(sf),        \
                       [pf] "=m"(pf), [slot] "+m"(slot)                    \
                     : "D"(-1L), "d"(1L)                                  \
                     : "rcx", "r11", "r10", "cc", "memory");               \
    unsigned char low = (unsigned char)expected;                            \
    low ^= low >> 4;                                                       \
    low ^= low >> 2;                                                       \
    low ^= low >> 1;                                                       \
    uintptr_t flag_value = expected & (UINT64_MAX >> (63 - (bit)));        \
    return value != expected || cf != (carry) || of != 0 ||                 \
           zf != (flag_value == 0) || sf != (flag_value >> (bit)) ||         \
           pf != ((low & 1) == 0) ||                                       \
           (result != -EBADF && (!(allow_efault) || result != -EFAULT));     \
}
#define CASE(name, setup, operation, finish, carry, allow_efault)            \
    CASE_WIDTH(name, setup, operation, finish, carry, allow_efault, 63)

#define XOR_CASES(enc, emit, setup, finish)                                 \
    CASE(enc##_0, setup "stc\n\t", emit(0), finish(enc##_0), 0, 0)            \
    CASE(enc##_3, setup "stc\n\t", emit(3), finish(enc##_3), 0, 0)            \
    CASE(enc##_7, setup "stc\n\t", emit(7), finish(enc##_7), 0, 0)            \
    CASE(enc##_8, setup "stc\n\t", emit(8), finish(enc##_8), 0, 0)            \
    CASE(enc##_negative, setup "stc\n\t", emit(-1) emit(-1),                  \
         finish(enc##_negative), 0, 0)
#define NO_FINISH(name) ""
XOR_CASES(x83, XOR83, "", NO_FINISH)
XOR_CASES(x81, XOR81, "", NO_FINISH)
XOR_CASES(x35, XOR35, ACC_BEGIN, ACC_END)
CASE(reg_reg, "xorq %%r10,%%r10\n\tstc\n\t", "xorq %%r10,%%rsi\n\t", "", 0, 0)
CASE(reg_mem, "stc\n\t", "xorq %[slot],%%rsi\n\t", "", 0, 0)
CASE_WIDTH(byte, "stc\n\t", "xorb $0,%%sil\n\t", "", 0, 0, 7)
CASE_WIDTH(word, "stc\n\t", "xorw $0,%%si\n\t", "", 0, 0, 15)
CASE_WIDTH(dword, "stc\n\t", "xorl $0,%%esi\n\t", "", 0, 1, 31)
CASE(mem, "movq %%rsi,%[slot]\n\tstc\n\t", "xorq $0,%[slot]\n\t",
     "movq %[slot],%%rsi\n\t", 0, 0)
CASE(inc_c0, "clc\n\t", "incq %%rsi\n\t", "", 0, 0)
CASE(inc_c1, "stc\n\t", "incq %%rsi\n\t", "", 1, 0)
CASE(dec_c0, "clc\n\t", "decq %%rsi\n\t", "", 0, 0)
CASE(dec_c1, "stc\n\t", "decq %%rsi\n\t", "", 1, 0)
CASE_WIDTH(inc_word, "stc\n\t", "incw %%si\n\t", "", 1, 0, 15)
CASE_WIDTH(dec_word, "stc\n\t", "decw %%si\n\t", "", 1, 0, 15)
CASE(inc_mem, "movq %%rsi,%[slot]\n\tstc\n\t", "incq %[slot]\n\t",
     "movq %[slot],%%rsi\n\t", 1, 0)
CASE(dec_mem, "movq %%rsi,%[slot]\n\tstc\n\t", "decq %[slot]\n\t",
     "movq %[slot],%%rsi\n\t", 1, 0)

struct test_case {
    const char *name;
    int (*run)(uintptr_t, uintptr_t);
    unsigned start_offset;
    unsigned end_offset;
};
#define XOR_ENTRIES(enc)                                                    \
    {#enc "-0", enc##_0, 16, 16},                                          \
    {#enc "-3-pos", enc##_3, 16, 19},                                      \
    {#enc "-3-neg", enc##_3, 23, 20},                                      \
    {#enc "-7-pos", enc##_7, 16, 23},                                      \
    {#enc "-7-neg", enc##_7, 23, 16},                                      \
    {#enc "-8", enc##_8, 24, 16},                                          \
    {#enc "-negative", enc##_negative, 16, 16}
static const struct test_case cases[] = {
    XOR_ENTRIES(x83), XOR_ENTRIES(x81), XOR_ENTRIES(x35),
    {"reg-reg", reg_reg, 16, 16}, {"reg-mem", reg_mem, 16, 16},
    {"byte", byte, 16, 16}, {"word", word, 16, 16},
    {"dword", dword, 16, 16}, {"mem", mem, 16, 16},
    {"unknown", x83_0, 16, 16},
    {"inc-c0", inc_c0, 16, 17}, {"inc-c1", inc_c1, 16, 17},
    {"dec-c0", dec_c0, 17, 16}, {"dec-c1", dec_c1, 17, 16},
    {"inc-word", inc_word, 16, 17}, {"dec-word", dec_word, 17, 16},
    {"inc-mem", inc_mem, 16, 17}, {"dec-mem", dec_mem, 17, 16},
};

int main(int argc, char **argv)
{
    if (argc != 2) return 100;
    const struct test_case *test = NULL;
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        if (!strcmp(argv[1], cases[i].name)) {
            test = &cases[i];
            break;
        }
    }
    if (!test) return 101;
    fprintf(stderr, "t99 metadata-only case=%s\n", test->name);
    unsigned char *p = malloc(8);
    if (!p) return 102;
    if ((uintptr_t)p & 7) return 103;
    uintptr_t value = (uintptr_t)p + test->start_offset;
    uintptr_t expected = (uintptr_t)p + test->end_offset;
    if (!strcmp(test->name, "unknown")) {
        /* Identical bytes, deliberately no full-width pointer-shadow store. */
        volatile union { uintptr_t wide; uint32_t half[2]; } split;
        split.half[0] = (uint32_t)value;
        split.half[1] = (uint32_t)(value >> 32);
        value = split.wide;
    }
    if (!strcmp(test->name, "dword")) expected = (uint32_t)expected;
    int failed = test->run(value, expected);
    free(p);
    return failed ? 104 : 0;
}
