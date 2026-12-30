/* Preserve the supplied main data address through DSO -> main -> DSO calls.
 * No loads/stores or allocator models are needed to produce this diagnostic. */
.text
.globl signal_dso_outer
.type signal_dso_outer,@function
signal_dso_outer:
    subq $8, %rsp
    call *%rsi
    addq $8, %rsp
    ret
.size signal_dso_outer,.-signal_dso_outer

.globl signal_dso_leaf
.type signal_dso_leaf,@function
signal_dso_leaf:
    jmp *%rdi
.size signal_dso_leaf,.-signal_dso_leaf
/* One main call, two faulting instructions in a local function and one
 * fault in the exported function. Both functions have nonzero ranges. */
.globl signal_dispatch
.type signal_dispatch,@function
signal_dispatch:
    xor %eax,%eax
    cmp $3,%edi
    jne signal_local
    mov (%rax),%eax
    ret
.size signal_dispatch,.-signal_dispatch
.type signal_local,@function
signal_local:
    cmp $1,%edi
    jne 1f
    mov (%rax),%ecx
    ret
1:  mov (%rax),%edx
    ret
.size signal_local,.-signal_local
.section .note.GNU-stack,"",@progbits
