/* No finding authorizes a stop: the forkserver must enforce the deadline
 * and discard the baseline instead of publishing canonical evidence. */
int main(void)
{
    for (;;) __asm__ volatile("" ::: "memory");
}
