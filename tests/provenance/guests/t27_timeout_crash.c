/* t27: a tagged finding followed by a loop must complete at the next safe
 * instruction boundary, without waiting for a timeout or inventing SIGSEGV. */
#include <stdlib.h>

int main(void) {
    char *p = malloc(8);
    if (!p) return 0;
    free(p);
    for (;;) {
        p[0] = 1; /* UAF on every iteration; never returns */
    }
    return 0;
}
