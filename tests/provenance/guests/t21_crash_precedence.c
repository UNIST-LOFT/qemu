/* t21: a finding completes before a later instruction can fault. Signals
 * raised within the finding instruction still retain genuine precedence. */
#include <stdlib.h>

int main(void) {
    char *p = malloc(8);
    if (!p) return 0;
    p[9] = 1;           /* Finding instruction completes. */
    p[1000000] = 1;     /* Must not execute after the finding stop. */
    return 0;
}
