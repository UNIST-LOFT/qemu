#ifndef BINRADAR_E9_RANGES_H
#define BINRADAR_E9_RANGES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Exact E9 exclusion intervals (loader + RESERVE + TRAMPOLINE maps of the
 * executing artifact), parsed from E9_EXCLUDE_RANGES.  Half-open
 * [start, end).  This module is plain C (no glib, no QEMU) so the parser
 * and membership checks are unit-testable without the tracer. */

typedef struct e9_exclude_region {
    uintptr_t start;
    uintptr_t end;
} e9_exclude_region;

/* Parse a canonical comma-separated interval list, atomically replacing
 * caller-owned storage. Missing or empty input yields 0 intervals. On
 * failure all outputs and existing storage are untouched. The input is
 * never modified.
 *
 * Grammar per token: 0x<uint64 hex>-0x<uint64 hex> with no trailing data.
 * Endpoints encode signed image-relative offsets in two's complement;
 * start < end is checked after decoding/biasing, not on encoded uint64.
 * Checked bias addition/subtraction rejects actual overflow/underflow. */
int e9_parse_exclude_ranges(const char *value, uintptr_t load_bias,
                            e9_exclude_region **regions, size_t *len,
                            size_t *cap);

/* Half-open membership: true iff start <= pc < end for some interval. */
bool e9_is_in_exclude_region(const e9_exclude_region *regions, size_t len,
                             uintptr_t pc);

typedef struct e9_relocated_instruction {
    uintptr_t relocated;
    uintptr_t original;
} e9_relocated_instruction;

/* Strict raw:original hex pairs sorted by signed raw offset (equivalently,
 * biased PC). Raw PCs use checked signed bias, original ELF PCs checked
 * unsigned addition. Raw PCs must lie in exclusions, originals outside them.
 * Duplicate/unsorted entries and empty tokens fail atomically. Empty input
 * clears the map. Successful storage is immutable until reinitialization. */
int e9_parse_relocated_instructions(const char *value, uintptr_t load_bias,
                                    const e9_exclude_region *regions,
                                    size_t regions_len,
                                    e9_relocated_instruction **instructions,
                                    size_t *len);
bool e9_lookup_original_instruction(const e9_relocated_instruction *instructions,
                                    size_t len, uintptr_t pc,
                                    uintptr_t *original);

typedef struct e9_relocated_call {
    uintptr_t jump_addr;
    uintptr_t call_site;
    uintptr_t ret_addr;
} e9_relocated_call;

/* Exact jump:site:return triples. Jump PCs use signed E9 relative offsets;
 * original sites/returns retain checked unsigned ELF-address addition.
 * Jumps must be in the selected exclusions, sites/returns outside them.
 * Failure is atomic and empty input clears the caller-owned collection. */
int e9_parse_relocated_calls(const char *value, uintptr_t load_bias,
                             const e9_exclude_region *regions,
                             size_t regions_len,
                             e9_relocated_call **calls, size_t *len);

#endif /* BINRADAR_E9_RANGES_H */
