/* Focused unit tests for the E9 exclude-range parser and membership
 * checks (tracer/linux-user/e9-ranges.c).
 *
 * Compile standalone:  gcc -I../../linux-user e9-ranges-test.c \
 *                           ../../linux-user/e9-ranges.c -o e9-ranges-test
 *
 * Prints "RESULT <name> <pass|fail>" per case; exits nonzero on any
 * failure.  Covers: empty/missing list, one interval, multiple separated
 * intervals, exact start included / exact end excluded, gaps not excluded,
 * nonzero load bias, malformed hex, missing delimiter, reversed/empty
 * interval, overflow, and repeated initialization.
 */

#include "e9-ranges.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;

static void check(const char *name, int cond) {
    printf("RESULT %s %s\n", name, cond ? "pass" : "fail");
    if (!cond) {
        failures++;
    }
}

static int parse_ok(const char *value, uintptr_t load_bias,
                    e9_exclude_region **regions, size_t *len, size_t *cap) {
    free(*regions);
    *len = 0;
    *cap = 0;
    *regions = NULL;
    return e9_parse_exclude_ranges(value, load_bias, regions, len, cap);
}

static void test_instruction_map(void) {
    e9_exclude_region regions[] = {{0x5000, 0x6000}};
    e9_relocated_instruction *map = NULL;
    size_t len = 0;
    uintptr_t original = 0xdead;
    check("map-empty", e9_parse_relocated_instructions(NULL, 0, regions, 1,
                                                       &map, &len) == 0 && len == 0);
    check("map-exact", e9_parse_relocated_instructions("5000:1000,5010:1004", 0,
                                                       regions, 1, &map, &len) == 0 && len == 2);
    check("map-first", e9_lookup_original_instruction(map, len, 0x5000, &original) && original == 0x1000);
    check("map-last", e9_lookup_original_instruction(map, len, 0x5010, &original) && original == 0x1004);
    original = 0xdead;
    check("map-helper-unavailable", !e9_lookup_original_instruction(map, len, 0x5001, &original) && original == 0xdead);
    const char *invalid[] = {
        "5000:1000,5000:1004", "5010:1000,5000:1004",
        "5000:1000,", ",5000:1000", "5000:1000,,5010:1004",
        "5000:", ":1000", "5000:1000junk", "5000:1000:1004",
        "-5000:1000", "+5000:1000", " 5000:1000", "5000: 1000",
        "5000:0x", "0x:1000", "5000:10000000000000000",
        "10000000000000000:1000", "6000:1000", "5000:5001"
    };
    for (size_t i = 0; i < sizeof(invalid) / sizeof(*invalid); i++) {
        e9_relocated_instruction *saved = map;
        check(invalid[i], e9_parse_relocated_instructions(invalid[i], 0, regions, 1,
                                                         &map, &len) != 0 &&
              map == saved && len == 2 && map[0].original == 0x1000);
    }
    e9_exclude_region biased[] = {{0x405000, 0x406000}};
    check("map-bias", e9_parse_relocated_instructions("0x5000:0x1000", 0x400000,
                                                      biased, 1, &map, &len) == 0 &&
          map[0].relocated == 0x405000 && map[0].original == 0x401000);
    check("map-bias-lookup", e9_lookup_original_instruction(map, len, 0x405000, &original) && original == 0x401000);
    check("map-bias-not-twice", !e9_lookup_original_instruction(map, len, 0x5000, &original));
    check("map-raw-bias-overflow", e9_parse_relocated_instructions("ffffffffffffffff:1000", 1,
                                                                  regions, 1, &map, &len) != 0);
    check("map-original-bias-overflow", e9_parse_relocated_instructions("5000:ffffffffffffffff", 1,
                                                                       regions, 1, &map, &len) != 0);
    check("map-needs-selected-exclusion", e9_parse_relocated_instructions("5000:1000", 0,
                                                                         NULL, 0, &map, &len) != 0);
    check("map-clear", e9_parse_relocated_instructions("", 0, regions, 1,
                                                       &map, &len) == 0 && map == NULL && len == 0);
}

static void test_signed_coordinates(void) {
    const uintptr_t bias = 0x400000;
    e9_exclude_region *regions = NULL;
    size_t regions_len = 0, cap = 0;
    check("negative-and-positive-ranges",
          parse_ok("0xffffffffffffe000-0xfffffffffffff000,0x5000-0x6000", bias,
                   &regions, &regions_len, &cap) == 0 && regions_len == 2 &&
          regions[0].start == 0x3fe000 && regions[0].end == 0x3ff000 &&
          regions[1].start == 0x405000 && regions[1].end == 0x406000);
    check("negative-range-exact-membership",
          e9_is_in_exclude_region(regions, regions_len, 0x3fe000) &&
          !e9_is_in_exclude_region(regions, regions_len, 0x3ff000) &&
          !e9_is_in_exclude_region(regions, regions_len, 0x400000));
    e9_relocated_instruction *map = NULL;
    size_t map_len = 0;
    uintptr_t original = 0;
    check("signed-map-order",
          e9_parse_relocated_instructions("ffffffffffffe010:1000,5000:1004", bias,
                                          regions, regions_len, &map, &map_len) == 0 &&
          map_len == 2 && map[0].relocated == 0x3fe010 && map[1].relocated == 0x405000);
    check("negative-map-lookup",
          e9_lookup_original_instruction(map, map_len, 0x3fe010, &original) &&
          original == 0x401000);
    e9_relocated_instruction *saved_map = map;
    check("encoded-unsigned-order-is-not-runtime-order",
          e9_parse_relocated_instructions("5000:1004,ffffffffffffe010:1000", bias,
                                          regions, regions_len, &map, &map_len) != 0 &&
          map == saved_map && map_len == 2);
    check("negative-map-gap-rejected",
          e9_parse_relocated_instructions("fffffffffffff000:1000", bias,
                                          regions, regions_len, &map, &map_len) != 0 &&
          map == saved_map && map_len == 2);
    check("negative-map-underflow",
          e9_parse_relocated_instructions("ffffffffffffe010:1000", 0x1000,
                                          regions, regions_len, &map, &map_len) != 0 &&
          map == saved_map && map_len == 2);
    free(map);

    e9_relocated_call *calls = NULL;
    size_t calls_len = 0;
    check("signed-call-triples",
          e9_parse_relocated_calls("0xffffffffffffe020:0x1000:0x1005,0x5000:0x1005:0x100a",
                                   bias, regions, regions_len, &calls, &calls_len) == 0 &&
          calls_len == 2 && calls[0].jump_addr == 0x3fe020 &&
          calls[0].call_site == 0x401000 && calls[0].ret_addr == 0x401005 &&
          calls[1].jump_addr == 0x405000);
    const char *invalid_calls[] = {
        "0xfffffffffffff000:0x1000:0x1005", /* unmapped gap */
        "0xffffffffffffe020:0xffffffffffffffff:0x1005", /* original overflow */
        "0xffffffffffffe020:0x1000:0xffffffffffffffff", /* return overflow */
        "0xffffffffffffe020:0xffffffffffffe020:0x1005", /* not original ELF PC */
        "0xffffffffffffe020:0x1000", "0xffffffffffffe020:0x1000:0x1005,",
        "-1:0x1000:0x1005", "0x10000000000000000:0x1000:0x1005"
    };
    for (size_t i = 0; i < sizeof(invalid_calls) / sizeof(*invalid_calls); i++) {
        e9_relocated_call *saved_calls = calls;
        check(invalid_calls[i],
              e9_parse_relocated_calls(invalid_calls[i], bias, regions, regions_len,
                                       &calls, &calls_len) != 0 &&
              calls == saved_calls && calls_len == 2 && calls[0].jump_addr == 0x3fe020);
    }
    check("negative-call-underflow",
          e9_parse_relocated_calls("0xffffffffffffe020:0x1000:0x1005", 0x1000,
                                   regions, regions_len, &calls, &calls_len) != 0 && calls_len == 2);
    check("signed-calls-clear", e9_parse_relocated_calls("", bias, regions, regions_len,
                                                        &calls, &calls_len) == 0 &&
          calls == NULL && calls_len == 0);
    free(regions);
    regions = NULL;
    check("negative-range-ending-zero",
          parse_ok("0xfffffffffffff000-0x0", bias, &regions, &regions_len, &cap) == 0 &&
          regions_len == 1 && regions[0].start == 0x3ff000 && regions[0].end == bias);
    check("negative-range-crossing-zero",
          parse_ok("0xfffffffffffff000-0x1000", bias, &regions, &regions_len, &cap) == 0 &&
          regions_len == 1 && regions[0].start == 0x3ff000 && regions[0].end == 0x401000 &&
          e9_is_in_exclude_region(regions, regions_len, bias) &&
          !e9_is_in_exclude_region(regions, regions_len, 0x401000));
    e9_exclude_region *saved_regions = regions;
    check("negative-range-underflow-atomic",
          e9_parse_exclude_ranges("0xffffffffffffe000-0xfffffffffffff000", 0x1000,
                                  &regions, &regions_len, &cap) != 0 &&
          regions == saved_regions && regions_len == 1 && regions[0].start == 0x3ff000);
    check("positive-range-real-overflow",
          e9_parse_exclude_ranges("0x1000-0x2000", UINTPTR_MAX - 0xfff,
                                  &regions, &regions_len, &cap) != 0 &&
          regions == saved_regions && regions_len == 1);
    free(regions);
}

int main(void) {
    test_instruction_map();
    test_signed_coordinates();
    e9_exclude_region *regions = NULL;
    size_t len = 0;
    size_t cap = 0;

    /* Missing and empty list: no exclusions, success. */
    check("empty-list", parse_ok("", 0, &regions, &len, &cap) == 0 && len == 0);
    check("null-list", parse_ok(NULL, 0, &regions, &len, &cap) == 0 && len == 0);

    /* One interval. */
    check("one-interval",
          parse_ok("0x1000-0x2000", 0, &regions, &len, &cap) == 0
          && len == 1 && regions[0].start == 0x1000
          && regions[0].end == 0x2000);

    /* Multiple separated intervals. */
    check("multiple-intervals",
          parse_ok("0x1000-0x2000,0x5000-0x6000,0x9000-0xa000",
                   0, &regions, &len, &cap) == 0
          && len == 3 && regions[1].start == 0x5000
          && regions[2].end == 0xa000);

    /* Membership: exact start included, exact end excluded, gap free. */
    check("start-included",
          e9_is_in_exclude_region(regions, len, 0x1000));
    check("end-excluded",
          !e9_is_in_exclude_region(regions, len, 0x2000));
    check("inside-included",
          e9_is_in_exclude_region(regions, len, 0x1fff));
    check("gap-not-excluded",
          !e9_is_in_exclude_region(regions, len, 0x3000));
    check("before-not-excluded",
          !e9_is_in_exclude_region(regions, len, 0xfff));
    check("after-not-excluded",
          !e9_is_in_exclude_region(regions, len, 0xa000));
    free(regions);
    regions = NULL;

    /* Nonzero load bias applied exactly once. */
    check("load-bias",
          parse_ok("0x1000-0x2000", 0x400000, &regions, &len, &cap) == 0
          && len == 1 && regions[0].start == 0x401000
          && regions[0].end == 0x402000);
    check("load-bias-membership",
          e9_is_in_exclude_region(regions, len, 0x401000)
          && !e9_is_in_exclude_region(regions, len, 0x1000));
    free(regions);
    regions = NULL;

    /* Malformed inputs must fail, never partially parse. */
    check("malformed-hex",
          parse_ok("0x1000-0xzz00", 0, &regions, &len, &cap) != 0 && len == 0);
    check("missing-delimiter",
          parse_ok("0x1000", 0, &regions, &len, &cap) != 0 && len == 0);
    check("reversed-interval",
          parse_ok("0x2000-0x1000", 0, &regions, &len, &cap) != 0 && len == 0);
    check("empty-interval",
          parse_ok("0x1000-0x1000", 0, &regions, &len, &cap) != 0 && len == 0);
    check("trailing-data",
          parse_ok("0x1000-0x2000junk", 0, &regions, &len, &cap) != 0
          && len == 0);
    check("missing-prefix",
          parse_ok("1000-0x2000", 0, &regions, &len, &cap) != 0 && len == 0);
    check("bad-second-prefix",
          parse_ok("0x1000-2000", 0, &regions, &len, &cap) != 0 && len == 0);
    check("overflow-bias",
          parse_ok("0xffffffffffffffff-0xffffffffffffffff",
                   (uintptr_t)1, &regions, &len, &cap) != 0 && len == 0);
    check("overflow-end",
          parse_ok("0x1000-0xffffffffffffffff",
                   (uintptr_t)1, &regions, &len, &cap) != 0 && len == 0);
    check("partial-never-observable",
          parse_ok("0x1000-0x2000,0xzz00-0x3000", 0, &regions, &len, &cap)
          != 0 && len == 0);

    check("range-no-empty-token", parse_ok("0x1000-0x2000,", 0,
                                           &regions, &len, &cap) != 0);
    check("range-no-sign", parse_ok("0x+1000-0x2000", 0,
                                    &regions, &len, &cap) != 0);
    check("range-valid-before-atomic-failure", parse_ok("0x1000-0x2000", 0,
                                                      &regions, &len, &cap) == 0);
    e9_exclude_region *saved = regions;
    check("range-failure-preserves-storage",
          e9_parse_exclude_ranges("0x5000-0x6000,broken", 0,
                                  &regions, &len, &cap) != 0 &&
          regions == saved && len == 1 && regions[0].start == 0x1000);

    /* Repeated initialization must not retain old intervals. */
    check("reinit",
          parse_ok("0x1000-0x2000", 0, &regions, &len, &cap) == 0
          && parse_ok("0x5000-0x6000", 0, &regions, &len, &cap) == 0
          && len == 1 && regions[0].start == 0x5000);
    free(regions);

    if (failures) {
        printf("FAILED %d case(s)\n", failures);
        return 1;
    }
    printf("ALL PASS\n");
    return 0;
}
