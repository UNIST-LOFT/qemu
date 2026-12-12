#ifndef SBSV_INTERNAL_H
#define SBSV_INTERNAL_H

#include "../include/sbsv.h"

/* Match Python str.isspace() on UTF-8 input, without treating payload
 * bytes as locale-dependent characters. All inputs are NUL-terminated. */
size_t sbsv_utf8_space_width(const unsigned char* s);

static inline size_t sbsv_space_width(const char* s) {
    unsigned char c = (unsigned char)*s;
    if (c < 0x80) {
        return (c >= 9 && c <= 13) || (c >= 28 && c <= 32);
    }
    return sbsv_utf8_space_width((const unsigned char*)s);
}

static inline size_t sbsv_space_prefix(const char* s) {
    const char* p = s;
    size_t width;
    while ((width = sbsv_space_width(p)) != 0) {
        p += width;
    }
    return (size_t)(p - s);
}

static inline void sbsv_trim_view(const char** start, const char** end) {
    size_t width;
    while (*start < *end && (width = sbsv_space_width(*start)) != 0) {
        *start += width;
    }
    while (*end > *start) {
        const char* last = *end - 1;
        while (last > *start && ((unsigned char)*last & 0xc0) == 0x80) {
            --last;
        }
        if (sbsv_space_width(last) != (size_t)(*end - last)) {
            break;
        }
        *end = last;
    }
}

/* Reuse the packed pointer table and token bytes across lines. On a syntax
 * error the completed tokens and any unfinished token remain available for
 * deciding whether the line belongs to an ignored schema. Free items once. */
typedef struct {
    char** items;
    size_t capacity;
    size_t count;
    char* partial;
} sbsv_token_buffer;

typedef enum {
    SBSV_SCAN_LENIENT,
    SBSV_SCAN_STRICT,
    SBSV_SCAN_RECORD
} sbsv_scan_mode;

sbsv_status sbsv_scan_tokens(
    const char* line, size_t length, sbsv_scan_mode mode, sbsv_token_buffer* buffer
);

/* Batch consumers own the detached rows. A reader keeps the current
 * position and token scratch space, never a second index of those rows. */
typedef struct {
    const char* cursor;
    const char* end;
    const char* line;
    size_t length;
    size_t line_number;
    sbsv_token_buffer tokens;
} sbsv_reader;

typedef struct {
    sbsv_row** rows;
    size_t count;
    size_t capacity;
} sbsv_row_batch;

sbsv_status sbsv_parse_line_buffer(
    sbsv_parser* parser, const char* line, size_t length, size_t line_number,
    sbsv_token_buffer* tokens, sbsv_row** detached
);
sbsv_status sbsv_read_batch(
    sbsv_parser* parser, sbsv_reader* reader, sbsv_row_batch* batch, size_t limit
);
void sbsv_clear_batch(sbsv_row_batch* batch);

/* Index in registration order, stable across reallocations of parser schemas. */
size_t sbsv_row_schema_index(const sbsv_row* row);

#endif
