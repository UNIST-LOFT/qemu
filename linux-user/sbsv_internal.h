#ifndef SBSV_INTERNAL_H
#define SBSV_INTERNAL_H

#include "../include/sbsv.h"

/* Reuse the packed pointer table and token bytes across lines. On a syntax
 * error the completed tokens and any unfinished token remain available for
 * deciding whether the line belongs to an ignored schema. Free items once. */
typedef struct {
    char** items;
    size_t capacity;
    size_t count;
    char* partial;
} sbsv_token_buffer;

sbsv_status sbsv_scan_tokens(
    const char* line, size_t length, int strict, sbsv_token_buffer* buffer
);

/* Batch consumers own the detached rows. A reader keeps the current
 * position and token scratch space, never a second index of those rows. */
typedef struct {
    const char* cursor;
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
