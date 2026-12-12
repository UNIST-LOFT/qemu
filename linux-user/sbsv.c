#include "sbsv_internal.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

size_t sbsv_utf8_space_width(const unsigned char* s) {
    /* U+0085, U+00A0, U+1680, U+2000..200A, U+2028..2029,
     * U+202F, U+205F, U+3000. Check each lead byte before reading on. */
    if (s[0] == 0xc2 && (s[1] == 0x85 || s[1] == 0xa0)) {
        return 2;
    }
    if ((s[0] == 0xe1 && s[1] == 0x9a && s[2] == 0x80)
        || (s[0] == 0xe2 && s[1] == 0x80
            && ((s[2] >= 0x80 && s[2] <= 0x8a) || s[2] == 0xa8 || s[2] == 0xa9 || s[2] == 0xaf))
        || (s[0] == 0xe2 && s[1] == 0x81 && s[2] == 0x9f)
        || (s[0] == 0xe3 && s[1] == 0x80 && s[2] == 0x80)) {
        return 3;
    }
    return 0;
}

static char sbsv_escape_code(char ch) {
    switch (ch) {
        case '\b': return 'b';
        case '\t': return 't';
        case '\n': return 'n';
        case '\f': return 'f';
        case '\r': return 'r';
        case '"': case '\\': return ch;
        default: return '\0';
    }
}

static bool sbsv_unescape_char(char escaped, char* out_raw) {
    switch (escaped) {
        case 'b':
            *out_raw = '\b';
            return true;
        case 't':
            *out_raw = '\t';
            return true;
        case 'n':
            *out_raw = '\n';
            return true;
        case 'f':
            *out_raw = '\f';
            return true;
        case 'r':
            *out_raw = '\r';
            return true;
        case '"':
            *out_raw = '"';
            return true;
        case '\\':
            *out_raw = '\\';
            return true;
        case '[':
            *out_raw = '[';
            return true;
        case ']':
            *out_raw = ']';
            return true;
        default:
            return false;
    }
}

static bool sbsv_can_start_quote(const char* start, const char* cursor) {
    if (cursor > start && (unsigned char)cursor[-1] < 0x80 && !sbsv_space_width(cursor - 1)) {
        return false;
    }
    start += sbsv_space_prefix(start);
    if (start == cursor) {
        return true;
    }
    while (start < cursor && !sbsv_space_width(start)) {
        ++start;
    }
    return start < cursor && start + sbsv_space_prefix(start) == cursor;
}

const char* sbsv_status_str(sbsv_status status) {
    switch (status) {
        case SBSV_OK:
            return "ok";
        case SBSV_ERR_INVALID_ARG:
            return "invalid argument";
        case SBSV_ERR_ALLOC:
            return "allocation failed";
        default:
            return "unknown status";
    }
}

sbsv_status sbsv_escape_str(const char* input, char** output) {
    size_t length, i, pos = 0;
    size_t* stack = NULL;
    size_t count = 0, capacity = 0, next_open = 0, depth = 0;
    char* result;

    if (input == NULL || output == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    length = strlen(input);
    if (length > (SIZE_MAX - 1) / 2) {
        return SBSV_ERR_ALLOC;
    }
    /* Only the positions of unmatched openers need to survive this pass. */
    for (i = 0; i < length; ++i) {
        if (input[i] == '[') {
            if (count == capacity) {
                size_t* grown;
                if (capacity > SIZE_MAX / sizeof(size_t) / 2) {
                    free(stack);
                    return SBSV_ERR_ALLOC;
                }
                capacity = capacity == 0 ? 8 : capacity * 2;
                grown = (size_t*)realloc(stack, capacity * sizeof(size_t));
                if (grown == NULL) {
                    free(stack);
                    return SBSV_ERR_ALLOC;
                }
                stack = grown;
            }
            stack[count++] = i;
        } else if (input[i] == ']' && count != 0) {
            --count;
        }
    }

    /* Every input byte expands to at most two bytes. */
    result = (char*)malloc(length * 2 + 1);
    if (result == NULL) {
        free(stack);
        return SBSV_ERR_ALLOC;
    }
    for (i = 0; i < length; ++i) {
        char ch = input[i];
        if (ch == '[') {
            if (next_open < count && stack[next_open] == i) {
                result[pos++] = '\\';
                ++next_open;
            } else {
                ++depth;
            }
        } else if (ch == ']') {
            if (depth == 0) {
                result[pos++] = '\\';
            } else {
                --depth;
            }
        } else {
            char code = sbsv_escape_code(ch);
            if (code != '\0') {
                result[pos++] = '\\';
                ch = code;
            }
        }
        result[pos++] = ch;
    }
    free(stack);
    result[pos] = '\0';
    *output = result;
    return SBSV_OK;
}

sbsv_status sbsv_unescape_str(const char* input, char** output) {
    size_t length;
    size_t i;
    size_t out_len;
    char* result;
    const char* src;
    bool strict;

    if (input == NULL || output == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    src = input;
    length = strlen(input);
    strict = false;
    {
        const char* start = input;
        const char* end = input + length;
        sbsv_trim_view(&start, &end);
        if (start < end && *start == '"') {
            if (end - start < 2 || *(end - 1) != '"') {
                return SBSV_ERR_INVALID_ARG;
            }
            src = start + 1;
            length = (size_t)(end - start - 2);
            strict = true;
        }
    }

    result = (char*)malloc(length + 1);
    if (result == NULL) {
        return SBSV_ERR_ALLOC;
    }

    out_len = 0;
    i = 0;
    while (i < length) {
        if (src[i] == '\\' && i + 1 < length) {
            bool matched;
            char unescaped;

            matched = sbsv_unescape_char(src[i + 1], &unescaped);
            if (matched) {
                result[out_len++] = unescaped;
                i += 2;
                continue;
            }
            if (strict) {
                free(result);
                return SBSV_ERR_INVALID_ARG;
            }
        } else if (strict && (src[i] == '\\' || src[i] == '"')) {
            free(result);
            return SBSV_ERR_INVALID_ARG;
        }

        result[out_len++] = src[i];
        i += 1;
    }

    result[out_len] = '\0';
    *output = result;
    return SBSV_OK;
}

sbsv_status sbsv_scan_tokens(
    const char* line, size_t length, sbsv_scan_mode mode, sbsv_token_buffer* buffer
) {
    size_t level = 0;
    bool quote = false;
    char* start = NULL;
    char* cursor;
    const char* limit;

    buffer->count = 0;
    buffer->partial = NULL;
    if (buffer->items == NULL || length > buffer->capacity) {
        /* Even empty tokens use two brackets each. */
        size_t slots = length / 2 + 1;
        char** grown;
        if (length == SIZE_MAX || slots > (SIZE_MAX - length - 1) / sizeof(char*)) {
            return SBSV_ERR_ALLOC;
        }
        grown = (char**)realloc(buffer->items, slots * sizeof(char*) + length + 1);
        if (grown == NULL) {
            return SBSV_ERR_ALLOC;
        }
        buffer->items = grown;
        buffer->capacity = length;
    }
    cursor = (char*)(buffer->items + buffer->capacity / 2 + 1);
    memcpy(cursor, line, length);
    cursor[length] = '\0';
    limit = cursor + length;
    for (; *cursor != '\0'; ++cursor) {
        char ch = *cursor;
        if (ch == '\\' && level != 0) {
            if (cursor[1] != '\0') {
                ++cursor;
            }
        } else if (ch == '"' && level != 0 && (quote || sbsv_can_start_quote(start, cursor))) {
            quote = !quote;
        } else if (!quote && ch == '[') {
            if (level++ == 0) {
                start = cursor + 1;
                /* For long fields let libc scan runs of ordinary bytes.
                 * Leave the closing bracket to the usual trimming path. */
                if (limit - start >= 64) {
                    char* end = strchr(start, ']');
                    if (end != NULL && end - start >= 64) {
                        size_t span = (size_t)(end - start);
                        if (memchr(start, '[', span) == NULL
                            && memchr(start, '\\', span) == NULL
                            && memchr(start, '"', span) == NULL) {
                            cursor = end - 1;
                        }
                    }
                }
            }
        } else if (!quote && ch == ']') {
            if (level == 0) {
                if (mode != SBSV_SCAN_LENIENT) {
                    return SBSV_ERR_INVALID_ARG;
                }
            } else if (--level == 0) {
                const char* first = start;
                const char* end = cursor;
                sbsv_trim_view(&first, &end);
                /* Records need blank positions to detect broken schema paths.
                 * List elements are filtered before unescaping, so [""] survives. */
                if (first != end || mode == SBSV_SCAN_RECORD) {
                    *(char*)end = '\0';
                    buffer->items[buffer->count++] = (char*)first;
                }
            }
        }
    }
    if (level != 0) {
        buffer->partial = start;
        return SBSV_ERR_INVALID_ARG;
    }
    return SBSV_OK;
}

static sbsv_status sbsv_tokenize_line_internal(const char* line, sbsv_token_list* out_tokens, sbsv_scan_mode mode) {
    sbsv_token_buffer buffer = {0};
    sbsv_status status;
    if (line == NULL || out_tokens == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    memset(out_tokens, 0, sizeof(*out_tokens));
    status = sbsv_scan_tokens(line, strlen(line), mode, &buffer);
    if (status != SBSV_OK || buffer.count == 0) {
        free(buffer.items);
        return status;
    }
    out_tokens->items = buffer.items;
    out_tokens->count = buffer.count;
    out_tokens->allocation = buffer.items;
    return SBSV_OK;
}

sbsv_status sbsv_tokenize_line(const char* line, sbsv_token_list* out_tokens) {
    return sbsv_tokenize_line_internal(line, out_tokens, SBSV_SCAN_LENIENT);
}
sbsv_status sbsv_tokenize_line_strict(const char* line, sbsv_token_list* out_tokens) {
    return sbsv_tokenize_line_internal(line, out_tokens, SBSV_SCAN_STRICT);
}

void sbsv_free_token_list(sbsv_token_list* tokens) {
    if (tokens == NULL) {
        return;
    }

    free(tokens->allocation);
    tokens->items = NULL;
    tokens->count = 0;
    tokens->allocation = NULL;
}

void sbsv_free_string(char* value) {
    free(value);
}
