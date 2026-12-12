#include "sbsv_internal.h"

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
    FIELD_INT, FIELD_HEX, FIELD_FLOAT, FIELD_STR, FIELD_BOOL, FIELD_NULL, FIELD_CUSTOM
} sbsv_field_kind;

typedef struct {
    sbsv_field_kind kind;
    size_t list_depth;
    size_t custom_index;
} sbsv_field_type;

struct sbsv_schema_field {
    char* name_with_tag;
    char* name;
    size_t name_length;
    char* type_name;
    sbsv_field_type type;
    int nullable;
};

struct sbsv_schema {
    char* name;
    size_t index;
    sbsv_schema_field* fields;
    size_t field_count;
    size_t field_capacity;
    sbsv_row** rows;
    size_t row_count;
    size_t row_capacity;
};

typedef struct {
    char* name;
    sbsv_custom_type_fn converter;
    void* user_data;
} sbsv_custom_type;

typedef struct {
    char* name;
    size_t start_schema_index;
    size_t end_schema_index;
    sbsv_index_range* ranges;
    size_t range_count;
    size_t range_capacity;
    long long start_index;
} sbsv_group;

typedef struct {
    char* literal;
    sbsv_schema_field capture;
    int is_capture;
} sbsv_ignore_prefix_token;

/* Entries borrow a complete schema name. A '$' at name[length] marks
 * a proper prefix. Store indices, not pointers into the growable array. */
typedef struct {
    const char* name;
    size_t length;
    size_t index;
} sbsv_schema_entry;

typedef struct {
    sbsv_row row;
    size_t schema_index;
    sbsv_field fields[];
} sbsv_row_storage;

struct sbsv_parser {
    int ignore_unknown;
    char* last_error;

    sbsv_schema* schemas;
    size_t schema_count;
    size_t schema_capacity;
    sbsv_schema_entry* schema_table;
    size_t entry_count;
    size_t table_capacity;

    sbsv_custom_type* custom_types;
    size_t custom_type_count;
    size_t custom_type_capacity;

    sbsv_group* groups;
    size_t group_count;
    size_t group_capacity;

    sbsv_ignore_prefix_token* ignored_prefix;
    size_t ignored_prefix_count;
    size_t saved_field_count;

    sbsv_row** rows;
    size_t row_count;
    size_t row_capacity;
};

struct sbsv_body_parser {
    sbsv_parser common;
    sbsv_schema schema;
};

static sbsv_status sbsv_parse_row_for_schema(
    sbsv_parser* parser,
    const sbsv_schema* schema,
    char** tokens,
    size_t token_count,
    size_t start,
    sbsv_row** out_row
);

static void sbsv_parser_set_error(sbsv_parser* parser, const char* format, ...) {
    va_list args;
    va_list copy;
    int needed;
    char* message;

    if (parser == NULL || format == NULL) {
        return;
    }

    va_start(args, format);
    va_copy(copy, args);
    needed = vsnprintf(NULL, 0, format, args);
    va_end(args);
    if (needed < 0) {
        va_end(copy);
        return;
    }

    message = (char*)malloc((size_t)needed + 1);
    if (message != NULL) {
        vsnprintf(message, (size_t)needed + 1, format, copy);
        /* The old detail may be an argument to this outer error. */
        free(parser->last_error);
        parser->last_error = message;
    }
    va_end(copy);
}

static char* sbsv_strdup_local(const char* value) {
    size_t len;
    char* out;

    if (value == NULL) {
        return NULL;
    }

    len = strlen(value);
    out = (char*)malloc(len + 1);
    if (out == NULL) {
        return NULL;
    }

    memcpy(out, value, len + 1);
    return out;
}

static int sbsv_validate_name_range(const char* name, size_t len) {
    size_t i;

    if (name == NULL || len == 0) {
        return 0;
    }
    for (i = 0; i < len; ++i) {
        unsigned char ch = (unsigned char)name[i];
        if (!(isalnum(ch) || ch == '_' || ch == '-')) {
            return 0;
        }
    }
    return 1;
}

static int sbsv_validate_name(const char* name) {
    if (name == NULL) {
        return 0;
    }
    return sbsv_validate_name_range(name, strlen(name));
}

static int sbsv_validate_tagged_field_name(const char* name) {
    const char* start;
    const char* cursor;

    if (name == NULL || name[0] == '\0') {
        return 0;
    }

    start = name;
    cursor = name;
    while (1) {
        if (*cursor == '$' || *cursor == '\0') {
            size_t len = (size_t)(cursor - start);
            if (!sbsv_validate_name_range(start, len)) {
                return 0;
            }
            if (*cursor == '\0') {
                return 1;
            }
            start = cursor + 1;
        }
        cursor += 1;
    }
}

static void sbsv_trim_inplace(char* value) {
    const char* start = value;
    const char* end = value + strlen(value);
    sbsv_trim_view(&start, &end);
    if (start != value) {
        memmove(value, start, (size_t)(end - start));
    }
    value[end - start] = '\0';
}

static sbsv_status sbsv_grow_array(void** ptr, size_t elem_size, size_t* capacity, size_t needed) {
    void* new_ptr;
    size_t new_capacity;

    if (needed <= *capacity) {
        return SBSV_OK;
    }

    new_capacity = (*capacity == 0) ? 4 : (*capacity * 2);
    while (new_capacity < needed) {
        if (new_capacity > SIZE_MAX / 2) {
            return SBSV_ERR_ALLOC;
        }
        new_capacity *= 2;
    }

    if (elem_size != 0 && new_capacity > SIZE_MAX / elem_size) {
        return SBSV_ERR_ALLOC;
    }

    new_ptr = realloc(*ptr, elem_size * new_capacity);
    if (new_ptr == NULL) {
        return SBSV_ERR_ALLOC;
    }

    *ptr = new_ptr;
    *capacity = new_capacity;
    return SBSV_OK;
}

void sbsv_value_init(sbsv_value* value) {
    if (value == NULL) {
        return;
    }

    value->type = SBSV_VALUE_NULL;
    value->data.int_value = 0;
    value->custom_free = NULL;
}

void sbsv_value_clear(sbsv_value* value) {
    size_t i;

    if (value == NULL) {
        return;
    }

    if (value->type == SBSV_VALUE_STRING || value->type == SBSV_VALUE_BIG_INT || value->type == SBSV_VALUE_BIG_HEX) {
        free(value->data.string_value);
    }

    if (value->type == SBSV_VALUE_LIST) {
        for (i = 0; i < value->data.list.count; ++i) {
            sbsv_value_clear(&value->data.list.items[i]);
        }
        free(value->data.list.items);
    }

    if (value->type == SBSV_VALUE_CUSTOM && value->custom_free != NULL && value->data.custom_ptr != NULL) {
        value->custom_free(value->data.custom_ptr);
    }

    sbsv_value_init(value);
}

sbsv_status sbsv_value_set_string(sbsv_value* value, const char* string_value) {
    char* copy;

    if (value == NULL || string_value == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    copy = sbsv_strdup_local(string_value);
    if (copy == NULL) {
        return SBSV_ERR_ALLOC;
    }

    sbsv_value_clear(value);
    value->type = SBSV_VALUE_STRING;
    value->data.string_value = copy;
    return SBSV_OK;
}

sbsv_status sbsv_value_set_custom_ptr(sbsv_value* value, void* custom_ptr, sbsv_custom_free_fn custom_free) {
    if (value == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    sbsv_value_clear(value);
    value->type = SBSV_VALUE_CUSTOM;
    value->data.custom_ptr = custom_ptr;
    value->custom_free = custom_free;
    return SBSV_OK;
}

static void sbsv_schema_field_free(sbsv_schema_field* field) {
    if (field == NULL) {
        return;
    }
    if (field->name != field->name_with_tag) {
        free(field->name);
    }
    free(field->name_with_tag);
    free(field->type_name);
}

void sbsv_row_free(sbsv_row* row) {
    size_t i;

    if (row == NULL) {
        return;
    }

    for (i = 0; i < row->field_count; ++i) {
        sbsv_value_clear(&row->fields[i].value);
    }
    free(row);
}

size_t sbsv_row_schema_index(const sbsv_row* row) {
    return ((const sbsv_row_storage*)row)->schema_index;
}

static void sbsv_schema_free(sbsv_schema* schema) {
    size_t i;

    if (schema == NULL) {
        return;
    }

    free(schema->name);
    for (i = 0; i < schema->field_count; ++i) {
        sbsv_schema_field_free(&schema->fields[i]);
    }
    free(schema->fields);
    free(schema->rows);
}

static void sbsv_group_free(sbsv_group* group) {
    if (group == NULL) {
        return;
    }

    free(group->name);
    free(group->ranges);
}

static void sbsv_ignore_prefix_token_free(sbsv_ignore_prefix_token* token) {
    if (token == NULL) {
        return;
    }
    free(token->literal);
    if (token->is_capture) {
        sbsv_schema_field_free(&token->capture);
    }
    memset(token, 0, sizeof(*token));
}

sbsv_parser* sbsv_parser_new(sbsv_parser_flags flags) {
    sbsv_parser* parser = (sbsv_parser*)calloc(1, sizeof(sbsv_parser));
    if (parser == NULL) {
        return NULL;
    }

    parser->ignore_unknown = (flags & SBSV_PARSER_NO_IGNORE_UNKNOWN) ? 0 : 1;
    return parser;
}

void sbsv_parser_clear_rows(sbsv_parser* parser) {
    size_t i;

    if (parser == NULL) {
        return;
    }

    for (i = 0; i < parser->row_count; ++i) {
        sbsv_row_free(parser->rows[i]);
    }
    parser->row_count = 0;

    for (i = 0; i < parser->schema_count; ++i) {
        parser->schemas[i].row_count = 0;
    }
    for (i = 0; i < parser->group_count; ++i) {
        parser->groups[i].range_count = 0;
        parser->groups[i].start_index = -1;
    }
}

static void sbsv_parser_destroy(sbsv_parser* parser) {
    size_t i;

    sbsv_parser_clear_rows(parser);
    free(parser->schema_table);

    for (i = 0; i < parser->schema_count; ++i) {
        sbsv_schema_free(&parser->schemas[i]);
    }
    free(parser->schemas);

    for (i = 0; i < parser->custom_type_count; ++i) {
        free(parser->custom_types[i].name);
    }
    free(parser->custom_types);

    for (i = 0; i < parser->group_count; ++i) {
        sbsv_group_free(&parser->groups[i]);
    }
    free(parser->groups);

    for (i = 0; i < parser->ignored_prefix_count; ++i) {
        sbsv_ignore_prefix_token_free(&parser->ignored_prefix[i]);
    }
    free(parser->ignored_prefix);

    free(parser->rows);

    free(parser->last_error);
}

void sbsv_parser_free(sbsv_parser* parser) {
    if (parser != NULL) {
        sbsv_parser_destroy(parser);
        free(parser);
    }
}

const char* sbsv_parser_last_error(const sbsv_parser* parser) {
    if (parser == NULL) {
        return "invalid parser";
    }
    return parser->last_error;
}

/* Open addressing, no deletions, at most half full. */
static sbsv_schema_entry* sbsv_schema_slot(
    sbsv_schema_entry* table, size_t capacity, const char* name, size_t length
) {
    uint32_t hash = 2166136261u;
    size_t i;
    for (i = 0; i < length; ++i) {
        hash = (hash ^ (unsigned char)name[i]) * 16777619u;
    }
    i = hash & (capacity - 1);
    while (table[i].name != NULL) {
        if (table[i].length == length && memcmp(table[i].name, name, length) == 0) {
            break;
        }
        i = (i + 1) & (capacity - 1);
    }
    return &table[i];
}

static const sbsv_schema_entry* sbsv_lookup(
    const sbsv_parser* parser, const char* name, size_t length
) {
    const sbsv_schema_entry* entry;
    if (parser->table_capacity == 0) {
        return NULL;
    }
    entry = sbsv_schema_slot(parser->schema_table, parser->table_capacity, name, length);
    return entry->name == NULL ? NULL : entry;
}

static sbsv_schema* sbsv_find_schema(const sbsv_parser* parser, const char* name) {
    const sbsv_schema_entry* entry = sbsv_lookup(parser, name, strlen(name));
    if (entry == NULL || entry->name[entry->length] != '\0') {
        return NULL;
    }
    return &parser->schemas[entry->index];
}

static sbsv_status sbsv_reserve_entries(sbsv_parser* parser, size_t needed) {
    size_t capacity = parser->table_capacity ? parser->table_capacity : 8;
    sbsv_schema_entry* table;
    size_t i;

    if (needed <= parser->table_capacity / 2) {
        return SBSV_OK;
    }
    while (needed > capacity / 2) {
        if (capacity > SIZE_MAX / sizeof(*table) / 2) {
            return SBSV_ERR_ALLOC;
        }
        capacity *= 2;
    }
    table = (sbsv_schema_entry*)calloc(capacity, sizeof(*table));
    if (table == NULL) {
        return SBSV_ERR_ALLOC;
    }
    for (i = 0; i < parser->table_capacity; ++i) {
        sbsv_schema_entry entry = parser->schema_table[i];
        if (entry.name != NULL) {
            *sbsv_schema_slot(table, capacity, entry.name, entry.length) = entry;
        }
    }
    free(parser->schema_table);
    parser->schema_table = table;
    parser->table_capacity = capacity;
    return SBSV_OK;
}

static sbsv_status sbsv_register_schema(sbsv_parser* parser, sbsv_schema* schema) {
    const char* name = schema->name;
    size_t length;
    size_t needed = parser->entry_count;
    sbsv_status status;

    /* Check all conflicts and reserve storage before publishing any prefix. */
    for (length = 0; ; ++length) {
        const sbsv_schema_entry* entry;
        if (name[length] != '$' && name[length] != '\0') {
            continue;
        }
        entry = sbsv_lookup(parser, name, length);
        if (entry == NULL) {
            ++needed;
        } else if (name[length] == '\0' || entry->name[length] == '\0') {
            sbsv_parser_set_error(parser, "Schema '%s' conflicts with existing schema '%s'", name, entry->name);
            return SBSV_ERR_INVALID_ARG;
        }
        if (name[length] == '\0') {
            break;
        }
    }

    status = sbsv_grow_array((void**)&parser->schemas, sizeof(sbsv_schema), &parser->schema_capacity, parser->schema_count + 1);
    if (status != SBSV_OK) {
        return status;
    }
    status = sbsv_reserve_entries(parser, needed);
    if (status != SBSV_OK) {
        return status;
    }
    schema->index = parser->schema_count;
    parser->schemas[parser->schema_count++] = *schema;
    for (length = 0; ; ++length) {
        sbsv_schema_entry* entry;
        if (name[length] != '$' && name[length] != '\0') {
            continue;
        }
        entry = sbsv_schema_slot(parser->schema_table, parser->table_capacity, name, length);
        if (entry->name == NULL) {
            entry->name = name;
            entry->length = length;
            entry->index = schema->index;
        }
        if (name[length] == '\0') {
            break;
        }
    }
    parser->entry_count = needed;
    return SBSV_OK;
}

static sbsv_custom_type* sbsv_find_custom_type_in_array(sbsv_custom_type* custom_types, size_t custom_type_count, const char* type_name) {
    size_t i;
    for (i = 0; i < custom_type_count; ++i) {
        if (strcmp(custom_types[i].name, type_name) == 0) {
            return &custom_types[i];
        }
    }
    return NULL;
}

static sbsv_field_kind sbsv_builtin_kind(const char* name, size_t length) {
    static const struct {
        const char* name;
        sbsv_field_kind kind;
    } types[] = {
        {"int", FIELD_INT}, {"hex", FIELD_HEX}, {"float", FIELD_FLOAT},
        {"str", FIELD_STR}, {"bool", FIELD_BOOL}, {"null", FIELD_NULL}
    };
    size_t i;
    for (i = 0; i < sizeof(types) / sizeof(types[0]); ++i) {
        if (strlen(types[i].name) == length && memcmp(name, types[i].name, length) == 0) {
            return types[i].kind;
        }
    }
    return FIELD_CUSTOM;
}

static int sbsv_compile_type(const sbsv_parser* parser, const char* name, sbsv_field_type* type) {
    size_t length = strlen(name);
    size_t i;
    while (length >= 4 && memcmp(name, "list", 4) == 0) {
        if (length < 7 || name[4] != '[' || name[length - 1] != ']') {
            return 0;
        }
        ++type->list_depth;
        name += 5;
        length -= 6;
    }
    type->kind = sbsv_builtin_kind(name, length);
    if (type->kind != FIELD_CUSTOM) {
        return 1;
    }
    /* A prefix can be compiled before more custom types are registered. */
    for (i = 0; i < parser->custom_type_count; ++i) {
        const char* custom = parser->custom_types[i].name;
        if (strlen(custom) == length && memcmp(name, custom, length) == 0) {
            type->custom_index = i;
            return 1;
        }
    }
    return 0;
}

static size_t sbsv_key_length(const char* token) {
    const char* end = token;
    while (*end != '\0' && !sbsv_space_width(end)) {
        ++end;
    }
    return (size_t)(end - token);
}

static void sbsv_split_token(const char* token, const char* delimiter, char** key, char** value) {
    size_t length = (size_t)(delimiter - token);
    char* encoded = (char*)malloc(length + 1);

    *key = NULL;
    *value = NULL;
    if (encoded == NULL) {
        return;
    }
    memcpy(encoded, token, length);
    encoded[length] = '\0';
    sbsv_trim_inplace(encoded);
    if (encoded[0] == '"' || strchr(encoded, '\\') != NULL) {
        sbsv_status status = sbsv_unescape_str(encoded, key);
        free(encoded);
        if (status != SBSV_OK) {
            return;
        }
    } else {
        *key = encoded;
    }

    if (*delimiter == ':') {
        ++delimiter;
    }
    delimiter += sbsv_space_prefix(delimiter);
    *value = sbsv_strdup_local(delimiter);
}

static void sbsv_split_token_default(const char* token, char** key, char** value) {
    sbsv_split_token(token, token + sbsv_key_length(token), key, value);
}

static void sbsv_split_token_schema(const char* token, char** key, char** value) {
    sbsv_split_token(token, token + strcspn(token, ":"), key, value);
}

static sbsv_status sbsv_schema_add_field(sbsv_schema* schema, sbsv_schema_field field) {
    sbsv_status status = sbsv_grow_array((void**)&schema->fields, sizeof(sbsv_schema_field), &schema->field_capacity, schema->field_count + 1);
    if (status != SBSV_OK) {
        return status;
    }

    schema->fields[schema->field_count] = field;
    schema->field_count += 1;
    return SBSV_OK;
}

static sbsv_status sbsv_schema_push_row(sbsv_schema* schema, sbsv_row* row) {
    sbsv_status status = sbsv_grow_array((void**)&schema->rows, sizeof(sbsv_row*), &schema->row_capacity, schema->row_count + 1);
    if (status != SBSV_OK) {
        return status;
    }
    schema->rows[schema->row_count] = row;
    schema->row_count += 1;
    return SBSV_OK;
}

static sbsv_status sbsv_parser_push_row(sbsv_parser* parser, sbsv_row* row) {
    sbsv_status status = sbsv_grow_array((void**)&parser->rows, sizeof(sbsv_row*), &parser->row_capacity, parser->row_count + 1);
    if (status != SBSV_OK) {
        return status;
    }
    parser->rows[parser->row_count] = row;
    parser->row_count += 1;
    return SBSV_OK;
}

static sbsv_status sbsv_parser_add_schema_name_suffix(char** name, const char* suffix) {
    size_t old_len;
    size_t suffix_len;
    char* out;

    old_len = strlen(*name);
    suffix_len = strlen(suffix);
    out = (char*)malloc(old_len + 1 + suffix_len + 1);
    if (out == NULL) {
        return SBSV_ERR_ALLOC;
    }

    memcpy(out, *name, old_len);
    out[old_len] = '$';
    memcpy(out + old_len + 1, suffix, suffix_len + 1);
    free(*name);
    *name = out;
    return SBSV_OK;
}

static sbsv_status sbsv_compile_field(
    sbsv_parser* parser, sbsv_schema* schema, const char* token, int body_only
) {
    sbsv_schema_field field = {0};
    char* key;
    char* value;
    const char* tag;
    size_t length;
    sbsv_status status = SBSV_ERR_INVALID_ARG;

    if (strchr(token, ':') == NULL) {
        sbsv_parser_set_error(parser, "Invalid schema token [%s]: missing type annotation", token);
        return SBSV_ERR_INVALID_ARG;
    }
    sbsv_split_token_schema(token, &key, &value);
    if (key == NULL || value == NULL) {
        free(key);
        free(value);
        return SBSV_ERR_ALLOC;
    }
    field.name_with_tag = key;
    field.type_name = value;
    length = strlen(key);
    if (length > 0 && key[length - 1] == '?') {
        key[length - 1] = '\0';
        field.nullable = 1;
    }
    if (!sbsv_validate_tagged_field_name(key)) {
        sbsv_parser_set_error(parser, "Invalid schema field name '%s': use only [A-Za-z0-9_-] and optional $ tags", key);
    } else if (!sbsv_compile_type(parser, value, &field.type)) {
        sbsv_parser_set_error(parser, "Unsupported type: %s", value);
    } else if (!body_only && schema->field_count == 0 && field.nullable) {
        sbsv_parser_set_error(parser, "Invalid schema %s: first body field '%s' cannot be nullable", schema->name, key);
    } else {
        tag = strchr(key, '$');
        if (tag == NULL) {
            field.name = key;
        } else {
            size_t base_length = (size_t)(tag - key);
            field.name = (char*)malloc(base_length + 1);
            if (field.name == NULL) {
                sbsv_schema_field_free(&field);
                return SBSV_ERR_ALLOC;
            }
            memcpy(field.name, key, base_length);
            field.name[base_length] = '\0';
        }
        field.name_length = strlen(field.name);
        status = sbsv_schema_add_field(schema, field);
    }
    if (status != SBSV_OK) {
        sbsv_schema_field_free(&field);
    }
    return status;
}

static sbsv_status sbsv_compile_schema(
    sbsv_parser* parser, const char* expression, int body_only, sbsv_schema* parsed
) {
    sbsv_token_list tokens;
    size_t i = 0;
    sbsv_status status = sbsv_tokenize_line_strict(expression, &tokens);
    if (status != SBSV_OK) {
        sbsv_parser_set_error(parser, "Invalid schema: failed to tokenize");
        return status;
    }
    if (!body_only) {
        if (tokens.count == 0) {
            sbsv_parser_set_error(parser, "Invalid schema %s: too short", expression);
            status = SBSV_ERR_INVALID_ARG;
            goto done;
        }
        if (!sbsv_validate_name(tokens.items[0])) {
            sbsv_parser_set_error(parser, "Invalid schema name '%s': use only [A-Za-z0-9_-]", tokens.items[0]);
            status = SBSV_ERR_INVALID_ARG;
            goto done;
        }
    }
    parsed->name = sbsv_strdup_local(body_only ? "" : tokens.items[i++]);
    if (parsed->name == NULL) {
        status = SBSV_ERR_ALLOC;
        goto done;
    }
    while (!body_only && i < tokens.count && strchr(tokens.items[i], ':') == NULL) {
        char* key;
        char* value;
        sbsv_split_token_default(tokens.items[i], &key, &value);
        if (key == NULL || value == NULL) {
            status = SBSV_ERR_ALLOC;
        } else if (*value != '\0' || !sbsv_validate_name(key)) {
            sbsv_parser_set_error(parser, "Invalid sub-schema name '%s': use only [A-Za-z0-9_-]", tokens.items[i]);
            status = SBSV_ERR_INVALID_ARG;
        } else {
            status = sbsv_parser_add_schema_name_suffix(&parsed->name, key);
        }
        free(key);
        free(value);
        if (status != SBSV_OK) {
            goto done;
        }
        ++i;
    }
    for (; i < tokens.count; ++i) {
        status = sbsv_compile_field(parser, parsed, tokens.items[i], body_only);
        if (status != SBSV_OK) {
            break;
        }
    }
done:
    sbsv_free_token_list(&tokens);
    return status;
}

sbsv_status sbsv_parser_add_schema(sbsv_parser* parser, const char* schema_expr) {
    sbsv_schema parsed = {0};
    sbsv_status status;
    if (parser == NULL || schema_expr == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    status = sbsv_compile_schema(parser, schema_expr, 0, &parsed);
    if (status == SBSV_OK) {
        status = sbsv_register_schema(parser, &parsed);
    }
    if (status != SBSV_OK) {
        sbsv_schema_free(&parsed);
    }
    return status;
}

sbsv_status sbsv_parser_add_custom_type(
    sbsv_parser* parser,
    const char* type_name,
    sbsv_custom_type_fn converter,
    void* user_data
) {
    sbsv_custom_type* existing;
    sbsv_status status;

    if (parser == NULL || type_name == NULL || converter == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    if (parser->schema_count > 0) {
        sbsv_parser_set_error(parser, "add_custom_type() must be called before add_schema()");
        return SBSV_ERR_INVALID_ARG;
    }
    if (!sbsv_validate_name(type_name)) {
        sbsv_parser_set_error(parser, "Invalid custom type name '%s': use only [A-Za-z0-9_-]", type_name);
        return SBSV_ERR_INVALID_ARG;
    }
    if (sbsv_builtin_kind(type_name, strlen(type_name)) != FIELD_CUSTOM) {
        sbsv_parser_set_error(parser, "Cannot replace built-in type '%s'", type_name);
        return SBSV_ERR_INVALID_ARG;
    }

    existing = sbsv_find_custom_type_in_array(parser->custom_types, parser->custom_type_count, type_name);
    if (existing != NULL) {
        existing->converter = converter;
        existing->user_data = user_data;
        return SBSV_OK;
    }

    status = sbsv_grow_array((void**)&parser->custom_types, sizeof(sbsv_custom_type), &parser->custom_type_capacity, parser->custom_type_count + 1);
    if (status != SBSV_OK) {
        return status;
    }

    parser->custom_types[parser->custom_type_count].name = sbsv_strdup_local(type_name);
    if (parser->custom_types[parser->custom_type_count].name == NULL) {
        return SBSV_ERR_ALLOC;
    }
    parser->custom_types[parser->custom_type_count].converter = converter;
    parser->custom_types[parser->custom_type_count].user_data = user_data;
    parser->custom_type_count += 1;
    return SBSV_OK;
}

sbsv_status sbsv_parser_ignore_prefix(
    sbsv_parser* parser,
    const char* prefix,
    int save_ignored
) {
    sbsv_token_list tokens;
    sbsv_ignore_prefix_token* parsed_tokens = NULL;
    size_t parsed_count = 0;
    size_t parsed_capacity = 0;
    size_t saved_count = 0;
    size_t i;
    sbsv_status status;

    if (parser == NULL || prefix == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    if (parser->schema_count > 0) {
        sbsv_parser_set_error(parser, "ignore_prefix() must be called before add_schema()");
        return SBSV_ERR_INVALID_ARG;
    }

    memset(&tokens, 0, sizeof(tokens));
    status = sbsv_tokenize_line_strict(prefix, &tokens);
    if (status != SBSV_OK || tokens.count == 0) {
        sbsv_parser_set_error(parser, "Invalid ignore prefix %s: too short", prefix);
        sbsv_free_token_list(&tokens);
        return status == SBSV_OK ? SBSV_ERR_INVALID_ARG : status;
    }

    for (i = 0; i < tokens.count; ++i) {
        char* key = NULL;
        char* value = NULL;
        sbsv_ignore_prefix_token token;

        memset(&token, 0, sizeof(token));
        if (tokens.items[i][0] != '$') {
            token.literal = sbsv_strdup_local(tokens.items[i]);
            if (token.literal == NULL) {
                status = SBSV_ERR_ALLOC;
                goto fail;
            }
        } else {
            sbsv_split_token_schema(tokens.items[i], &key, &value);
            if (key == NULL || value == NULL) {
                free(key);
                free(value);
                status = SBSV_ERR_ALLOC;
                goto fail;
            }
            const char* capture_name = key + 1;
            if (!sbsv_validate_name(capture_name)) {
                sbsv_parser_set_error(parser, "Invalid ignored prefix name '%s': use only [A-Za-z0-9_-]", capture_name);
                free(key);
                free(value);
                status = SBSV_ERR_INVALID_ARG;
                goto fail;
            }
            if (value[0] == '\0') {
                free(value);
                value = sbsv_strdup_local("str");
                if (value == NULL) {
                    free(key);
                    status = SBSV_ERR_ALLOC;
                    goto fail;
                }
            }
            if (!sbsv_compile_type(parser, value, &token.capture.type)) {
                sbsv_parser_set_error(parser, "Unsupported type: %s", value);
                free(key);
                free(value);
                status = SBSV_ERR_INVALID_ARG;
                goto fail;
            }

            token.is_capture = 1;
            token.capture.name_with_tag = key;
            token.capture.name = key;
            token.capture.type_name = value;
            ++saved_count;
        }

        status = sbsv_grow_array((void**)&parsed_tokens, sizeof(sbsv_ignore_prefix_token), &parsed_capacity, parsed_count + 1);
        if (status != SBSV_OK) {
            sbsv_ignore_prefix_token_free(&token);
            goto fail;
        }
        parsed_tokens[parsed_count] = token;
        parsed_count += 1;
    }

    for (i = 0; i < parser->ignored_prefix_count; ++i) {
        sbsv_ignore_prefix_token_free(&parser->ignored_prefix[i]);
    }
    free(parser->ignored_prefix);
    parser->ignored_prefix = parsed_tokens;
    parser->ignored_prefix_count = parsed_count;
    parser->saved_field_count = save_ignored ? saved_count : 0;
    sbsv_free_token_list(&tokens);
    return SBSV_OK;

fail:
    for (i = 0; i < parsed_count; ++i) {
        sbsv_ignore_prefix_token_free(&parsed_tokens[i]);
    }
    free(parsed_tokens);
    sbsv_free_token_list(&tokens);
    return status;
}

sbsv_body_parser* sbsv_body_parser_new(void) {
    return (sbsv_body_parser*)calloc(1, sizeof(sbsv_body_parser));
}

void sbsv_body_parser_free(sbsv_body_parser* parser) {
    if (parser != NULL) {
        sbsv_schema_free(&parser->schema);
        sbsv_parser_destroy(&parser->common);
        free(parser);
    }
}

const char* sbsv_body_parser_last_error(const sbsv_body_parser* parser) {
    return parser == NULL ? "invalid parser" : parser->common.last_error;
}

sbsv_status sbsv_body_parser_add_custom_type(
    sbsv_body_parser* parser,
    const char* type_name,
    sbsv_custom_type_fn converter,
    void* user_data
) {
    if (parser == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    if (parser->schema.name != NULL) {
        sbsv_parser_set_error(&parser->common, "add_custom_type() must be called before set_schema()");
        return SBSV_ERR_INVALID_ARG;
    }
    return sbsv_parser_add_custom_type(&parser->common, type_name, converter, user_data);
}

sbsv_status sbsv_body_parser_set_schema(sbsv_body_parser* parser, const char* schema_body) {
    sbsv_schema parsed = {0};
    sbsv_status status;
    if (parser == NULL || schema_body == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    status = sbsv_compile_schema(&parser->common, schema_body, 1, &parsed);
    if (status != SBSV_OK) {
        sbsv_schema_free(&parsed);
        return status;
    }
    sbsv_schema_free(&parser->schema);
    parser->schema = parsed;
    return SBSV_OK;
}

sbsv_status sbsv_body_parser_parse(
    sbsv_body_parser* parser,
    const char* body,
    sbsv_row** out_row
) {
    sbsv_token_list tokens;
    sbsv_status status;
    if (parser == NULL || body == NULL || out_row == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    *out_row = NULL;
    if (parser->schema.name == NULL) {
        sbsv_parser_set_error(&parser->common, "schema body is not set");
        return SBSV_ERR_INVALID_ARG;
    }
    status = sbsv_tokenize_line_strict(body, &tokens);
    if (status != SBSV_OK) {
        sbsv_parser_set_error(&parser->common, "Invalid body: failed to tokenize");
        return status;
    }
    status = sbsv_parse_row_for_schema(&parser->common, &parser->schema, tokens.items, tokens.count, 0, out_row);
    sbsv_free_token_list(&tokens);
    return status;
}

static int sbsv_schema_need_parsing(const char* schema_name) {
    size_t len;
    if (schema_name == NULL) {
        return 0;
    }
    len = strlen(schema_name);
    return len >= 2 && schema_name[0] == '[' && schema_name[len - 1] == ']';
}

static sbsv_status sbsv_schema_name_from_expr(const char* schema_expr, char** out_name) {
    sbsv_token_list tokens;
    char* name;
    size_t i;
    sbsv_status status;

    *out_name = NULL;

    memset(&tokens, 0, sizeof(tokens));
    status = sbsv_tokenize_line_strict(schema_expr, &tokens);
    if (status != SBSV_OK) {
        return status;
    }

    if (tokens.count == 0) {
        sbsv_free_token_list(&tokens);
        return SBSV_ERR_INVALID_ARG;
    }

    name = sbsv_strdup_local(tokens.items[0]);
    if (name == NULL) {
        sbsv_free_token_list(&tokens);
        return SBSV_ERR_ALLOC;
    }

    for (i = 1; i < tokens.count; ++i) {
        char* key = NULL;
        char* value = NULL;
        sbsv_status add_status;

        sbsv_split_token_default(tokens.items[i], &key, &value);
        if (key == NULL || value == NULL) {
            free(key);
            free(value);
            free(name);
            sbsv_free_token_list(&tokens);
            return SBSV_ERR_ALLOC;
        }

        if (strlen(value) == 0) {
            add_status = sbsv_parser_add_schema_name_suffix(&name, key);
            free(key);
            free(value);
            if (add_status != SBSV_OK) {
                free(name);
                sbsv_free_token_list(&tokens);
                return add_status;
            }
        } else {
            free(key);
            free(value);
            break;
        }
    }

    sbsv_free_token_list(&tokens);
    *out_name = name;
    return SBSV_OK;
}

static sbsv_status sbsv_resolve_schema(
    const sbsv_parser* parser, const char* expression, sbsv_schema** schema
) {
    char* name = NULL;
    if (expression == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    if (sbsv_schema_need_parsing(expression)) {
        sbsv_status status = sbsv_schema_name_from_expr(expression, &name);
        if (status != SBSV_OK) {
            return status;
        }
        expression = name;
    }
    *schema = sbsv_find_schema(parser, expression);
    free(name);
    return *schema == NULL ? SBSV_ERR_INVALID_ARG : SBSV_OK;
}

sbsv_status sbsv_parser_add_group(
    sbsv_parser* parser,
    const char* group_name,
    const char* start_schema,
    const char* end_schema
) {
    sbsv_group group;
    sbsv_schema* start;
    sbsv_schema* end;
    sbsv_status status;

    if (parser == NULL || group_name == NULL || start_schema == NULL || end_schema == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    status = sbsv_resolve_schema(parser, start_schema, &start);
    if (status == SBSV_OK) {
        status = sbsv_resolve_schema(parser, end_schema, &end);
    }
    if (status != SBSV_OK) {
        sbsv_parser_set_error(parser, "Invalid group schema: start=%s end=%s", start_schema, end_schema);
        return status;
    }
    memset(&group, 0, sizeof(group));
    group.name = sbsv_strdup_local(group_name);
    if (group.name == NULL) {
        return SBSV_ERR_ALLOC;
    }
    group.start_schema_index = start->index;
    group.end_schema_index = end->index;
    group.start_index = -1;

    status = sbsv_grow_array((void**)&parser->groups, sizeof(sbsv_group), &parser->group_capacity, parser->group_count + 1);
    if (status != SBSV_OK) {
        free(group.name);
        return status;
    }

    parser->groups[parser->group_count] = group;
    parser->group_count += 1;
    return SBSV_OK;
}

static sbsv_status sbsv_parse_value(
    sbsv_parser* parser,
    const sbsv_field_type* type,
    size_t depth,
    const char* raw,
    sbsv_value* out_value
);

static int sbsv_ascii_equal_case(const char* value, const char* expected) {
    while (*value != '\0' && *expected != '\0') {
        if (
            tolower((unsigned char)*value)
            != tolower((unsigned char)*expected)
        ) {
            return 0;
        }
        value += 1;
        expected += 1;
    }
    return *value == '\0' && *expected == '\0';
}

static int sbsv_number_digit(unsigned char c, int hex) {
    return (c >= '0' && c <= '9')
        || (hex && ((c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f')));
}

/* Python allows single separators between digits and immediately after
 * the hex prefix. Validate before removal so e.g. "1_e2" stays invalid. */
static int sbsv_remove_separators(char* number, int hex) {
    const char* digits = number;
    char* read;
    char* write = number;
    if (*digits == '-' || *digits == '+') {
        ++digits;
    }
    for (read = number; *read != '\0'; ++read) {
        if (*read == '_') {
            int after_prefix = hex && read - digits == 2 && digits[0] == '0'
                && (digits[1] == 'x' || digits[1] == 'X');
            if ((!after_prefix && (read == number || !sbsv_number_digit(read[-1], hex)))
                || !sbsv_number_digit(read[1], hex)) {
                return 0;
            }
        } else {
            *write++ = *read;
        }
    }
    *write = '\0';
    return 1;
}

static int sbsv_float_syntax_supported(const char* value) {
    const char* cursor = value;
    int has_digit = 0;

    if (*cursor == '+' || *cursor == '-') {
        cursor += 1;
    }
    if (
        sbsv_ascii_equal_case(cursor, "inf")
        || sbsv_ascii_equal_case(cursor, "infinity")
        || sbsv_ascii_equal_case(cursor, "nan")
    ) {
        return 1;
    }
    while (*cursor >= '0' && *cursor <= '9') {
        has_digit = 1;
        cursor += 1;
    }
    if (*cursor == '.') {
        cursor += 1;
        while (*cursor >= '0' && *cursor <= '9') {
            has_digit = 1;
            cursor += 1;
        }
    }
    if (!has_digit) {
        return 0;
    }
    if (*cursor == 'e' || *cursor == 'E') {
        int exponent_digit = 0;
        cursor += 1;
        if (*cursor == '+' || *cursor == '-') {
            cursor += 1;
        }
        while (*cursor >= '0' && *cursor <= '9') {
            exponent_digit = 1;
            cursor += 1;
        }
        if (!exponent_digit) {
            return 0;
        }
    }
    return *cursor == '\0';
}

static int sbsv_parse_bool(const char* value, int* out_bool) {
    char lowered[16];
    size_t len = strlen(value);
    size_t i;
    if (len >= sizeof(lowered)) {
        return 0;
    }
    for (i = 0; i < len; ++i) {
        lowered[i] = (char)tolower((unsigned char)value[i]);
    }
    lowered[len] = '\0';

    if (strcmp(lowered, "t") == 0 || strcmp(lowered, "true") == 0 || strcmp(lowered, "y") == 0 || strcmp(lowered, "yes") == 0 || strcmp(lowered, "1") == 0) {
        *out_bool = 1;
        return 1;
    }
    if (strcmp(lowered, "f") == 0 || strcmp(lowered, "false") == 0 || strcmp(lowered, "n") == 0 || strcmp(lowered, "no") == 0 || strcmp(lowered, "0") == 0) {
        *out_bool = 0;
        return 1;
    }
    return 0;
}

static sbsv_status sbsv_parse_list_value(
    sbsv_parser* parser,
    const sbsv_field_type* type,
    size_t depth,
    const char* raw,
    sbsv_value* out_value
) {
    sbsv_token_list tokens;
    sbsv_value_list* list = &out_value->data.list;
    size_t i;
    sbsv_status status = sbsv_tokenize_line_strict(raw, &tokens);
    if (status != SBSV_OK) {
        return status;
    }

    out_value->type = SBSV_VALUE_LIST;
    list->count = 0;
    list->items = tokens.count ? (sbsv_value*)calloc(tokens.count, sizeof(*list->items)) : NULL;
    if (tokens.count && list->items == NULL) {
        sbsv_free_token_list(&tokens);
        return SBSV_ERR_ALLOC;
    }
    for (i = 0; i < tokens.count; ++i) {
        ++list->count;
        status = sbsv_parse_value(parser, type, depth - 1, tokens.items[i], &list->items[i]);
        if (status != SBSV_OK) {
            break;
        }
    }
    sbsv_free_token_list(&tokens);
    if (status != SBSV_OK) {
        sbsv_value_clear(out_value);
    }
    return status;
}

/* Parse the magnitude as unsigned so LLONG_MIN and the full hex range fit.
 * After overflow, keep validating digits before retaining the original text. */
static sbsv_status sbsv_parse_integer(
    sbsv_parser* parser, int hex, const char* value, sbsv_value* out
) {
    const char* p = value;
    unsigned long long magnitude = 0;
    int negative, overflow = 0;

    negative = *p == '-';
    if (negative || *p == '+') {
        ++p;
    }
    if (hex && p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) {
        p += 2;
    }
    if (*p == '\0') {
        goto invalid;
    }
    if (hex) {
        for (; *p != '\0'; ++p) {
            unsigned digit = (unsigned char)*p - '0';
            if (digit > 9) {
                digit = ((unsigned char)*p | 32u) - 'a';
                if (digit > 5) {
                    goto invalid;
                }
                digit += 10;
            }
            overflow |= magnitude > ULLONG_MAX / 16;
            magnitude = magnitude * 16 + digit;
        }
    } else {
        for (; *p != '\0'; ++p) {
            unsigned digit = (unsigned char)*p - '0';
            if (digit > 9) {
                goto invalid;
            }
            overflow |= magnitude > ULLONG_MAX / 10
                || (magnitude == ULLONG_MAX / 10 && digit > ULLONG_MAX % 10);
            magnitude = magnitude * 10 + digit;
        }
    }
    if (overflow || (negative && magnitude > (unsigned long long)LLONG_MAX + 1)
        || (!negative && !hex && magnitude > LLONG_MAX)) {
        out->type = hex ? SBSV_VALUE_BIG_HEX : SBSV_VALUE_BIG_INT;
    } else if (!negative && magnitude > LLONG_MAX) {
        out->type = SBSV_VALUE_UINT;
        out->data.uint_value = magnitude;
    } else {
        out->type = SBSV_VALUE_INT;
        if (magnitude > LLONG_MAX) {
            out->data.int_value = LLONG_MIN;
        } else {
            out->data.int_value = negative ? -(long long)magnitude : (long long)magnitude;
        }
    }
    return SBSV_OK;

invalid:
    sbsv_parser_set_error(parser, "Invalid %s value: %s", hex ? "hex" : "int", value);
    return SBSV_ERR_INVALID_ARG;
}

static sbsv_status sbsv_parse_value(
    sbsv_parser* parser,
    const sbsv_field_type* type,
    size_t depth,
    const char* raw,
    sbsv_value* out_value
) {
    char* end_ptr;
    sbsv_custom_type* custom;
    char* decoded = NULL;
    const char* value = raw;
    int numeric = type->kind == FIELD_INT || type->kind == FIELD_HEX || type->kind == FIELD_FLOAT;
    int needs_unescape;

    if (depth != 0) {
        return sbsv_parse_list_value(parser, type, depth, raw, out_value);
    }

    needs_unescape = raw[0] == '"' || strchr(raw, '\\') != NULL;
    if (needs_unescape) {
        sbsv_status status = sbsv_unescape_str(raw, &decoded);
        if (status != SBSV_OK) {
            sbsv_parser_set_error(parser, "Invalid string value: %s", raw);
            return status;
        }
        /* These ASCII separators delimit tokens for str.split(), but are
         * not permitted inside quoted numbers by Python int()/float(). */
        if (numeric && strpbrk(decoded, "\x1c\x1d\x1e\x1f") != NULL) {
            sbsv_parser_set_error(parser, "Invalid numeric whitespace in: %s", raw);
            free(decoded);
            return SBSV_ERR_INVALID_ARG;
        }
        if (type->kind != FIELD_STR && type->kind != FIELD_CUSTOM) {
            sbsv_trim_inplace(decoded);
        }
        value = decoded;
    }

    if (numeric && strchr(value, '_') != NULL) {
        if (decoded == NULL) {
            decoded = sbsv_strdup_local(value);
            if (decoded == NULL) {
                return SBSV_ERR_ALLOC;
            }
        }
        if (!sbsv_remove_separators(decoded, type->kind == FIELD_HEX)) {
            sbsv_parser_set_error(parser, "Invalid numeric separator in: %s", raw);
            free(decoded);
            return SBSV_ERR_INVALID_ARG;
        }
        value = decoded;
    }

    if (type->kind == FIELD_INT || type->kind == FIELD_HEX) {
        sbsv_status status = sbsv_parse_integer(parser, type->kind == FIELD_HEX, value, out_value);
        if (status == SBSV_OK && (out_value->type == SBSV_VALUE_BIG_INT || out_value->type == SBSV_VALUE_BIG_HEX)) {
            out_value->data.string_value = decoded != NULL ? decoded : sbsv_strdup_local(value);
            return out_value->data.string_value == NULL ? SBSV_ERR_ALLOC : SBSV_OK;
        }
        free(decoded);
        return status;
    }

    if (type->kind == FIELD_FLOAT) {
        double parsed;
        if (!sbsv_float_syntax_supported(value)) {
            sbsv_parser_set_error(parser, "Invalid float value: %s", value);
            free(decoded);
            return SBSV_ERR_INVALID_ARG;
        }
        errno = 0;
        parsed = strtod(value, &end_ptr);
        /* Python float() accepts overflow to infinity and gradual underflow. */
        if ((errno != 0 && errno != ERANGE) || *end_ptr != '\0') {
            sbsv_parser_set_error(parser, "Invalid float value: %s", value);
            free(decoded);
            return SBSV_ERR_INVALID_ARG;
        }
        out_value->type = SBSV_VALUE_FLOAT;
        out_value->data.float_value = parsed;
        free(decoded);
        return SBSV_OK;
    }

    if (type->kind == FIELD_STR) {
        if (decoded != NULL) {
            out_value->type = SBSV_VALUE_STRING;
            out_value->data.string_value = decoded;
            return SBSV_OK;
        }
        return sbsv_value_set_string(out_value, value);
    }

    if (type->kind == FIELD_BOOL) {
        int bool_value;
        if (!sbsv_parse_bool(value, &bool_value)) {
            sbsv_parser_set_error(parser, "Invalid boolean value: %s", value);
            free(decoded);
            return SBSV_ERR_INVALID_ARG;
        }
        out_value->type = SBSV_VALUE_BOOL;
        out_value->data.bool_value = bool_value;
        free(decoded);
        return SBSV_OK;
    }

    if (type->kind == FIELD_NULL) {
        if (!sbsv_ascii_equal_case(value, "null")) {
            sbsv_parser_set_error(parser, "Invalid null value: %s", value);
            free(decoded);
            return SBSV_ERR_INVALID_ARG;
        }
        out_value->type = SBSV_VALUE_NULL;
        free(decoded);
        return SBSV_OK;
    }

    custom = &parser->custom_types[type->custom_index];
    sbsv_status status = custom->converter(value, out_value, custom->user_data);
    free(decoded);
    return status;
}

/* Reject an unregistered root without copying or scanning its body. */
static const sbsv_schema_entry* sbsv_lookup_root(
    const sbsv_parser* parser, const char* line, size_t length
) {
    const char* start = (const char*)memchr(line, '[', length);
    const char* end;
    if (start == NULL) {
        return NULL;
    }
    ++start;
    end = (const char*)memchr(start, ']', (size_t)(line + length - start));
    if (end == NULL) {
        return NULL;
    }
    sbsv_trim_view(&start, &end);
    if (memchr(start, '$', (size_t)(end - start)) != NULL) {
        return NULL;
    }
    return sbsv_lookup(parser, start, (size_t)(end - start));
}

/* Join only the leading, valueless tokens. A delimiter needs less space
 * than the two brackets it replaces, so the result fits in the token buffer. */
static const sbsv_schema_entry* sbsv_match_header(
    const sbsv_parser* parser, const sbsv_token_buffer* tokens,
    const sbsv_schema_entry* root, size_t* body, const char** name
) {
    size_t start = parser->ignored_prefix_count;
    size_t length = 0;
    char* joined = NULL;
    size_t i;

    for (i = start; i < tokens->count; ++i) {
        char* token = tokens->items[i];
        size_t key_length = sbsv_key_length(token);
        if (token[key_length] != '\0') {
            break;
        }
        if (key_length == 0) {
            /* A gap cannot join two schema components. Blanks just before
             * a valued field, on the other hand, are unused body tokens. */
            while (i < tokens->count && tokens->items[i][0] == '\0') {
                ++i;
            }
            if (i < tokens->count && tokens->items[i][sbsv_key_length(tokens->items[i])] == '\0') {
                joined = NULL;
            }
            break;
        }
        if (i == start) {
            joined = token;
        } else {
            joined[length++] = '$';
            memmove(joined + length, token, key_length + 1);
        }
        length += key_length;
    }
    *body = i;
    *name = joined;
    if (joined == NULL) {
        return NULL;
    }
    if (root != NULL && i == start + 1) {
        return root;
    }
    return sbsv_lookup(parser, joined, length);
}

static sbsv_status sbsv_group_add_range(sbsv_group* group, sbsv_index_range range) {
    sbsv_status status = sbsv_grow_array((void**)&group->ranges, sizeof(sbsv_index_range), &group->range_capacity, group->range_count + 1);
    if (status != SBSV_OK) {
        return status;
    }
    group->ranges[group->range_count] = range;
    group->range_count += 1;
    return SBSV_OK;
}

static sbsv_status sbsv_parser_append_row(sbsv_parser* parser, sbsv_schema* schema, sbsv_row* row) {
    size_t current_id = parser->row_count;
    size_t schema_index;
    size_t i;
    sbsv_status status;

    schema_index = schema->index;

    row->id = current_id;
    status = sbsv_schema_push_row(schema, row);
    if (status != SBSV_OK) {
        return status;
    }
    status = sbsv_parser_push_row(parser, row);
    if (status != SBSV_OK) {
        schema->row_count -= 1;
        return status;
    }

    for (i = 0; i < parser->group_count; ++i) {
        sbsv_group* group = &parser->groups[i];
        if (group->end_schema_index == schema_index && group->start_index >= 0) {
            sbsv_index_range range;
            if (group->start_schema_index == schema_index) {
                if (current_id == 0) {
                    range.start = 0;
                    range.end = 0;
                } else {
                    range.start = (size_t)group->start_index;
                    range.end = current_id - 1;
                }
            } else {
                range.start = (size_t)group->start_index;
                range.end = current_id;
            }
            status = sbsv_group_add_range(group, range);
            if (status != SBSV_OK) {
                --parser->row_count;
                --schema->row_count;
                return status;
            }
            group->start_index = -1;
        }
    }

    for (i = 0; i < parser->group_count; ++i) {
        sbsv_group* group = &parser->groups[i];
        if (group->start_schema_index == schema_index && group->start_index < 0) {
            group->start_index = (long long)current_id;
        }
    }

    return SBSV_OK;
}

/* The usual key is already in schema order. Only split and unescape a
 * mismatching key if it might be an encoded spelling of the expected name. */
static sbsv_status sbsv_match_field(
    char* token, const sbsv_schema_field* field, const char** value
) {
    size_t length = field->name_length;
    if (strncmp(token, field->name, length) != 0
        || (token[length] != '\0' && !sbsv_space_width(token + length))) {
        char* decoded = NULL;
        char delimiter;
        int matches;
        sbsv_status status;
        length = sbsv_key_length(token);
        if (token[0] != '"' && memchr(token, '\\', length) == NULL) {
            return SBSV_OK;
        }
        delimiter = token[length];
        token[length] = '\0';
        status = sbsv_unescape_str(token, &decoded);
        token[length] = delimiter;
        if (status != SBSV_OK) {
            return status;
        }
        if (*decoded == '\0') {
            free(decoded);
            return SBSV_ERR_INVALID_ARG;
        }
        matches = strcmp(field->name, decoded) == 0;
        free(decoded);
        if (!matches) {
            return SBSV_OK;
        }
    }
    token += length;
    *value = token + sbsv_space_prefix(token);
    return SBSV_OK;
}

static sbsv_status sbsv_parse_row_for_schema(
    sbsv_parser* parser,
    const sbsv_schema* schema,
    char** tokens,
    size_t token_count,
    size_t start,
    sbsv_row** out_row
) {
    sbsv_row_storage* storage;
    sbsv_row* row;
    sbsv_field* dest;
    size_t i;
    size_t field_count = parser->saved_field_count + schema->field_count;
    sbsv_status status = SBSV_OK;

    if (token_count - start < schema->field_count) {
        sbsv_parser_set_error(parser, "Invalid data: expected at least %zu fields, got %zu", schema->field_count, token_count - start);
        return SBSV_ERR_INVALID_ARG;
    }
    if (field_count > (SIZE_MAX - sizeof(*storage)) / sizeof(sbsv_field)) {
        return SBSV_ERR_ALLOC;
    }
    storage = (sbsv_row_storage*)calloc(1, sizeof(*storage) + field_count * sizeof(sbsv_field));
    if (storage == NULL) {
        return SBSV_ERR_ALLOC;
    }
    storage->schema_index = schema->index;
    row = &storage->row;
    row->id = (size_t)-1;
    row->schema_name = schema->name;
    row->field_count = field_count;
    row->fields = storage->fields;
    dest = row->fields;

    for (i = 0; i < parser->ignored_prefix_count; ++i) {
        const sbsv_ignore_prefix_token* prefix = &parser->ignored_prefix[i];
        if (!prefix->is_capture) {
            if (strcmp(tokens[i], prefix->literal) != 0) {
                sbsv_parser_set_error(parser, "Invalid ignored prefix token [%s]: expected [%s]", tokens[i], prefix->literal);
                status = SBSV_ERR_INVALID_ARG;
                goto fail;
            }
        } else if (parser->saved_field_count != 0) {
            dest->name = prefix->capture.name;
            dest->name_with_tag = prefix->capture.name_with_tag;
            const sbsv_field_type* type = &prefix->capture.type;
            status = sbsv_parse_value(parser, type, type->list_depth, tokens[i], &dest->value);
            if (status != SBSV_OK) {
                goto fail;
            }
            ++dest;
        }
    }

    for (i = 0; i < schema->field_count; ++i, ++dest) {
        const sbsv_schema_field* field = &schema->fields[i];
        const char* value = NULL;
        dest->name_with_tag = field->name_with_tag;
        dest->name = field->name;

        while (start < token_count && value == NULL) {
            char* token = tokens[start++];
            if (*token == '\0') {
                continue;
            }
            status = sbsv_match_field(token, field, &value);
            if (status != SBSV_OK) {
                sbsv_parser_set_error(parser, "Invalid field name in [%s]", token);
                goto fail;
            }
        }
        if (value == NULL) {
            sbsv_parser_set_error(parser, "Invalid data: missing key '%s'", field->name);
            status = SBSV_ERR_INVALID_ARG;
            goto fail;
        }
        if (*value == '\0') {
            if (field->nullable) {
                continue; /* zero-initialized SBSV_VALUE_NULL */
            }
            sbsv_parser_set_error(parser, "Invalid data token [%s]: empty value for non-nullable key '%s'", tokens[start - 1], field->name);
            status = SBSV_ERR_INVALID_ARG;
            goto fail;
        }
        status = sbsv_parse_value(parser, &field->type, field->type.list_depth, value, &dest->value);
        if (status != SBSV_OK) {
            sbsv_parser_set_error(
                parser, "Invalid value for key '%s' as type '%s': '%s' (%s)",
                field->name, field->type_name, value,
                parser->last_error ? parser->last_error : "conversion failed"
            );
            goto fail;
        }
    }
    *out_row = row;
    return SBSV_OK;

fail:
    sbsv_row_free(row);
    return status;
}

sbsv_status sbsv_parse_line_buffer(
    sbsv_parser* parser, const char* line, size_t length, size_t line_number,
    sbsv_token_buffer* tokens, sbsv_row** detached
) {
    const sbsv_schema_entry* root = NULL;
    const sbsv_schema_entry* entry;
    const char* name;
    sbsv_schema* schema;
    sbsv_row* row;
    size_t body;
    int width;
    sbsv_status status;
    size_t space;

    while (length != 0 && (space = sbsv_space_width(line)) != 0) {
        line += space;
        length -= space;
    }
    if (length == 0 || *line == '#') {
        return SBSV_OK;
    }
    if (parser->ignore_unknown && parser->ignored_prefix_count == 0) {
        root = sbsv_lookup_root(parser, line, length);
        if (root == NULL) {
            return SBSV_OK;
        }
    }

    if (memchr(line, '\0', length) != NULL) {
        sbsv_parser_set_error(parser, "Parse error (line=%zu): embedded NUL character", line_number);
        return SBSV_ERR_INVALID_ARG;
    }
    status = sbsv_scan_tokens(line, length, SBSV_SCAN_RECORD, tokens);
    if (status == SBSV_ERR_ALLOC) {
        return status;
    }
    entry = sbsv_match_header(parser, tokens, root, &body, &name);
    width = length > INT_MAX ? INT_MAX : (int)length;
    if (entry == NULL || entry->name[entry->length] != '\0') {
        if (parser->ignore_unknown) {
            /* A partial name after a registered prefix may be a broken
             * known sub-schema. An unknown completed header is skippable. */
            if (entry == NULL || body != tokens->count || tokens->partial == NULL) {
                return SBSV_OK;
            }
            sbsv_trim_inplace(tokens->partial);
            if (tokens->partial[sbsv_key_length(tokens->partial)] != '\0') {
                return SBSV_OK;
            }
        } else if (status == SBSV_OK) {
            const char* unknown = name ? name : "<missing>";
            sbsv_parser_set_error(parser, "Parse error (line=%zu, schema=%s, input='%.*s'): Unknown schema '%s'", line_number, unknown, width, line, unknown);
            return SBSV_ERR_INVALID_ARG;
        }
    }
    if (status != SBSV_OK) {
        sbsv_parser_set_error(parser, "Parse error (line=%zu, input='%.*s'): invalid bracket or quote", line_number, width, line);
        return status;
    }
    schema = &parser->schemas[entry->index];
    status = sbsv_parse_row_for_schema(parser, schema, tokens->items, tokens->count, body, &row);
    if (status != SBSV_OK) {
        sbsv_parser_set_error(
            parser, "Parse error (line=%zu, schema=%s, input='%.*s'): %s",
            line_number, schema->name, width, line, parser->last_error ? parser->last_error : "parse error"
        );
        return status;
    }
    if (detached != NULL) {
        *detached = row;
        return SBSV_OK;
    }
    status = sbsv_parser_append_row(parser, schema, row);
    if (status != SBSV_OK) {
        sbsv_row_free(row);
    }
    return status;
}

static sbsv_status sbsv_parser_parse_line_internal(
    sbsv_parser* parser, const char* line, size_t line_number, sbsv_row** detached
) {
    sbsv_token_buffer tokens = {0};
    sbsv_status status;
    if (parser == NULL || line == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    status = sbsv_parse_line_buffer(parser, line, strlen(line), line_number, &tokens, detached);
    free(tokens.items);
    return status;
}

sbsv_status sbsv_parser_parse_line(sbsv_parser* parser, const char* line, size_t line_number) {
    return sbsv_parser_parse_line_internal(parser, line, line_number, NULL);
}

sbsv_status sbsv_parser_parse_line_detached(
    sbsv_parser* parser,
    const char* line,
    size_t line_number,
    sbsv_row** out_row
) {
    if (out_row == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    *out_row = NULL;
    return sbsv_parser_parse_line_internal(parser, line, line_number, out_row);
}

sbsv_status sbsv_parser_finish(sbsv_parser* parser) {
    size_t i;

    if (parser == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    for (i = 0; i < parser->group_count; ++i) {
        sbsv_group* group = &parser->groups[i];
        if (group->start_index >= 0 && parser->row_count > 0) {
            sbsv_index_range range;
            range.start = (size_t)group->start_index;
            range.end = parser->row_count - 1;
            if (sbsv_group_add_range(group, range) != SBSV_OK) {
                return SBSV_ERR_ALLOC;
            }
            group->start_index = -1;
        }
    }
    return SBSV_OK;
}

static sbsv_status sbsv_read_line(sbsv_parser* parser, sbsv_reader* reader, sbsv_row** detached) {
    const char* end = (const char*)memchr(reader->cursor, '\n', (size_t)(reader->end - reader->cursor));
    reader->line = reader->cursor;
    reader->length = (size_t)((end == NULL ? reader->end : end) - reader->line);
    reader->cursor = end == NULL ? reader->end : end + 1;
    return sbsv_parse_line_buffer(parser, reader->line, reader->length,
        ++reader->line_number, &reader->tokens, detached);
}

sbsv_status sbsv_read_batch(
    sbsv_parser* parser, sbsv_reader* reader, sbsv_row_batch* batch, size_t limit
) {
    while (reader->cursor < reader->end && batch->count < limit) {
        sbsv_row* row = NULL;
        sbsv_status status = sbsv_read_line(parser, reader, &row);
        if (status != SBSV_OK) {
            return status;
        }
        if (row != NULL) {
            status = sbsv_grow_array((void**)&batch->rows, sizeof(*batch->rows), &batch->capacity, batch->count + 1);
            if (status != SBSV_OK) {
                sbsv_row_free(row);
                return status;
            }
            batch->rows[batch->count++] = row;
        }
    }
    return SBSV_OK;
}

void sbsv_clear_batch(sbsv_row_batch* batch) {
    size_t i;
    for (i = 0; i < batch->count; ++i) {
        sbsv_row_free(batch->rows[i]);
    }
    batch->count = 0;
}

sbsv_status sbsv_parser_loads(sbsv_parser* parser, const char* content) {
    sbsv_reader reader = {0};
    sbsv_status status = SBSV_OK;

    if (parser == NULL || content == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    reader.cursor = content;
    reader.end = content + strlen(content);
    while (reader.cursor < reader.end && status == SBSV_OK) {
        status = sbsv_read_line(parser, &reader, NULL);
    }
    free(reader.tokens.items);
    return status == SBSV_OK ? sbsv_parser_finish(parser) : status;
}

sbsv_status sbsv_parser_load_file(sbsv_parser* parser, FILE* fp) {
    sbsv_token_buffer tokens = {0};
    char* line = NULL;
    size_t used = 0, capacity = 0, line_number = 1;
    sbsv_status status = SBSV_OK;

    if (parser == NULL || fp == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    for (;;) {
        size_t available;
        status = sbsv_grow_array((void**)&line, 1, &capacity, used + 4096);
        if (status != SBSV_OK) {
            break;
        }
        available = capacity - used;
        if (fgets(line + used, available > INT_MAX ? INT_MAX : (int)available, fp) == NULL) {
            if (ferror(fp)) {
                status = SBSV_ERR_INVALID_ARG;
            } else if (used != 0) {
                status = sbsv_parse_line_buffer(parser, line, used, line_number, &tokens, NULL);
            }
            break;
        }
        used += strlen(line + used);
        if (used != 0 && line[used - 1] == '\n') {
            status = sbsv_parse_line_buffer(parser, line, used - 1, line_number++, &tokens, NULL);
            if (status != SBSV_OK) {
                break;
            }
            used = 0;
        }
    }
    free(line);
    free(tokens.items);
    return status == SBSV_OK ? sbsv_parser_finish(parser) : status;
}

size_t sbsv_parser_row_count(const sbsv_parser* parser) {
    if (parser == NULL) {
        return 0;
    }
    return parser->row_count;
}

const sbsv_row* sbsv_parser_row_at(const sbsv_parser* parser, size_t index) {
    if (parser == NULL || index >= parser->row_count) {
        return NULL;
    }
    return parser->rows[index];
}

static sbsv_status sbsv_copy_row_refs(sbsv_row* const* rows, size_t count, const sbsv_row*** out_rows) {
    const sbsv_row** copied;
    *out_rows = NULL;
    if (count == 0) {
        return SBSV_OK;
    }
    copied = (const sbsv_row**)malloc(sizeof(*copied) * count);
    if (copied == NULL) {
        return SBSV_ERR_ALLOC;
    }
    memcpy(copied, rows, sizeof(*copied) * count);
    *out_rows = copied;
    return SBSV_OK;
}

typedef struct {
    sbsv_row* const* next;
    size_t remaining;
} sbsv_row_cursor;

static void sbsv_sift_down(sbsv_row_cursor* heap, size_t count, size_t root) {
    sbsv_row_cursor cursor = heap[root];
    while (root < count / 2) {
        size_t child = root * 2 + 1;
        if (child + 1 < count && heap[child + 1].next[0]->id < heap[child].next[0]->id) {
            ++child;
        }
        if (cursor.next[0]->id <= heap[child].next[0]->id) {
            break;
        }
        heap[root] = heap[child];
        root = child;
    }
    heap[root] = cursor;
}

sbsv_status sbsv_parser_get_rows_in_order(
    const sbsv_parser* parser,
    const char* const* schemas,
    size_t schema_count,
    const sbsv_row*** out_rows,
    size_t* out_count
) {
    sbsv_row_cursor* heap;
    const sbsv_row** result;
    size_t active = 0, total = 0, i;

    if (parser == NULL || out_rows == NULL || out_count == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }
    *out_rows = NULL;
    *out_count = 0;
    if (schemas == NULL || schema_count == 0) {
        *out_count = parser->row_count;
        return sbsv_copy_row_refs(parser->rows, parser->row_count, out_rows);
    }
    if (schema_count == 1) {
        return sbsv_parser_get_rows(parser, schemas[0], out_rows, out_count);
    }

    /* Each selector has its own cursor, including repeated schema names. */
    heap = (sbsv_row_cursor*)calloc(schema_count, sizeof(*heap));
    if (heap == NULL) {
        return SBSV_ERR_ALLOC;
    }
    for (i = 0; i < schema_count; ++i) {
        sbsv_schema* schema;
        sbsv_status status = sbsv_resolve_schema(parser, schemas[i], &schema);
        if (status != SBSV_OK) {
            free(heap);
            return status;
        }
        if (schema->row_count == 0) {
            continue;
        }
        if (schema->row_count > SIZE_MAX / sizeof(*result) - total) {
            free(heap);
            return SBSV_ERR_ALLOC;
        }
        heap[active].next = schema->rows;
        heap[active].remaining = schema->row_count;
        ++active;
        total += schema->row_count;
    }
    if (active == 0) {
        free(heap);
        return SBSV_OK;
    }
    result = (const sbsv_row**)malloc(total * sizeof(*result));
    if (result == NULL) {
        free(heap);
        return SBSV_ERR_ALLOC;
    }
    for (i = active / 2; i > 0; --i) {
        sbsv_sift_down(heap, active, i - 1);
    }
    i = 0;
    while (active > 1) {
        result[i++] = *heap[0].next++;
        if (--heap[0].remaining == 0) {
            heap[0] = heap[--active];
        }
        sbsv_sift_down(heap, active, 0);
    }
    memcpy(result + i, heap[0].next, heap[0].remaining * sizeof(*result));
    free(heap);
    *out_rows = result;
    *out_count = total;
    return SBSV_OK;
}

sbsv_status sbsv_parser_get_rows_by_index(
    const sbsv_parser* parser,
    const char* schema,
    sbsv_index_range range,
    const sbsv_row*** out_rows,
    size_t* out_count
) {
    sbsv_schema* found;
    sbsv_status status;
    size_t lo, hi, start;

    if (parser == NULL || schema == NULL || out_rows == NULL || out_count == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    *out_rows = NULL;
    *out_count = 0;

    status = sbsv_resolve_schema(parser, schema, &found);
    if (status != SBSV_OK) {
        return status;
    }

    if (range.start > range.end || found->row_count == 0) {
        return SBSV_OK;
    }

    /* Find the first row at or after the inclusive start. */
    lo = 0;
    hi = found->row_count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (found->rows[mid]->id < range.start) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    start = lo;

    /* Compare directly with the end to avoid overflow at SIZE_MAX. */
    hi = found->row_count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (found->rows[mid]->id <= range.end) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    *out_count = lo - start;
    return sbsv_copy_row_refs(found->rows + start, *out_count, out_rows);
}

sbsv_status sbsv_parser_get_rows(
    const sbsv_parser* parser,
    const char* schema,
    const sbsv_row*** out_rows,
    size_t* out_count
) {
    sbsv_schema* found;
    sbsv_status status;

    if (parser == NULL || schema == NULL || out_rows == NULL || out_count == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    *out_rows = NULL;
    *out_count = 0;

    status = sbsv_resolve_schema(parser, schema, &found);
    if (status != SBSV_OK) {
        return status;
    }

    *out_count = found->row_count;
    return sbsv_copy_row_refs(found->rows, found->row_count, out_rows);
}

sbsv_status sbsv_parser_get_group_indices(
    const sbsv_parser* parser,
    const char* group_name,
    sbsv_index_range** out_ranges,
    size_t* out_count
) {
    size_t i;

    if (parser == NULL || group_name == NULL || out_ranges == NULL || out_count == NULL) {
        return SBSV_ERR_INVALID_ARG;
    }

    for (i = 0; i < parser->group_count; ++i) {
        const sbsv_group* group = &parser->groups[i];
        if (strcmp(group->name, group_name) == 0) {
            sbsv_index_range* copied = (sbsv_index_range*)malloc(sizeof(sbsv_index_range) * group->range_count);
            if (group->range_count > 0 && copied == NULL) {
                return SBSV_ERR_ALLOC;
            }
            if (group->range_count > 0) {
                memcpy(copied, group->ranges, sizeof(sbsv_index_range) * group->range_count);
            }
            *out_ranges = copied;
            *out_count = group->range_count;
            return SBSV_OK;
        }
    }

    return SBSV_ERR_INVALID_ARG;
}

void sbsv_free_row_ref_array(const sbsv_row** rows) {
    free((void*)rows);
}

void sbsv_free_group_indices(sbsv_index_range* ranges) {
    free(ranges);
}

const sbsv_value* sbsv_row_get(const sbsv_row* row, const char* key) {
    size_t i;
    if (row == NULL || key == NULL) {
        return NULL;
    }
    for (i = 0; i < row->field_count; ++i) {
        if ((row->fields[i].name_with_tag != NULL && strcmp(row->fields[i].name_with_tag, key) == 0) ||
            (row->fields[i].name != NULL && strcmp(row->fields[i].name, key) == 0)) {
            return &row->fields[i].value;
        }
    }
    return NULL;
}

const char* sbsv_field_name(const sbsv_field* field) {
    if (field == NULL) {
        return NULL;
    }
    return field->name;
}

const char* sbsv_field_name_with_tag(const sbsv_field* field) {
    if (field == NULL) {
        return NULL;
    }
    return field->name_with_tag;
}

const char* sbsv_row_schema_name(const sbsv_row* row) {
    if (row == NULL) {
        return NULL;
    }
    return row->schema_name;
}

size_t sbsv_row_field_count(const sbsv_row* row) {
    if (row == NULL) {
        return 0;
    }
    return row->field_count;
}

const char* sbsv_row_get_string(const sbsv_row* row, const char* key) {
    const sbsv_value* value = sbsv_row_get(row, key);
    if (value == NULL || value->type != SBSV_VALUE_STRING) {
        return NULL;
    }
    return value->data.string_value;
}

unsigned long long sbsv_row_get_uint(const sbsv_row* row, const char* key, int* valid) {
    const sbsv_value* value = sbsv_row_get(row, key);
    if (value == NULL || value->type != SBSV_VALUE_UINT) {
        if (valid != NULL) {
            *valid = 0;
        }
        return 0;
    }
    if (valid != NULL) {
        *valid = 1;
    }
    return value->data.uint_value;
}

long long sbsv_row_get_int(const sbsv_row* row, const char* key, int* valid) {
    const sbsv_value* value;

    value = sbsv_row_get(row, key);
    if (value == NULL || value->type != SBSV_VALUE_INT) {
        if (valid != NULL) {
            *valid = 0;
        }
        return 0;
    }

    if (valid != NULL) {
        *valid = 1;
    }
    return value->data.int_value;
}

const char* sbsv_row_get_big_int(const sbsv_row* row, const char* key) {
    const sbsv_value* value = sbsv_row_get(row, key);
    if (value == NULL ||
        (value->type != SBSV_VALUE_BIG_INT && value->type != SBSV_VALUE_BIG_HEX)) {
        return NULL;
    }
    return value->data.string_value;
}

double sbsv_row_get_float(const sbsv_row* row, const char* key, int* valid) {
    const sbsv_value* value;

    value = sbsv_row_get(row, key);
    if (value == NULL || value->type != SBSV_VALUE_FLOAT) {
        if (valid != NULL) {
            *valid = 0;
        }
        return 0.0;
    }

    if (valid != NULL) {
        *valid = 1;
    }
    return value->data.float_value;
}

int sbsv_row_get_bool(const sbsv_row* row, const char* key, int* valid) {
    const sbsv_value* value;

    value = sbsv_row_get(row, key);
    if (value == NULL || value->type != SBSV_VALUE_BOOL) {
        if (valid != NULL) {
            *valid = 0;
        }
        return 0;
    }

    if (valid != NULL) {
        *valid = 1;
    }
    return value->data.bool_value;
}

const sbsv_value_list* sbsv_row_get_list(const sbsv_row* row, const char* key) {
    const sbsv_value* value = sbsv_row_get(row, key);
    if (value == NULL || value->type != SBSV_VALUE_LIST) {
        return NULL;
    }
    return &value->data.list;
}

void* sbsv_row_get_custom_ptr(const sbsv_row* row, const char* key) {
    const sbsv_value* value = sbsv_row_get(row, key);
    if (value == NULL || value->type != SBSV_VALUE_CUSTOM) {
        return NULL;
    }
    return value->data.custom_ptr;
}
