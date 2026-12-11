#include "diag.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static MbDiagSink *active_sink;

const char *mb_diag_stage_name(MbDiagStage stage) {
    switch (stage) {
    case MB_DIAG_LEX: return "lex";
    case MB_DIAG_MACRO: return "macro";
    case MB_DIAG_PARSE: return "parse";
    case MB_DIAG_RESOLVE: return "resolve";
    case MB_DIAG_EMIT: return "emit";
    case MB_DIAG_CLANG: return "clang";
    }
    return "unknown";
}

bool mb_diag_init(MbDiagSink *sink, size_t cap, bool all_errors,
                  bool suppress_stream) {
    if (sink == NULL) {
        return false;
    }
    memset(sink, 0, sizeof(*sink));
    sink->records = calloc(MB_DIAG_MAX_RECORDS, sizeof(*sink->records));
    if (sink->records == NULL) {
        return false;
    }
    sink->storage_cap = MB_DIAG_MAX_RECORDS;
    sink->cap = cap < 1u ? 1u : cap;
    if (sink->cap > sink->storage_cap) {
        sink->cap = sink->storage_cap;
    }
    sink->all_errors = all_errors;
    sink->suppress_stream = suppress_stream;
    return true;
}

void mb_diag_free(MbDiagSink *sink) {
    if (sink == NULL) {
        return;
    }
    if (active_sink == sink) {
        active_sink = NULL;
    }
    free(sink->records);
    memset(sink, 0, sizeof(*sink));
}

void mb_diag_set_active(MbDiagSink *sink) {
    active_sink = sink;
}

MbDiagSink *mb_diag_active(void) {
    return active_sink;
}

bool mb_diag_is_full(const MbDiagSink *sink) {
    return sink != NULL && sink->count >= sink->cap;
}

bool mb_diag_keep_going(const MbDiagSink *sink) {
    return sink != NULL && sink->all_errors && sink->count < sink->cap;
}

void mb_diag_bump_budget(MbDiagSink *sink, size_t extra) {
    if (sink == NULL) {
        return;
    }
    if (sink->count >= sink->storage_cap ||
        extra >= sink->storage_cap - sink->count) {
        sink->cap = sink->storage_cap;
    } else {
        sink->cap = sink->count + extra;
    }
}

static bool ascii_letter(char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

static bool ascii_digit(char c) {
    return c >= '0' && c <= '9';
}

static bool ascii_word(char c) {
    return ascii_letter(c) || ascii_digit(c) || c == '_';
}

static bool ascii_hex(char c) {
    return ascii_digit(c) || (c >= 'a' && c <= 'f') ||
           (c >= 'A' && c <= 'F');
}

static bool preserve_quote(const char *text, size_t len) {
    static const char *const tokens[] = {
        "fn", "struct", "enum", "impl", "trait", "mod", "use", "const",
        "static", "type", "pub", "mut", "ref", "let", "if", "else",
        "match", "loop", "while", "for", "in", "break", "continue",
        "return", "where", "as", "crate", "extern", "dyn", "Self", "self",
        "super", "unsafe", "async", "await", "move", "true", "false",
        "union", "auto", "box", "raw", "safe", "Self::Assoc", "Option",
        "Result", "Ordering", "bool", "str", ".N"
    };
    size_t i;
    if (len <= 4u) {
        bool punctuation = true;
        for (i = 0u; i < len; ++i) {
            if (ascii_letter(text[i]) || ascii_digit(text[i])) {
                punctuation = false;
                break;
            }
        }
        if (punctuation) {
            return true;
        }
    }
    for (i = 0u; i < sizeof(tokens) / sizeof(tokens[0]); ++i) {
        if (strlen(tokens[i]) == len && memcmp(text, tokens[i], len) == 0) {
            return true;
        }
    }
    return false;
}

/* The write cursor never advances beyond the terminating NUL slot. */
static void append_text(char *out, size_t cap, size_t *used,
                        const char *text, size_t len) {
    size_t room = cap - 1u - *used;
    if (len > room) {
        len = room;
    }
    if (len != 0u) {
        memcpy(out + *used, text, len);
        *used += len;
    }
    out[*used] = '\0';
}

void mb_diag_normalize(const char *raw_msg, char *out_key, size_t out_cap) {
    const char *cursor = raw_msg;
    size_t used = 0u;
    if (out_key == NULL || out_cap == 0u) {
        return;
    }
    out_key[0] = '\0';
    if (cursor == NULL) {
        return;
    }
    while (*cursor != '\0' && used < out_cap - 1u) {
        if (*cursor == '\'' &&
            (cursor == raw_msg || !ascii_letter(cursor[-1]))) {
            const char *end = strchr(cursor + 1, '\'');
            if (end != NULL) {
                size_t len = (size_t)(end - cursor - 1);
                if (preserve_quote(cursor + 1, len)) {
                    append_text(out_key, out_cap, &used, cursor, len + 2u);
                } else {
                    append_text(out_key, out_cap, &used, "'<ident>'", 9u);
                }
                cursor = end + 1;
                continue;
            }
        }
        if (ascii_digit(*cursor) &&
            (cursor == raw_msg || !ascii_word(cursor[-1]))) {
            const char *end = cursor;
            if (cursor[0] == '0' && (cursor[1] == 'x' || cursor[1] == 'X') &&
                ascii_hex(cursor[2])) {
                end = cursor + 2;
                while (ascii_hex(*end)) {
                    ++end;
                }
            } else {
                while (ascii_digit(*end)) {
                    ++end;
                }
            }
            if (!ascii_word(*end)) {
                append_text(out_key, out_cap, &used, "<num>", 5u);
                cursor = end;
                continue;
            }
        }
        append_text(out_key, out_cap, &used, cursor, 1u);
        ++cursor;
    }
}

static void copy_text(char *out, size_t cap, const char *text) {
    size_t used = 0u;
    append_text(out, cap, &used, text, strlen(text));
}

bool mb_diag_record(MbDiagSink *sink, MbDiagStage stage, const char *file,
                    uint32_t line, uint32_t col, const char *raw_msg) {
    size_t i;
    MbDiagRecord *record;
    const unsigned char *byte;
    uint64_t h = UINT64_C(14695981039346656037);
    if (sink == NULL || sink->records == NULL) {
        return false;
    }
    if (file == NULL) {
        file = "";
    }
    if (raw_msg == NULL) {
        raw_msg = "";
    }
    for (byte = (const unsigned char *)file; *byte != 0u; ++byte) {
        h = (h ^ *byte) * UINT64_C(1099511628211);
    }
    h *= UINT64_C(1099511628211); /* The NUL separator. */
    for (byte = (const unsigned char *)raw_msg; *byte != 0u; ++byte) {
        h = (h ^ *byte) * UINT64_C(1099511628211);
    }
    for (i = 0u; i < sink->count; ++i) {
        record = &sink->records[i];
        if (record->stage == stage && record->line == line &&
            record->col == col && record->identity_hash == h &&
            strncmp(record->file, file, sizeof(record->file) - 1u) == 0 &&
            strncmp(record->raw_msg, raw_msg, sizeof(record->raw_msg) - 1u) == 0) {
            return false;
        }
    }
    if (sink->total_seen < SIZE_MAX) {
        ++sink->total_seen;
    }
    if (mb_diag_is_full(sink) || sink->count >= sink->storage_cap) {
        return false;
    }
    record = &sink->records[sink->count];
    record->stage = stage;
    copy_text(record->file, sizeof(record->file), file);
    record->line = line;
    record->col = col;
    record->identity_hash = h;
    copy_text(record->raw_msg, sizeof(record->raw_msg), raw_msg);
    mb_diag_normalize(raw_msg, record->normalized_key,
                      sizeof(record->normalized_key));
    ++sink->count;
    return true;
}

typedef struct MbDiagGroup {
    const MbDiagRecord *example;
    size_t count;
} MbDiagGroup;

static int compare_groups(const void *left, const void *right) {
    const MbDiagGroup *a = left;
    const MbDiagGroup *b = right;
    if (a->count != b->count) {
        return a->count > b->count ? -1 : 1;
    }
    if (a->example->stage != b->example->stage) {
        return a->example->stage < b->example->stage ? -1 : 1;
    }
    return strcmp(a->example->normalized_key, b->example->normalized_key);
}

void mb_diag_print_grouped(const MbDiagSink *sink, FILE *out) {
    MbDiagGroup groups[MB_DIAG_MAX_RECORDS];
    size_t group_count = 0u;
    size_t i;
    if (sink == NULL || out == NULL) {
        return;
    }
    for (i = 0u; i < sink->count; ++i) {
        const MbDiagRecord *record = &sink->records[i];
        size_t j;
        for (j = 0u; j < group_count; ++j) {
            if (groups[j].example->stage == record->stage &&
                strcmp(groups[j].example->normalized_key,
                       record->normalized_key) == 0) {
                break;
            }
        }
        if (j == group_count) {
            groups[j].example = record;
            groups[j].count = 0u;
            ++group_count;
        }
        ++groups[j].count;
    }
    qsort(groups, group_count, sizeof(groups[0]), compare_groups);
    (void)fputs("COUNT | STAGE | NORMALIZED ERROR PATTERN | EXAMPLE (file:line)\n", out);
    for (i = 0u; i < group_count; ++i) {
        const MbDiagRecord *record = groups[i].example;
        (void)fprintf(out, "%zu | %s | %s | %s:%" PRIu32 ": %s\n",
                      groups[i].count, mb_diag_stage_name(record->stage),
                      record->normalized_key, record->file, record->line,
                      record->raw_msg);
    }
    (void)fprintf(out, "Summary: %zu errors in %zu groups; %zu unique errors seen; "
                  "%zu not stored\n", sink->count, group_count, sink->total_seen,
                  sink->total_seen >= sink->count ?
                  sink->total_seen - sink->count : 0u);
}

/* Preserve valid UTF-8; escape individual invalid bytes, including cut tails. */
static size_t utf8_width(const unsigned char *text, size_t remaining) {
    size_t width;
    size_t i;
    unsigned char first = text[0];
    if (first >= 0xc2u && first <= 0xdfu) {
        width = 2u;
    } else if (first >= 0xe0u && first <= 0xefu) {
        width = 3u;
    } else if (first >= 0xf0u && first <= 0xf4u) {
        width = 4u;
    } else {
        return 0u;
    }
    if (remaining < width) {
        return 0u;
    }
    for (i = 1u; i < width; ++i) {
        if (text[i] < 0x80u || text[i] > 0xbfu) {
            return 0u;
        }
    }
    if ((first == 0xe0u && text[1] < 0xa0u) ||
        (first == 0xedu && text[1] >= 0xa0u) ||
        (first == 0xf0u && text[1] < 0x90u) ||
        (first == 0xf4u && text[1] >= 0x90u)) {
        return 0u;
    }
    return width;
}

static void print_json_string(FILE *out, const char *text) {
    size_t i = 0u;
    size_t len = text != NULL ? strlen(text) : 0u;
    (void)fputc('"', out);
    while (i < len) {
        unsigned char c = (unsigned char)text[i];
        switch (c) {
        case '"': (void)fputs("\\\"", out); break;
        case '\\': (void)fputs("\\\\", out); break;
        case '\b': (void)fputs("\\b", out); break;
        case '\f': (void)fputs("\\f", out); break;
        case '\n': (void)fputs("\\n", out); break;
        case '\r': (void)fputs("\\r", out); break;
        case '\t': (void)fputs("\\t", out); break;
        default:
            if (c < 0x20u) {
                (void)fprintf(out, "\\u%04x", (unsigned int)c);
            } else if (c >= 0x80u) {
                size_t width = utf8_width((const unsigned char *)text + i, len - i);
                if (width != 0u) {
                    (void)fwrite(text + i, 1u, width, out);
                    i += width;
                    continue;
                }
                (void)fprintf(out, "\\u%04x", (unsigned int)c);
            } else {
                (void)fputc((int)c, out);
            }
            break;
        }
        ++i;
    }
    (void)fputc('"', out);
}

void mb_diag_print_jsonl(const MbDiagSink *sink, const char *crate_name, FILE *out) {
    size_t i;
    if (sink == NULL || out == NULL) {
        return;
    }
    for (i = 0u; i < sink->count; ++i) {
        const MbDiagRecord *record = &sink->records[i];
        (void)fputs("{\"crate\":", out);
        print_json_string(out, crate_name);
        (void)fputs(",\"stage\":", out);
        print_json_string(out, mb_diag_stage_name(record->stage));
        (void)fputs(",\"file\":", out);
        print_json_string(out, record->file);
        (void)fprintf(out, ",\"line\":%" PRIu32 ",\"col\":%" PRIu32 ",\"msg\":",
                      record->line, record->col);
        print_json_string(out, record->raw_msg);
        (void)fputs(",\"key\":", out);
        print_json_string(out, record->normalized_key);
        (void)fputs("}\n", out);
    }
}
