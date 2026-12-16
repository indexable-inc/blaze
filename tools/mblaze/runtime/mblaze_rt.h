#ifndef MBLAZE_RT_H
#define MBLAZE_RT_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mblaze_core.h"
#include "mblaze_simd.h"

/* Empty extracts have no backing allocation. All nonempty results must
 * fit a pointer difference before computing their byte size. */
static inline void *mb_c99_alloc_array(size_t count, size_t stride,
                                       const char *file, uint32_t line) {
    void *storage;
    if (count == 0u) { return NULL; }
    if (stride == 0u || count > (size_t)PTRDIFF_MAX / stride) {
        mb_panic_cstr("allocation size overflow", file, line);
    }
    storage = malloc(count * stride);
    if (storage == NULL) { mb_panic_cstr("allocation failed", file, line); }
    return storage;
}

/* Generated global Vec<T> uses realloc storage, including push and extend.
 * Publish neither field until growth succeeds. */
static inline bool mb_c99_vec_reserve(void **storage, size_t *cap, size_t len,
                                      size_t additional, size_t stride, bool exact) {
    size_t limit;
    size_t needed;
    void *grown;
    if (stride == 0u || len > *cap) { return false; }
    limit = (size_t)PTRDIFF_MAX / stride;
    if (additional <= *cap - len) { return true; }
    if (len > limit || additional > limit - len) { return false; }
    needed = len + additional;
    if (!exact && *cap <= limit / 2u && needed < *cap * 2u) {
        needed = *cap * 2u;
    }
    grown = realloc(*storage, needed * stride);
    if (grown == NULL) { return false; }
    *storage = grown;
    *cap = needed;
    return true;
}

/* -------------------------------------------------------------------------
 * Runtime trap helpers (bounds, overflow, division by zero, unreachable)
 * ------------------------------------------------------------------------- */

static inline void mb_trap_msg(const char *kind, const char *file, uint32_t line) {
    (void)fprintf(stderr, "mblaze runtime trap (%s) at %s:%lu\n",
                  kind, file, (unsigned long)line);
    abort();
}

static inline void mb_bounds_fail(size_t idx, size_t len, const char *file, uint32_t line) {
    (void)fprintf(stderr,
                  "mblaze runtime trap (index out of bounds: index %llu >= len %llu) at %s:%lu\n",
                  (unsigned long long)idx,
                  (unsigned long long)len,
                  file,
                  (unsigned long)line);
    abort();
}

static inline size_t mb_bounds_check(size_t idx, size_t len, const char *file, uint32_t line) {
    if (idx >= len) {
        mb_bounds_fail(idx, len, file, line);
    }
    return idx;
}

static inline void mb_overflow_fail(const char *file, uint32_t line) {
    mb_trap_msg("integer overflow", file, line);
}

static inline void mb_divzero_fail(const char *file, uint32_t line) {
    mb_trap_msg("division by zero", file, line);
}

static inline void mb_unreachable(const char *file, uint32_t line) {
    mb_trap_msg("unreachable", file, line);
}

/* -------------------------------------------------------------------------
 * Slice types for primitive elements and strings
 * ------------------------------------------------------------------------- */

typedef struct MbStrSlice {
    const char *ptr;
    size_t len;
} MbStrSlice;

static inline MbString MbString__new(void) {
    MbString result = {NULL, 0u, 0u};
    return result;
}

static inline MbString MbString__from_str(MbStrSlice src) {
    MbString result = MbString__new();
    MbString__append(&result, src.ptr, src.len);
    return result;
}

static inline MbString mb_fmt_location(MbLocation loc) {
    char tail[32];
    int n = snprintf(tail, sizeof(tail), ":%u:%u", (unsigned)loc.line, (unsigned)loc.column);
    if (n < 0 || (size_t)n >= sizeof(tail)) { mblaze_panic("formatting Location failed"); }
    MbString out = MbString__from_str((MbStrSlice){loc.file, loc.file_len});
    MbString__append(&out, tail, (size_t)n);
    return out;
}

static inline MbString mb_fmt_utf8_error(MbUtf8Error err) {
    char buf[112];
    int n = err.error_len == 0u
        ? snprintf(buf, sizeof(buf), "Utf8Error { valid_up_to: %zu, error_len: None }", err.valid_up_to)
        : snprintf(buf, sizeof(buf), "Utf8Error { valid_up_to: %zu, error_len: Some(%zu) }", err.valid_up_to, err.error_len);
    if (n < 0 || (size_t)n >= sizeof(buf)) { mblaze_panic("formatting Utf8Error failed"); }
    return MbString__from_str((MbStrSlice){buf, (size_t)n});
}

/* Width is measured in Unicode scalars, not bytes. The argument owns its
 * buffer until the last borrowed piece has been written. */
static inline void mb_fmt_pad(MbString *text, size_t width, bool left, bool zero) {
    size_t chars = 0u;
    for (size_t i = 0u; i < text->len && chars < width; ++i) {
        if (!mb_utf8_is_cont((uint8_t)text->ptr[i])) { ++chars; }
    }
    if (chars >= width) { return; }
    size_t padding = width - chars;
    if (padding > SIZE_MAX - text->len) { mblaze_panic("format width overflow"); }
    size_t len = text->len + padding;
    if (len > text->cap) {
        char *bytes = (char *)realloc(text->ptr, len);
        if (bytes == NULL) { mblaze_panic("format padding allocation failed"); }
        text->ptr = bytes;
        text->cap = len;
    }
    size_t offset = left ? text->len : 0u;
    if (zero) { offset = text->len != 0u && text->ptr[0] == '-' ? 1u : 0u; }
    if (zero && text->len >= 2u && text->ptr[0] == '0' && text->ptr[1] == 'x') { offset = 2u; }
    memmove(text->ptr + offset + padding, text->ptr + offset, text->len - offset);
    memset(text->ptr + offset, zero ? '0' : ' ', padding);
    text->len = len;
}

static inline void mb_fmt_hex_prefix(MbString *text) {
    MbString__append(text, "0x", 2u);
    memmove(text->ptr + 2u, text->ptr, text->len - 2u);
    memcpy(text->ptr, "0x", 2u);
}

static inline MbString mb_fmt_precision(double value, unsigned precision) {
    int n = snprintf(NULL, 0u, "%.*f", (int)precision, value);
    if (n < 0) { mblaze_panic("formatting float failed"); }
    char *buf = (char *)malloc((size_t)n + 1u);
    if (buf == NULL || snprintf(buf, (size_t)n + 1u, "%.*f", (int)precision, value) != n) {
        mblaze_panic("formatting float failed");
    }
    return (MbString){buf, (size_t)n, (size_t)n + 1u};
}

static inline bool mb_fmt_args_is_literal(MbFmtArguments args) {
    return args.piece_count == 0u;
}

static inline size_t mb_fmt_args_estimated_capacity(MbFmtArguments args) {
    return args.estimated_capacity;
}

typedef bool (*MbFmtSink)(void *ctx, const char *ptr, size_t len);

static inline bool mb_fmt_write_args(MbFmtSink write, void *ctx, MbFmtArguments args) {
    size_t i;
    if (args.piece_count == 0u) {
        return args.literal.len == 0u || write(ctx, args.literal.ptr, args.literal.len);
    }
    for (i = 0u; i < args.piece_count; ++i) {
        if (args.pieces[i].len != 0u && !write(ctx, args.pieces[i].ptr, args.pieces[i].len)) {
            return false;
        }
    }
    return true;
}

static inline bool mb_fmt_formatter_sink(void *ctx, const char *ptr, size_t len) {
    return mb_fmt_write_cstr((MbFmtFormatter *)ctx, ptr, len);
}

static inline bool mb_fmt_string_sink(void *ctx, const char *ptr, size_t len) {
    MbString__append((MbString *)ctx, ptr, len);
    return true;
}

static inline void MbString__push_str(MbString *self, MbStrSlice src) {
    MbString__append(self, src.ptr, src.len);
}

static inline void MbString__push_char(MbString *self, uint32_t ch) {

    uint8_t bytes[4];
    size_t len = mb_char_encode_utf8(ch, bytes);
    if (len == 0u) { mblaze_panic("String::push: invalid char"); }
    MbString__append(self, (const char *)bytes, len);
}

static inline void MbString__extend_escape(MbString *self, MbEscapeDebug escape) {
    uint32_t ch;
    while (mb_escape_debug_next(&escape, &ch)) { MbString__push_char(self, ch); }
}

static inline MbString mb_fmt_debug_quoted(MbStrSlice src, uint32_t quote) {
    MbString out = MbString__new();
    char delimiter = (char)quote;
    size_t i = 0u;
    MbString__append(&out, &delimiter, 1u);
    while (i < src.len) {
        uint32_t cp;
        size_t n;
        size_t k;
        MbEscapeDebug escaped;
        if (!mb_utf8_decode_next((const uint8_t *)src.ptr + i, src.len - i, &cp, &n)) {
            mblaze_panic("invalid UTF-8 in Debug");
        }
        i += n;
        if ((cp == (uint32_t)'"' || cp == (uint32_t)'\'') && cp != quote) {
            char byte = (char)cp;
            MbString__append(&out, &byte, 1u);
            continue;
        }
        escaped = mb_char_escape_debug(cp);
        for (k = 0u; k < escaped.len; k += 1u) {
            uint8_t bytes[4];
            size_t len = mb_char_encode_utf8(escaped.buf[k], bytes);
            MbString__append(&out, (const char *)bytes, len);
        }
    }
    MbString__append(&out, &delimiter, 1u);
    return out;
}

static inline MbString mb_fmt_debug_char(uint32_t cp) {
    uint8_t bytes[4];
    size_t len = mb_char_encode_utf8(cp, bytes);
    return mb_fmt_debug_quoted((MbStrSlice){ (const char *)bytes, len }, (uint32_t)'\'');
}

typedef struct MbStrPatternIter {
    MbStrSlice text;
    MbStrSlice pattern;
    uint8_t char_bytes[4];
    size_t cursor;
    size_t segment;
    size_t remaining;
    bool char_pattern;
    bool finished;
} MbStrPatternIter;

typedef MbStrPatternIter MbSplitN;
typedef MbStrPatternIter MbMatches;
typedef MbStrPatternIter MbMatchIndices;
typedef MbStrPatternIter MbSplitWhitespace;

static inline MbStrPatternIter mb_str_pattern_iter(MbStrSlice text, size_t limit, MbStrSlice pattern) {
    MbStrPatternIter iter = {0};
    iter.text = text;
    iter.pattern = pattern;
    iter.remaining = limit;
    return iter;
}

static inline MbStrPatternIter mb_str_char_pattern_iter(MbStrSlice text, size_t limit, uint32_t ch) {
    MbStrPatternIter iter = mb_str_pattern_iter(text, limit, (MbStrSlice){NULL, 0u});
    iter.char_pattern = true;
    iter.pattern.len = mb_char_encode_utf8(ch, iter.char_bytes);
    if (iter.pattern.len == 0u) { mblaze_panic("invalid char pattern"); }
    return iter;
}

static inline MbStrSlice mb_str_slice_substr(MbStrSlice str, size_t lo, size_t hi) {
    return (MbStrSlice){lo != 0u ? str.ptr + lo : str.ptr, hi - lo};
}

static inline bool mb_str_slice_get(MbStrSlice str, size_t lo, size_t hi, bool inclusive, MbStrSlice *out) {
    MbStr value = mb_str_from_raw((const uint8_t *)str.ptr, str.len);
    if (inclusive) {
        if (hi >= str.len) { return false; }
        hi += 1u;
    }
    if (lo > hi || !mb_str_is_char_boundary(value, lo) || !mb_str_is_char_boundary(value, hi)) {
        return false;
    }
    *out = mb_str_slice_substr(str, lo, hi);
    return true;
}

static inline size_t mb_str_advance_char(MbStrSlice text, size_t start, uint32_t *ch) {
    size_t advance;
    if (!mb_utf8_decode_next((const uint8_t *)text.ptr + start, text.len - start, ch, &advance)) {
        mblaze_panic("invalid UTF-8 in str");
    }
    return start + advance;
}

static inline bool mb_str_pattern_next(MbStrPatternIter *it, size_t *at, MbStrSlice *out) {
    const uint8_t *pattern = it->char_pattern ? it->char_bytes : (const uint8_t *)it->pattern.ptr;
    if (it->finished) { return false; }
    if (it->pattern.len == 0u) {
        uint32_t ch;
        *at = it->cursor;
        it->finished = it->cursor == it->text.len;
        if (!it->finished) { it->cursor = mb_str_advance_char(it->text, it->cursor, &ch); }
    } else {
        MbStrSlice suffix = mb_str_slice_substr(it->text, it->cursor, it->text.len);
        size_t offset;
        if (!mb_str_find_substr(mb_str_from_raw((const uint8_t *)suffix.ptr, suffix.len),
                                mb_str_from_raw(pattern, it->pattern.len), &offset)) {
            it->finished = true;
            return false;
        }
        *at = it->cursor + offset;
        it->cursor = *at + it->pattern.len;
    }
    *out = mb_str_slice_substr(it->text, *at, *at + it->pattern.len);
    return true;
}

static inline bool mb_str_splitn_next(MbSplitN *it, MbStrSlice *out) {
    size_t at;
    MbStrSlice match;
    if (it->remaining == 0u) { return false; }
    it->remaining -= 1u;
    if (it->remaining != 0u && mb_str_pattern_next(it, &at, &match)) {
        *out = mb_str_slice_substr(it->text, it->segment, at);
        it->segment = at + match.len;
    } else {
        *out = mb_str_slice_substr(it->text, it->segment, it->text.len);
        it->remaining = 0u;
    }
    return true;
}

static inline bool mb_str_matches_next(MbMatches *it, MbStrSlice *out) {
    size_t at;
    return mb_str_pattern_next(it, &at, out);
}

static inline bool mb_str_whitespace_next(MbSplitWhitespace *it, MbStrSlice *out) {
    size_t start = it->cursor;
    size_t end;
    uint32_t ch;
    while (start < it->text.len) {
        end = mb_str_advance_char(it->text, start, &ch);
        if (!mb_char_is_whitespace(ch)) { break; }
        start = end;
    }
    if (start == it->text.len) { return false; }
    end = start;
    while (end < it->text.len) {
        size_t next = mb_str_advance_char(it->text, end, &ch);
        if (mb_char_is_whitespace(ch)) { break; }
        end = next;
    }
    it->cursor = end;
    *out = mb_str_slice_substr(it->text, start, end);
    return true;
}

static inline MbStrSlice MbLocation__file_slice(const MbLocation *self) {
    MbStr str = MbLocation__file(self);
    MbStrSlice file = {(const char *)str.ptr, str.len};
    return file;
}

static inline MbOrdering mb_str_slice_cmp(MbStrSlice a, MbStrSlice b) {
    size_t min_len = (a.len < b.len) ? a.len : b.len;
    if (min_len > 0u) {
        int c = memcmp(a.ptr, b.ptr, min_len);
        if (c < 0) { return MB_ORD_LESS; }
        if (c > 0) { return MB_ORD_GREATER; }
    }
    if (a.len < b.len) { return MB_ORD_LESS; }
    if (a.len > b.len) { return MB_ORD_GREATER; }
    return MB_ORD_EQUAL;
}

static inline MbOrdering mb_bytes_cmp(const uint8_t *ap, size_t al, const uint8_t *bp, size_t bl) {
    size_t min_len = (al < bl) ? al : bl;
    if (min_len > 0u) {
        int c = memcmp(ap, bp, min_len);
        if (c < 0) { return MB_ORD_LESS; }
        if (c > 0) { return MB_ORD_GREATER; }
    }
    if (al < bl) { return MB_ORD_LESS; }
    if (al > bl) { return MB_ORD_GREATER; }
    return MB_ORD_EQUAL;
}

static inline MbStrSlice mb_char_encode_utf8_str(uint32_t ch, uint8_t *dst, size_t cap) {
    size_t len = 0u;
    if (ch <= 0x7Fu) {
        if (cap < 1u) { mb_bounds_fail(1u, cap, "char::encode_utf8", 0u); }
        dst[0] = (uint8_t)ch;
        len = 1u;
    } else if (ch <= 0x7FFu) {
        if (cap < 2u) { mb_bounds_fail(2u, cap, "char::encode_utf8", 0u); }
        dst[0] = (uint8_t)(0xC0u | (ch >> 6u));
        dst[1] = (uint8_t)(0x80u | (ch & 0x3Fu));
        len = 2u;
    } else if (ch <= 0xFFFFu) {
        if (cap < 3u) { mb_bounds_fail(3u, cap, "char::encode_utf8", 0u); }
        dst[0] = (uint8_t)(0xE0u | (ch >> 12u));
        dst[1] = (uint8_t)(0x80u | ((ch >> 6u) & 0x3Fu));
        dst[2] = (uint8_t)(0x80u | (ch & 0x3Fu));
        len = 3u;
    } else {
        if (cap < 4u) { mb_bounds_fail(4u, cap, "char::encode_utf8", 0u); }
        dst[0] = (uint8_t)(0xF0u | (ch >> 18u));
        dst[1] = (uint8_t)(0x80u | ((ch >> 12u) & 0x3Fu));
        dst[2] = (uint8_t)(0x80u | ((ch >> 6u) & 0x3Fu));
        dst[3] = (uint8_t)(0x80u | (ch & 0x3Fu));
        len = 4u;
    }
    {
        MbStrSlice s;
        s.ptr = (const char *)dst;
        s.len = len;
        return s;
    }
}

typedef struct MbSlice_bool { bool *ptr; size_t len; } MbSlice_bool;
typedef struct MbSliceConst_bool { const bool *ptr; size_t len; } MbSliceConst_bool;

typedef struct MbSlice_u8 { uint8_t *ptr; size_t len; } MbSlice_u8;
typedef struct MbSliceConst_u8 { const uint8_t *ptr; size_t len; } MbSliceConst_u8;

typedef struct MbSlice_u16 { uint16_t *ptr; size_t len; } MbSlice_u16;
typedef struct MbSliceConst_u16 { const uint16_t *ptr; size_t len; } MbSliceConst_u16;

typedef struct MbSlice_u32 { uint32_t *ptr; size_t len; } MbSlice_u32;
typedef struct MbSliceConst_u32 { const uint32_t *ptr; size_t len; } MbSliceConst_u32;

typedef struct MbStrSplitChars {
    MbChars text;
    const uint32_t *set;
    size_t count;
    bool reverse;
    bool inclusive;
    bool finished;
    bool (*predicate)(uint32_t);
} MbStrSplitChars;

static inline bool mb_str_split_chars_next(MbStrSplitChars *iter, MbStrSlice *out) {
    MbChars remaining = iter->text;
    uint32_t ch;
    if (iter->finished || (iter->inclusive && remaining.len == 0u)) { return false; }
    for (;;) {
        MbChars before = remaining;
        bool more = iter->reverse ? mb_chars_next_back(&remaining, &ch) : mb_chars_next(&remaining, &ch);
        if (!more) {
            *out = (MbStrSlice){ iter->text.ptr, iter->text.len };
            iter->finished = true;
            return true;
        }
        if (!mb_char_matches(ch, iter->predicate, iter->set, iter->count)) { continue; }
        if (iter->reverse) {
            *out = (MbStrSlice){ iter->text.ptr + before.len, iter->text.len - before.len };
        } else {
            size_t rest = iter->inclusive ? remaining.len : before.len;
            *out = (MbStrSlice){ iter->text.ptr, iter->text.len - rest };
        }
        iter->text = remaining;
        return true;
    }
}

typedef struct MbSlice_u64 { uint64_t *ptr; size_t len; } MbSlice_u64;
typedef struct MbSliceConst_u64 { const uint64_t *ptr; size_t len; } MbSliceConst_u64;
typedef struct MbSlice_u128 { MbU128 *ptr; size_t len; } MbSlice_u128;
typedef struct MbSliceConst_u128 { const MbU128 *ptr; size_t len; } MbSliceConst_u128;

typedef struct MbSlice_usize { size_t *ptr; size_t len; } MbSlice_usize;
typedef struct MbSliceConst_usize { const size_t *ptr; size_t len; } MbSliceConst_usize;

typedef struct MbSlice_i8 { int8_t *ptr; size_t len; } MbSlice_i8;
typedef struct MbSliceConst_i8 { const int8_t *ptr; size_t len; } MbSliceConst_i8;

typedef struct MbSlice_i16 { int16_t *ptr; size_t len; } MbSlice_i16;
typedef struct MbSliceConst_i16 { const int16_t *ptr; size_t len; } MbSliceConst_i16;

typedef struct MbSlice_i32 { int32_t *ptr; size_t len; } MbSlice_i32;
typedef struct MbSliceConst_i32 { const int32_t *ptr; size_t len; } MbSliceConst_i32;

typedef struct MbSlice_i64 { int64_t *ptr; size_t len; } MbSlice_i64;
typedef struct MbSliceConst_i64 { const int64_t *ptr; size_t len; } MbSliceConst_i64;
typedef struct MbSlice_i128 { MbI128 *ptr; size_t len; } MbSlice_i128;
typedef struct MbSliceConst_i128 { const MbI128 *ptr; size_t len; } MbSliceConst_i128;

typedef struct MbSlice_isize { ptrdiff_t *ptr; size_t len; } MbSlice_isize;
typedef struct MbSliceConst_isize { const ptrdiff_t *ptr; size_t len; } MbSliceConst_isize;

typedef struct MbSlice_f32 { float *ptr; size_t len; } MbSlice_f32;
typedef struct MbSliceConst_f32 { const float *ptr; size_t len; } MbSliceConst_f32;

typedef struct MbSlice_f64 { double *ptr; size_t len; } MbSlice_f64;
typedef struct MbSliceConst_f64 { const double *ptr; size_t len; } MbSliceConst_f64;

typedef struct MbSlice_str { MbStrSlice *ptr; size_t len; } MbSlice_str;
typedef struct MbSliceConst_str { const MbStrSlice *ptr; size_t len; } MbSliceConst_str;

typedef struct MbUtf8Chunk {
    MbStrSlice valid;
    MbSliceConst_u8 invalid;
} MbUtf8Chunk;

static inline bool mb_utf8_chunks_next(MbUtf8Chunks *it, MbUtf8Chunk *out) {
    size_t i = 0u;
    if (it == NULL || out == NULL || it->len == 0u) {
        return false;
    }
    while (i < it->len) {
        uint8_t b0 = it->ptr[i];
        if (b0 < 0x80u) {
            i += 1u;
        } else if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1u < it->len && (it->ptr[i + 1u] & 0xC0u) == 0x80u) { i += 2u; }
            else { break; }
        } else if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2u < it->len &&
                (it->ptr[i + 1u] & 0xC0u) == 0x80u && (it->ptr[i + 2u] & 0xC0u) == 0x80u &&
                !(b0 == 0xE0u && it->ptr[i + 1u] < 0xA0u) &&
                !(b0 == 0xEDu && it->ptr[i + 1u] >= 0xA0u)) {
                i += 3u;
            } else { break; }
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3u < it->len &&
                (it->ptr[i + 1u] & 0xC0u) == 0x80u && (it->ptr[i + 2u] & 0xC0u) == 0x80u &&
                (it->ptr[i + 3u] & 0xC0u) == 0x80u &&
                !(b0 == 0xF0u && it->ptr[i + 1u] < 0x90u) &&
                !(b0 == 0xF4u && it->ptr[i + 1u] >= 0x90u)) {
                i += 4u;
            } else { break; }
        } else {
            break;
        }
    }
    out->valid.ptr = (const char *)it->ptr;
    out->valid.len = i;
    if (i < it->len) {
        size_t inv = 1u;
        uint8_t b0 = it->ptr[i];
        if (b0 >= 0xE0u && b0 <= 0xEFu && i + 1u < it->len &&
            (it->ptr[i + 1u] & 0xC0u) == 0x80u &&
            !(b0 == 0xE0u && it->ptr[i + 1u] < 0xA0u) &&
            !(b0 == 0xEDu && it->ptr[i + 1u] >= 0xA0u)) {
            inv = 2u;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 1u < it->len && (it->ptr[i + 1u] & 0xC0u) == 0x80u &&
                !(b0 == 0xF0u && it->ptr[i + 1u] < 0x90u) &&
                !(b0 == 0xF4u && it->ptr[i + 1u] >= 0x90u)) {
                inv = 2u;
                if (i + 2u < it->len && (it->ptr[i + 2u] & 0xC0u) == 0x80u) {
                    inv = 3u;
                }
            }
        }
        out->invalid.ptr = it->ptr + i;
        out->invalid.len = inv;
        it->ptr += i + inv;
        it->len -= i + inv;
    } else {
        out->invalid.ptr = it->ptr + i;
        out->invalid.len = 0u;
        it->ptr += i;
        it->len = 0u;
    }
    return true;
}

/* -------------------------------------------------------------------------
 * Checked signed and unsigned arithmetic (zero UB in ISO C99)
 * ------------------------------------------------------------------------- */

static inline int64_t mb_add_i64(int64_t a, int64_t b, const char *file, uint32_t line) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        mb_overflow_fail(file, line);
    }
    return a + b;
}

static inline int64_t mb_sub_i64(int64_t a, int64_t b, const char *file, uint32_t line) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        mb_overflow_fail(file, line);
    }
    return a - b;
}

static inline int64_t mb_mul_i64(int64_t a, int64_t b, const char *file, uint32_t line) {
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) { mb_overflow_fail(file, line); }
        } else if (b < 0) {
            if (b < INT64_MIN / a) { mb_overflow_fail(file, line); }
        }
    } else if (a < 0) {
        if (b > 0) {
            if (a < INT64_MIN / b) { mb_overflow_fail(file, line); }
        } else if (b < 0) {
            if (b < INT64_MAX / a) { mb_overflow_fail(file, line); }
        }
    }
    return a * b;
}

static inline int64_t mb_div_i64(int64_t a, int64_t b, const char *file, uint32_t line) {
    if (b == 0) { mb_divzero_fail(file, line); }
    if (a == INT64_MIN && b == -1) { mb_overflow_fail(file, line); }
    return a / b;
}

static inline int64_t mb_rem_signed(int64_t a, int64_t b, int64_t min_value,
                                    const char *file, uint32_t line) {
    if (b == 0) { mb_divzero_fail(file, line); }
    if (a == min_value && b == -1) { mb_overflow_fail(file, line); }
    return a % b;
}

static inline int64_t mb_rem_i64(int64_t a, int64_t b, const char *file, uint32_t line) {
    return mb_rem_signed(a, b, INT64_MIN, file, line);
}

static inline int64_t mb_neg_i64(int64_t a, const char *file, uint32_t line) {
    if (a == INT64_MIN) { mb_overflow_fail(file, line); }
    return -a;
}

/* Any nonzero high half exceeds every supported shift width, including
 * negative signed counts converted to their unsigned bit representation. */
static inline uint64_t mb_shift_operand_u128(MbU128 count) {
    return count.hi == 0u ? count.lo : UINT64_MAX;
}

static inline uint32_t mb_shift_count(uint64_t count, size_t width, const char *file, uint32_t line) {
    if (count >= width) { mb_overflow_fail(file, line); }
    return (uint32_t)count;
}

static inline int64_t mb_shl_i64(int64_t a, uint64_t sh, const char *file, uint32_t line) {
    uint64_t ua = (uint64_t)a;
    if (sh >= 64u) { mb_overflow_fail(file, line); }
    return (int64_t)(ua << (unsigned int)sh);
}

/* Count already checked or masked. Complement around an unsigned shift
 * for sign fill, keeping the conversion back to int64_t in range. */
static inline int64_t mb_asr_i64(int64_t a, uint32_t sh) {
    if (a < 0) { return -1 - (int64_t)((~(uint64_t)a) >> sh); }
    return (int64_t)((uint64_t)a >> sh);
}

static inline int64_t mb_shr_i64(int64_t a, uint64_t sh, const char *file, uint32_t line) {
    return mb_asr_i64(a, mb_shift_count(sh, 64u, file, line));
}

static inline uint64_t mb_add_u64(uint64_t a, uint64_t b, const char *file, uint32_t line) {
    if (a > UINT64_MAX - b) { mb_overflow_fail(file, line); }
    return a + b;
}

static inline uint64_t mb_sub_u64(uint64_t a, uint64_t b, const char *file, uint32_t line) {
    if (a < b) { mb_overflow_fail(file, line); }
    return a - b;
}

static inline uint64_t mb_mul_u64(uint64_t a, uint64_t b, const char *file, uint32_t line) {
    if (b != 0u && a > UINT64_MAX / b) { mb_overflow_fail(file, line); }
    return a * b;
}

static inline uint64_t mb_div_u64(uint64_t a, uint64_t b, const char *file, uint32_t line) {
    if (b == 0u) { mb_divzero_fail(file, line); }
    return a / b;
}

static inline uint64_t mb_rem_u64(uint64_t a, uint64_t b, const char *file, uint32_t line) {
    if (b == 0u) { mb_divzero_fail(file, line); }
    return a % b;
}

static inline uint64_t mb_shl_u64(uint64_t a, uint64_t sh, const char *file, uint32_t line) {
    if (sh >= 64u) { mb_overflow_fail(file, line); }
    return a << (unsigned int)sh;
}

static inline uint64_t mb_shr_u64(uint64_t a, uint64_t sh, const char *file, uint32_t line) {
    if (sh >= 64u) { mb_overflow_fail(file, line); }
    return a >> (unsigned int)sh;
}

static inline size_t mb_add_usize(size_t a, size_t b, const char *file, uint32_t line) {
    if (a > SIZE_MAX - b) { mb_overflow_fail(file, line); }
    return a + b;
}

static inline size_t mb_sub_usize(size_t a, size_t b, const char *file, uint32_t line) {
    if (a < b) { mb_overflow_fail(file, line); }
    return a - b;
}

static inline size_t mb_mul_usize(size_t a, size_t b, const char *file, uint32_t line) {
    if (b != 0u && a > SIZE_MAX / b) { mb_overflow_fail(file, line); }
    return a * b;
}

static inline size_t mb_div_usize(size_t a, size_t b, const char *file, uint32_t line) {
    if (b == 0u) { mb_divzero_fail(file, line); }
    return a / b;
}

static inline size_t mb_rem_usize(size_t a, size_t b, const char *file, uint32_t line) {
    if (b == 0u) { mb_divzero_fail(file, line); }
    return a % b;
}

static inline int32_t mb_narrow_i32(int64_t v, const char *file, uint32_t line) {
    if (v < INT32_MIN || v > INT32_MAX) { mb_overflow_fail(file, line); }
    return (int32_t)v;
}

static inline int16_t mb_narrow_i16(int64_t v, const char *file, uint32_t line) {
    if (v < INT16_MIN || v > INT16_MAX) { mb_overflow_fail(file, line); }
    return (int16_t)v;
}

static inline int8_t mb_narrow_i8(int64_t v, const char *file, uint32_t line) {
    if (v < INT8_MIN || v > INT8_MAX) { mb_overflow_fail(file, line); }
    return (int8_t)v;
}

static inline ptrdiff_t mb_narrow_isize(int64_t v, const char *file, uint32_t line) {
    if (v < PTRDIFF_MIN || v > PTRDIFF_MAX) { mb_overflow_fail(file, line); }
    return (ptrdiff_t)v;
}

static inline uint32_t mb_narrow_u32(uint64_t v, const char *file, uint32_t line) {
    if (v > UINT32_MAX) { mb_overflow_fail(file, line); }
    return (uint32_t)v;
}

static inline uint16_t mb_narrow_u16(uint64_t v, const char *file, uint32_t line) {
    if (v > UINT16_MAX) { mb_overflow_fail(file, line); }
    return (uint16_t)v;
}

static inline uint8_t mb_narrow_u8(uint64_t v, const char *file, uint32_t line) {
    if (v > UINT8_MAX) { mb_overflow_fail(file, line); }
    return (uint8_t)v;
}

/* -------------------------------------------------------------------------
 * MbBumpAlloc: simple zero-leak bump allocator for `using alloc` capabilities
 * ------------------------------------------------------------------------- */

typedef struct MbBumpAlloc {
    uint8_t *base;
    size_t cap;
    size_t used;
} MbBumpAlloc;

static inline MbBumpAlloc MbBumpAlloc__new(void) {
    MbBumpAlloc a;
    a.cap = 65536u;
    a.used = 0u;
    a.base = (uint8_t *)malloc(a.cap);
    if (a.base == NULL) {
        mb_trap_msg("out of memory in MbBumpAlloc::new", __FILE__, (uint32_t)__LINE__);
    }
    return a;
}

static inline void *mb_bump_alloc_raw(MbBumpAlloc *self, size_t count, size_t elem_size, size_t align) {
    size_t mask;
    size_t aligned;
    size_t total;
    void *ptr;
    if (self == NULL || self->base == NULL) {
        mb_trap_msg("null MbBumpAlloc", __FILE__, (uint32_t)__LINE__);
    }
    if (align == 0u || (align & (align - 1u)) != 0u) {
        mb_trap_msg("invalid alignment", __FILE__, (uint32_t)__LINE__);
    }
    if (elem_size != 0u && count > SIZE_MAX / elem_size) {
        mb_trap_msg("allocation size overflow", __FILE__, (uint32_t)__LINE__);
    }
    total = count * elem_size;
    mask = align - 1u;
    if (self->used > SIZE_MAX - mask) {
        mb_trap_msg("bump offset overflow", __FILE__, (uint32_t)__LINE__);
    }
    aligned = (self->used + mask) & ~mask;
    if (total > self->cap || aligned > self->cap - total) {
        mb_trap_msg("MbBumpAlloc out of capacity", __FILE__, (uint32_t)__LINE__);
    }
    ptr = (void *)(self->base + aligned);
    if (total > 0u) {
        memset(ptr, 0, total);
    }
    self->used = aligned + total;
    return ptr;
}

static inline MbSlice_u8 MbBumpAlloc__alloc_u8(MbBumpAlloc *self, size_t count) {
    MbSlice_u8 s;
    s.ptr = (uint8_t *)mb_bump_alloc_raw(self, count, sizeof(uint8_t), 1u);
    s.len = count;
    return s;
}

static inline MbSlice_u32 MbBumpAlloc__alloc_u32(MbBumpAlloc *self, size_t count) {
    MbSlice_u32 s;
    s.ptr = (uint32_t *)mb_bump_alloc_raw(self, count, sizeof(uint32_t), 4u);
    s.len = count;
    return s;
}

static inline MbSlice_u64 MbBumpAlloc__alloc_u64(MbBumpAlloc *self, size_t count) {
    MbSlice_u64 s;
    s.ptr = (uint64_t *)mb_bump_alloc_raw(self, count, sizeof(uint64_t), 8u);
    s.len = count;
    return s;
}

static inline MbSlice_i64 MbBumpAlloc__alloc_i64(MbBumpAlloc *self, size_t count) {
    MbSlice_i64 s;
    s.ptr = (int64_t *)mb_bump_alloc_raw(self, count, sizeof(int64_t), 8u);
    s.len = count;
    return s;
}

static inline size_t MbBumpAlloc__used(const MbBumpAlloc *self) {
    if (self == NULL) {
        mb_trap_msg("null MbBumpAlloc", __FILE__, (uint32_t)__LINE__);
    }
    return self->used;
}

static inline void MbBumpAlloc__free(MbBumpAlloc *self) {
    if (self != NULL && self->base != NULL) {
        free(self->base);
        self->base = NULL;
        self->cap = 0u;
        self->used = 0u;
    }
}

/* -------------------------------------------------------------------------
 * Print helpers for Stage-0 println! / print!
 * ------------------------------------------------------------------------- */

static inline void mb_print_cstr(const char *s, size_t len) {
    if (len > 0u && s != NULL) {
        (void)fwrite(s, 1u, len, stdout);
    }
}

static inline void mb_print_str(MbStrSlice s) {
    mb_print_cstr(s.ptr, s.len);
}

static inline void mb_print_i64(int64_t v) {
    (void)printf("%lld", (long long)v);
}

static inline void mb_print_u64(uint64_t v) {
    (void)printf("%llu", (unsigned long long)v);
}

static inline void mb_print_bool(bool v) {
    (void)fputs(v ? "true" : "false", stdout);
}

static inline void mb_print_char(uint8_t c) {
    (void)putchar((int)c);
}

static inline void mb_print_newline(void) {
    (void)putchar('\n');
}

#ifndef MB_DEF_REVERSE_BITS_UINT
#define MB_DEF_REVERSE_BITS_UINT
static inline uint32_t mb_reverse_bits_u32(uint32_t x) {
    x = ((x & 0x55555555u) << 1u) | ((x >> 1u) & 0x55555555u);
    x = ((x & 0x33333333u) << 2u) | ((x >> 2u) & 0x33333333u);
    x = ((x & 0x0F0F0F0Fu) << 4u) | ((x >> 4u) & 0x0F0F0F0Fu);
    x = ((x & 0x00FF00FFu) << 8u) | ((x >> 8u) & 0x00FF00FFu);
    return (x << 16u) | (x >> 16u);
}
static inline uint16_t mb_reverse_bits_u16(uint16_t x) {
    return (uint16_t)(mb_reverse_bits_u32((uint32_t)x) >> 16u);
}
static inline uint8_t mb_reverse_bits_u8(uint8_t x) {
    return (uint8_t)(mb_reverse_bits_u32((uint32_t)x) >> 24u);
}
static inline uint64_t mb_reverse_bits_u64(uint64_t x) {
    uint64_t hi = (uint64_t)mb_reverse_bits_u32((uint32_t)(x & UINT64_C(0xFFFFFFFF)));
    uint64_t lo = (uint64_t)mb_reverse_bits_u32((uint32_t)(x >> 32u));
    return (hi << 32u) | lo;
}
#endif /* MB_DEF_REVERSE_BITS_UINT */

#endif /* MBLAZE_RT_H */
