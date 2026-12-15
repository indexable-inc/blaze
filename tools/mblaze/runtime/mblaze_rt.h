#ifndef MBLAZE_RT_H
#define MBLAZE_RT_H

#include "mblaze_sys_state.h"
#include "mblaze_core.h"
#include "mblaze_simd.h"
#include <float.h>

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
    if (storage == NULL || cap == NULL || stride == 0u || len > *cap) { return false; }
    limit = (size_t)PTRDIFF_MAX / stride;
    if (*cap > limit || (*cap != 0u && *storage == NULL)) { return false; }
    if (additional <= *cap - len) { return true; }
    if (additional > limit - len) { return false; }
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
                  kind != NULL ? kind : "unknown", file != NULL ? file : "<unknown>",
                  (unsigned long)line);
    abort();
}

static inline void mb_bounds_fail(size_t idx, size_t len, const char *file, uint32_t line) {
    (void)fprintf(stderr,
                  "mblaze runtime trap (index out of bounds: index %llu >= len %llu) at %s:%lu\n",
                  (unsigned long long)idx,
                  (unsigned long long)len,
                  file != NULL ? file : "<unknown>",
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

static inline MbString mb_fmt_try_from_int_error(MbTryFromIntError err, bool debug) {
    const char *text = debug
        ? (err.negative ? "TryFromIntError(NegOverflow)" : "TryFromIntError(PosOverflow)")
        : (err.negative ? "number too small to fit in target type" : "number too large to fit in target type");
    return MbString__from_str((MbStrSlice){text, strlen(text)});
}

static inline MbString mb_fmt_utf8_error(MbUtf8Error err, bool debug) {
    char buf[112];
    int n;
    if (debug) {
        n = err.error_len == 0u
            ? snprintf(buf, sizeof(buf), "Utf8Error { valid_up_to: %zu, error_len: None }", err.valid_up_to)
            : snprintf(buf, sizeof(buf), "Utf8Error { valid_up_to: %zu, error_len: Some(%zu) }", err.valid_up_to, err.error_len);
    } else {
        n = err.error_len == 0u
            ? snprintf(buf, sizeof(buf), "incomplete utf-8 byte sequence from index %zu", err.valid_up_to)
            : snprintf(buf, sizeof(buf), "invalid utf-8 sequence of %zu bytes from index %zu", err.error_len, err.valid_up_to);
    }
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
    if (text->len >= (size_t)PTRDIFF_MAX || padding >= (size_t)PTRDIFF_MAX - text->len) {
        mblaze_panic("format width overflow");
    }
    size_t len = text->len + padding;
    if (len > text->cap) {
        char *bytes = (char *)realloc(text->ptr, len + 1u);
        if (bytes == NULL) { mblaze_panic("format padding allocation failed"); }
        text->ptr = bytes;
        text->cap = len;
    }
    size_t offset = left ? text->len : 0u;
    if (zero) { offset = text->len != 0u && text->ptr[0] == '-' ? 1u : 0u; }
    if (zero && text->len >= 2u && text->ptr[0] == '0' && text->ptr[1] == 'x') { offset = 2u; }
    memmove(text->ptr + offset + padding, text->ptr + offset, text->len - offset);
    memset(text->ptr + offset, zero ? '0' : ' ', padding);
    text->ptr[len] = '\0';
    text->len = len;
}

static inline bool mb_fmt_pointer(MbFmtFormatter *f, uintptr_t address) {
    char bytes[2u + sizeof(uintptr_t) * 2u];
    size_t i = sizeof(bytes);
    do {
        bytes[--i] = "0123456789abcdef"[address & 15u];
        address >>= 4u;
    } while (address != 0u || (f->alternate && i > 2u));
    bytes[--i] = 'x';
    bytes[--i] = '0';
    return mb_fmt_write_cstr(f, bytes + i, sizeof(bytes) - i);
}

static inline void mb_fmt_hex_prefix(MbString *text) {
    MbString__append(text, "0x", 2u);
    memmove(text->ptr + 2u, text->ptr, text->len - 2u);
    memcpy(text->ptr, "0x", 2u);
}

static inline MbString mb_fmt_precision(double value, unsigned precision) {
    /* snprintf's count must fit int, including sign, integer digits and point. */
    if (precision > (unsigned)(INT_MAX - DBL_MAX_10_EXP - 3)) {
        mblaze_panic("float precision overflow");
    }
    int n = snprintf(NULL, 0u, "%.*f", (int)precision, value);
    if (n < 0) { mblaze_panic("formatting float failed"); }
    char *buf = (char *)malloc((size_t)n + 1u);
    if (buf == NULL || snprintf(buf, (size_t)n + 1u, "%.*f", (int)precision, value) != n) {
        free(buf);
        mblaze_panic("formatting float failed");
    }
    return (MbString){buf, (size_t)n, (size_t)n};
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
            free(out.ptr);
            mblaze_panic("invalid UTF-8 in Debug");
        }
        i += n;
        if ((cp == (uint32_t)'"' || cp == (uint32_t)'\'') && cp != quote) {
            char byte = (char)cp;
            MbString__append(&out, &byte, 1u);
            continue;
        }
        escaped = mb_char_escape_debug_at(cp, i == n);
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
    if (lo > hi || hi > str.len) { mblaze_panic("substring out of bounds"); }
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
    size_t advance = 0u;
    if (start >= text.len || text.ptr == NULL ||
        !mb_utf8_decode_next((const uint8_t *)text.ptr + start, text.len - start, ch, &advance)) {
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
    uint8_t bytes[4];
    size_t len = mb_char_encode_utf8(ch, bytes);
    if (len == 0u) { mblaze_panic("char::encode_utf8: invalid scalar"); }
    if (cap < len) { mb_bounds_fail(len - 1u, cap, "char::encode_utf8", 0u); }
    memcpy(dst, bytes, len);
    return (MbStrSlice){(const char *)dst, len};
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
    bool terminator;
    bool finished;
    bool (*predicate)(uint32_t);
    /* Bytes immediately after text already matched from the back. */
    size_t suffix_len;
} MbStrSplitChars;

static inline bool mb_str_split_chars_ready(const MbStrSplitChars *iter) {
    return !iter->finished && (iter->text.len || iter->suffix_len || (!iter->inclusive && !iter->terminator));
}

/* False means the trailing empty field was skipped. Keep scanning. */
static inline bool mb_str_split_chars_commit(MbStrSplitChars *iter, MbStrSlice *out,
                                             MbChars remaining, size_t before, bool matched) {
    if (!matched) {
        *out = (MbStrSlice){ iter->text.ptr, iter->text.len + iter->suffix_len };
        iter->finished = true;
        return true;
    }
    if (iter->reverse) {
        bool skip_empty = iter->inclusive || iter->terminator;
        *out = (MbStrSlice){ iter->text.ptr + before, iter->text.len - before + iter->suffix_len };
        /* The delimiter belongs to the preceding field. Don't test it twice. */
        if (iter->inclusive) { iter->suffix_len = before - remaining.len; }
        iter->terminator = false;
        iter->text = remaining;
        return !skip_empty || out->len != 0u;
    } else {
        size_t rest = iter->inclusive ? remaining.len : before;
        *out = (MbStrSlice){ iter->text.ptr, iter->text.len - rest };
    }
    iter->text = remaining;
    return true;
}

static inline bool mb_str_split_chars_next(MbStrSplitChars *iter, MbStrSlice *out) {
    MbChars remaining = iter->text;
    uint32_t ch;
    if (!mb_str_split_chars_ready(iter)) { return false; }
    for (;;) {
        MbChars before = remaining;
        bool more = iter->reverse ? mb_chars_next_back(&remaining, &ch) : mb_chars_next(&remaining, &ch);
        if (more && !mb_char_matches(ch, iter->predicate, iter->set, iter->count)) { continue; }
        if (mb_str_split_chars_commit(iter, out, remaining, before.len, more)) { return true; }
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
    size_t valid;
    size_t invalid;
    if (it == NULL || out == NULL || it->len == 0u) { return false; }
    if (it->ptr == NULL) { mblaze_panic("null UTF-8 chunk"); }
    if (!mb_utf8_validate_ex(it->ptr, it->len, &valid, &invalid) && invalid == 0u) {
        invalid = it->len - valid; /* Truncated final sequence. */
    }
    out->valid.ptr = (const char *)it->ptr;
    out->valid.len = valid;
    out->invalid.ptr = it->ptr + valid;
    out->invalid.len = invalid;
    it->ptr += valid + invalid;
    it->len -= valid + invalid;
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
    if ((a == min_value || a == INT64_MIN) && b == -1) { mb_overflow_fail(file, line); }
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
    if (count >= width || count > UINT32_MAX) { mb_overflow_fail(file, line); }
    return (uint32_t)count;
}

static inline int64_t mb_shl_i64(int64_t a, uint64_t sh, const char *file, uint32_t line) {
    uint64_t ua = (uint64_t)a;
    if (sh >= 64u) { mb_overflow_fail(file, line); }
    ua <<= (unsigned int)sh;
    memcpy(&a, &ua, sizeof(a));
    return a;
}

/* Count already checked or masked. Complement around an unsigned shift
 * for sign fill, keeping the conversion back to int64_t in range. */
static inline int64_t mb_asr_i64(int64_t a, uint32_t sh) {
    sh &= 63u;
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
    size_t padding;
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
    if (self->used > self->cap) {
        mb_trap_msg("bump offset overflow", __FILE__, (uint32_t)__LINE__);
    }
    padding = mb_align_offset(self->base + self->used, align);
    if (padding > self->cap - self->used || total > self->cap - self->used - padding) {
        mb_trap_msg("MbBumpAlloc out of capacity", __FILE__, (uint32_t)__LINE__);
    }
    aligned = self->used + padding;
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
