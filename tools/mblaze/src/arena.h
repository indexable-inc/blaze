#ifndef MBLAZE_ARENA_H
#define MBLAZE_ARENA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct MbStr {
    const char *ptr;
    size_t len;
} MbStr;

MbStr mb_str_empty(void);

/* Expose literal lengths to the caller so mismatches need no byte comparison. */
static inline MbStr mb_str_from_cstr(const char *s) {
    MbStr out = {s != NULL ? s : "", s != NULL ? strlen(s) : 0u};
    return out;
}

static inline bool mb_str_eq(MbStr a, MbStr b) {
    if (a.len != b.len) {
        return false;
    }
    if (a.len == 0u) {
        return true;
    }
    if (a.ptr == NULL || b.ptr == NULL) {
        return false;
    }
    return a.ptr == b.ptr || memcmp(a.ptr, b.ptr, a.len) == 0;
}

static inline bool mb_str_eq_cstr(MbStr a, const char *b) {
    return mb_str_eq(a, mb_str_from_cstr(b));
}

typedef struct MbArenaChunk {
    struct MbArenaChunk *next;
    uint8_t *data;
    size_t cap;
    size_t used;
} MbArenaChunk;

typedef struct MbArena {
    MbArenaChunk *head;
    size_t default_cap;
} MbArena;

void mb_arena_init(MbArena *arena, size_t default_cap);
void *mb_arena_alloc(MbArena *arena, size_t size, size_t align);
void *mb_arena_alloc_array(MbArena *arena, size_t count, size_t elem_size, size_t align);
char *mb_arena_strdup(MbArena *arena, MbStr s);
char *mb_arena_strdup_cstr(MbArena *arena, const char *s);
MbStr mb_arena_copy_str(MbArena *arena, MbStr s);
void mb_arena_free_all(MbArena *arena);

typedef struct MbStrBuf {
    char *data;
    size_t len;
    size_t cap;
} MbStrBuf;

void mb_strbuf_init(MbStrBuf *sb);
void mb_strbuf_free(MbStrBuf *sb);
void mb_strbuf_clear(MbStrBuf *sb);
void mb_strbuf_reserve(MbStrBuf *sb, size_t extra);
void mb_strbuf_push_char(MbStrBuf *sb, char c);
void mb_strbuf_push_cstr(MbStrBuf *sb, const char *s);
void mb_strbuf_push_str(MbStrBuf *sb, MbStr s);
void mb_strbuf_push_u64(MbStrBuf *sb, uint64_t val);
void mb_strbuf_push_i64(MbStrBuf *sb, int64_t val);
MbStr mb_strbuf_as_str(const MbStrBuf *sb);

#endif /* MBLAZE_ARENA_H */
