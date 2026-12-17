#include "arena.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void mb_oom(const char *where) {
    (void)fprintf(stderr, "mblaze fatal: out of memory (%s)\n", where);
    exit(1);
}

static void mb_arena_fatal(const char *msg) {
    (void)fprintf(stderr, "mblaze fatal: %s\n", msg);
    exit(1);
}

MbStr mb_str_empty(void) {
    MbStr s;
    s.ptr = "";
    s.len = 0u;
    return s;
}

void mb_arena_init(MbArena *arena, size_t default_cap) {
    if (arena == NULL) {
        mb_arena_fatal("null arena in mb_arena_init");
    }
    arena->head = NULL;
    arena->default_cap = (default_cap >= 1024u) ? default_cap : 65536u;
}

#define MB_ARENA_MAX_ALIGN 16u

static MbArenaChunk *mb_arena_new_chunk(size_t cap) {
    MbArenaChunk *chunk;
    uint8_t *data;
    const size_t mask = MB_ARENA_MAX_ALIGN - 1u;
    size_t misalignment;
    if (cap == 0u) {
        cap = 65536u;
    }
    /* Offsets are aligned relative to data. Some 32-bit allocators only
     * guarantee eight-byte alignment, so align the payload itself too. */
    if (cap > SIZE_MAX - sizeof(*chunk) - mask) {
        mb_arena_fatal("arena chunk size overflow");
    }
    chunk = (MbArenaChunk *)malloc(sizeof(*chunk) + mask + cap);
    if (chunk == NULL) {
        mb_oom("arena chunk");
    }
    data = (uint8_t *)chunk + sizeof(*chunk);
    misalignment = (size_t)((uintptr_t)data & mask);
    chunk->next = NULL;
    chunk->data = data + ((MB_ARENA_MAX_ALIGN - misalignment) & mask);
    chunk->cap = cap;
    chunk->used = 0u;
    return chunk;
}

static void *mb_arena_alloc_raw(MbArena *arena, size_t size, size_t align) {
    size_t eff_align;
    size_t mask;
    size_t aligned_used;
    void *result;

    if (arena == NULL) {
        mb_arena_fatal("null arena in mb_arena_alloc");
    }
    eff_align = (align == 0u) ? 8u : align;
    if ((eff_align & (eff_align - 1u)) != 0u || eff_align > MB_ARENA_MAX_ALIGN) {
        mb_arena_fatal("invalid arena alignment (must be power of 2 <= 16)");
    }
    if (size == 0u) {
        size = 1u;
    }
    mask = eff_align - 1u;

    if (arena->head != NULL) {
        MbArenaChunk *cur = arena->head;
        if (cur->used <= SIZE_MAX - mask) {
            aligned_used = (cur->used + mask) & ~mask;
            if (size <= cur->cap && aligned_used <= cur->cap - size) {
                result = (void *)(cur->data + aligned_used);
                cur->used = aligned_used + size;
                return result;
            }
        }
    }

    {
        size_t next_cap = arena->default_cap;
        if (size > next_cap) {
            next_cap = size;
        }
        if (arena->head != NULL && arena->head->cap <= SIZE_MAX / 2u) {
            size_t doubled = arena->head->cap * 2u;
            if (doubled > next_cap && doubled <= 4u * 1024u * 1024u) {
                next_cap = doubled;
            }
        }
        {
            MbArenaChunk *chunk = mb_arena_new_chunk(next_cap);
            chunk->next = arena->head;
            arena->head = chunk;
            result = (void *)chunk->data;
            chunk->used = size;
            return result;
        }
    }
}

void *mb_arena_alloc(MbArena *arena, size_t size, size_t align) {
    void *result = mb_arena_alloc_raw(arena, size, align);
    memset(result, 0, size == 0u ? 1u : size);
    return result;
}

void *mb_arena_alloc_array(MbArena *arena, size_t count, size_t elem_size, size_t align) {
    if (count == 0u) {
        return NULL;
    }
    if (elem_size != 0u && count > SIZE_MAX / elem_size) {
        mb_arena_fatal("array allocation size overflow");
    }
    return mb_arena_alloc(arena, count * elem_size, align);
}

char *mb_arena_strdup(MbArena *arena, MbStr s) {
    char *dst;
    if (s.len == SIZE_MAX) {
        mb_arena_fatal("string length overflow");
    }
    dst = (char *)mb_arena_alloc_raw(arena, s.len + 1u, 1u);
    if (s.len > 0u) {
        if (s.ptr != NULL) {
            memcpy(dst, s.ptr, s.len);
        } else {
            memset(dst, 0, s.len);
        }
    }
    dst[s.len] = '\0';
    return dst;
}

char *mb_arena_strdup_cstr(MbArena *arena, const char *s) {
    return mb_arena_strdup(arena, mb_str_from_cstr(s));
}

MbStr mb_arena_copy_str(MbArena *arena, MbStr s) {
    MbStr out;
    out.ptr = mb_arena_strdup(arena, s);
    out.len = s.len;
    return out;
}

void mb_arena_free_all(MbArena *arena) {
    MbArenaChunk *cur;
    if (arena == NULL) {
        return;
    }
    cur = arena->head;
    while (cur != NULL) {
        MbArenaChunk *next = cur->next;
        free(cur);
        cur = next;
    }
    arena->head = NULL;
}

void mb_strbuf_init(MbStrBuf *sb) {
    if (sb == NULL) {
        mb_arena_fatal("null strbuf");
    }
    sb->data = NULL;
    sb->len = 0u;
    sb->cap = 0u;
}

void mb_strbuf_free(MbStrBuf *sb) {
    if (sb == NULL) {
        return;
    }
    free(sb->data);
    sb->data = NULL;
    sb->len = 0u;
    sb->cap = 0u;
}

void mb_strbuf_clear(MbStrBuf *sb) {
    if (sb == NULL) {
        return;
    }
    sb->len = 0u;
    if (sb->data != NULL && sb->cap > 0u) {
        sb->data[0] = '\0';
    }
}

void mb_strbuf_reserve(MbStrBuf *sb, size_t extra) {
    size_t needed;
    size_t new_cap;
    char *new_data;

    if (sb == NULL) {
        mb_arena_fatal("null strbuf in reserve");
    }
    if (extra >= SIZE_MAX - sb->len) {
        mb_arena_fatal("strbuf capacity overflow");
    }
    needed = sb->len + extra + 1u;
    if (needed <= sb->cap) {
        return;
    }
    new_cap = (sb->cap == 0u) ? 256u : sb->cap;
    while (new_cap < needed) {
        if (new_cap > SIZE_MAX / 2u) {
            new_cap = needed;
            break;
        }
        new_cap *= 2u;
    }
    new_data = (char *)realloc(sb->data, new_cap);
    if (new_data == NULL) {
        mb_oom("strbuf grow");
    }
    sb->data = new_data;
    sb->cap = new_cap;
    sb->data[sb->len] = '\0';
}

void mb_strbuf_push_char(MbStrBuf *sb, char c) {
    mb_strbuf_reserve(sb, 1u);
    sb->data[sb->len] = c;
    sb->len += 1u;
    sb->data[sb->len] = '\0';
}

void mb_strbuf_push_str(MbStrBuf *sb, MbStr s) {
    if (s.len == 0u || s.ptr == NULL) {
        return;
    }
    if (sb == NULL) {
        mb_arena_fatal("null strbuf in push_str");
    }
    if (s.len >= SIZE_MAX - sb->len) {
        mb_arena_fatal("strbuf capacity overflow");
    }
    if (sb->len + s.len >= sb->cap) {
        /* A slice of this buffer must stay live until both copies finish. */
        MbStrBuf grown = {0};
        mb_strbuf_reserve(&grown, sb->len + s.len);
        if (sb->len != 0u) {
            memcpy(grown.data, sb->data, sb->len);
        }
        memcpy(grown.data + sb->len, s.ptr, s.len);
        grown.len = sb->len;
        free(sb->data);
        *sb = grown;
    } else {
        memmove(sb->data + sb->len, s.ptr, s.len);
    }
    sb->len += s.len;
    sb->data[sb->len] = '\0';
}

void mb_strbuf_push_cstr(MbStrBuf *sb, const char *s) {
    if (s == NULL) {
        return;
    }
    mb_strbuf_push_str(sb, mb_str_from_cstr(s));
}

void mb_strbuf_push_u64(MbStrBuf *sb, uint64_t val) {
    char tmp[32];
    size_t n = 0u;
    if (val == 0u) {
        mb_strbuf_push_char(sb, '0');
        return;
    }
    while (val > 0u) {
        uint64_t digit = val % 10u;
        tmp[n] = (char)('0' + (int)digit);
        n += 1u;
        val /= 10u;
    }
    mb_strbuf_reserve(sb, n);
    while (n > 0u) {
        n -= 1u;
        mb_strbuf_push_char(sb, tmp[n]);
    }
}

void mb_strbuf_push_i64(MbStrBuf *sb, int64_t val) {
    uint64_t mag;
    if (val < 0) {
        mb_strbuf_push_char(sb, '-');
        /* Compute unsigned magnitude without signed negation overflow UB */
        mag = (uint64_t)(-(val + 1)) + 1u;
    } else {
        mag = (uint64_t)val;
    }
    mb_strbuf_push_u64(sb, mag);
}

MbStr mb_strbuf_as_str(const MbStrBuf *sb) {
    MbStr out;
    if (sb == NULL || sb->data == NULL) {
        return mb_str_empty();
    }
    out.ptr = sb->data;
    out.len = sb->len;
    return out;
}
