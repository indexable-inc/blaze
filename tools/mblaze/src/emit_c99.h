#ifndef MBLAZE_EMIT_C99_H
#define MBLAZE_EMIT_C99_H

#include "arena.h"
#include "resolve.h"

#include <stdbool.h>
#include <stdio.h>

bool mb_emit_c99(
    MbArena *arena,
    const MbResolvedProgram *prog,
    const char *rt_header,
    bool is_lib,
    const char *crate_prefix,
    MbStrBuf *out_c,
    FILE *err_out
);

enum { MB_C99_MAX_SHARDS = 256 };

/* Caller owns distinct, initially empty output buffers for shared.h, main
 * and 1..MB_C99_MAX_SHARDS numbered shards. Zero is the single-TU adapter. */
bool mb_emit_c99_shards(
    MbArena *arena,
    const MbResolvedProgram *prog,
    const char *rt_header,
    bool is_lib,
    const char *crate_prefix,
    MbStrBuf *shared,
    MbStrBuf *main_c,
    MbStrBuf *shards,
    unsigned count,
    FILE *err_out
);

#endif /* MBLAZE_EMIT_C99_H */
