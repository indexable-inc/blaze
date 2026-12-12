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
    bool use_msvc_abi,
    const char *crate_prefix,
    MbStrBuf *out_c,
    FILE *err_out
);

#endif /* MBLAZE_EMIT_C99_H */
