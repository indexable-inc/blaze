#ifndef MBLAZE_SYS_STATE_H
#define MBLAZE_SYS_STATE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The PAL and the bridge expose different page-size functions. Share only
 * the bridge storage declaration, independent of their include order. */
typedef struct MbSysRuntimeState {
    size_t cached_page;
    uint64_t entropy_state;
    bool entropy_deterministic;
} MbSysRuntimeState;

#ifdef MBLAZE_SHARDED
extern MbSysRuntimeState mb_sys_state;
#define MBLAZE_DEFINE_SYS_STATE MbSysRuntimeState mb_sys_state;
#endif

#endif
