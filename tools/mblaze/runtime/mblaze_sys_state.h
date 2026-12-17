#ifndef MBLAZE_SYS_STATE_H
#define MBLAZE_SYS_STATE_H

/* Any runtime entry header can precede the OS shim or PAL in generated
 * units. Select the host API before even the first ISO system header. */
#if defined(_WIN32)
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0600 /* SRW locks for disk I/O */
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#else
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#if defined(__linux__) && !defined(_DEFAULT_SOURCE)
#define _DEFAULT_SOURCE 1 /* MAP_ANONYMOUS under strict C99 */
#endif
#if defined(__linux__) && !defined(_FILE_OFFSET_BITS)
#define _FILE_OFFSET_BITS 64
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(__linux__)
/* SYS_futex takes the kernel ABI's timespec, independent of libc's time_t.
 * x32 shares the x86-64 syscall layout and RV32 starts with time64. */
#if (defined(__x86_64__) && defined(__ILP32__)) || \
    (defined(__riscv_xlen) && __riscv_xlen == 32)
typedef int64_t MbSysFutexSec;
#else
typedef long MbSysFutexSec;
#endif
typedef struct MbSysFutexTime {
    MbSysFutexSec seconds;
    MbSysFutexSec nanoseconds;
} MbSysFutexTime;
#endif

/* Shared by the PAL, the OS shim and the bridge. */
static inline uint64_t mb_os_ns(uint64_t sec, uint64_t nsec) {
    if (sec > (UINT64_MAX - nsec) / UINT64_C(1000000000)) {
        return UINT64_MAX;
    }
    return sec * UINT64_C(1000000000) + nsec;
}

static inline uint64_t mb_os_filetime_ns(uint64_t ticks) {
    const uint64_t epoch = UINT64_C(116444736000000000);
    if (ticks <= epoch) { return UINT64_C(0); }
    ticks -= epoch;
    return ticks > UINT64_MAX / UINT64_C(100) ? UINT64_MAX : ticks * UINT64_C(100);
}

/* Divide first so the tick count can span the full lifetime of the clock.
 * For unusually high frequencies, generate each decimal digit separately
 * without multiplying the remainder past UINT64_MAX. */
static inline uint64_t mb_os_ticks_ns(uint64_t ticks, uint64_t freq) {
    if (freq == UINT64_C(0)) { return UINT64_C(0); }
    uint64_t sec = ticks / freq;
    uint64_t rem = ticks % freq;
    uint64_t ns = UINT64_C(0);
    if (rem <= UINT64_MAX / UINT64_C(1000000000)) {
        ns = rem * UINT64_C(1000000000) / freq;
    } else {
        unsigned int i;
        for (i = 0u; i < 9u; ++i) {
            uint64_t digit_rem = UINT64_C(0);
            unsigned int j;
            ns *= UINT64_C(10);
            for (j = 0u; j < 10u; ++j) {
                if (digit_rem >= freq - rem) {
                    digit_rem -= freq - rem;
                    ++ns;
                } else {
                    digit_rem += rem;
                }
            }
            rem = digit_rem;
        }
    }
    return mb_os_ns(sec, ns);
}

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
