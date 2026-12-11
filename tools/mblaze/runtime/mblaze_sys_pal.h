#ifndef MBLAZE_SYS_PAL_H
#define MBLAZE_SYS_PAL_H

/*
 * mblaze_sys_pal.h — Portable C99 OS Platform Abstraction Layer for blaze_sys_c99.rs.
 *
 * Backs the bootstrap `blaze-sys` PAL (mmap, munmap, mprotect, madvise, page_size,
 * monotonic clock, sched_yield, uname, abort) with real OS primitives on POSIX
 * (macOS / Linux / Fil-C) and portable C99 fallback elsewhere.
 *
 * Pure ISO C99 (-std=c99 -Wall -Wextra -Werror -Wpedantic -Wconversion).
 */

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__APPLE__) || defined(__linux__) || defined(__unix__)
#include <errno.h>
#include <sched.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <time.h>
#include <unistd.h>
#define MBLAZE_PAL_POSIX 1
#else
#define MBLAZE_PAL_POSIX 0
#endif

static inline size_t mb_sys_page_size(void) {
#if MBLAZE_PAL_POSIX
    long p = sysconf(_SC_PAGESIZE);
    return (p > 0) ? (size_t)p : (size_t)4096u;
#else
    return (size_t)4096u;
#endif
}

static inline uint8_t *mb_sys_mmap(size_t len, uint32_t prot_bits, uint32_t flags_bits, int32_t *err_out) {
#if MBLAZE_PAL_POSIX
    int prot = PROT_NONE;
    int flags = MAP_PRIVATE;
    void *p;
    if ((prot_bits & 1u) != 0u) { prot |= PROT_READ; }
    if ((prot_bits & 2u) != 0u) { prot |= PROT_WRITE; }
    if ((prot_bits & 4u) != 0u) { prot |= PROT_EXEC; }
#if defined(MAP_ANON)
    if ((flags_bits & 2u) != 0u) { flags |= MAP_ANON; }
#elif defined(MAP_ANONYMOUS)
    if ((flags_bits & 2u) != 0u) { flags |= MAP_ANONYMOUS; }
#endif
    if ((flags_bits & 4u) != 0u) { flags |= MAP_FIXED; }
    p = mmap(NULL, len, prot, flags, -1, (off_t)0);
    if (p == MAP_FAILED) {
        if (err_out != NULL) { *err_out = (int32_t)errno; }
        return NULL;
    }
    if (err_out != NULL) { *err_out = 0; }
    return (uint8_t *)p;
#else
    (void)prot_bits;
    (void)flags_bits;
    uint8_t *p = (uint8_t *)calloc(1u, len > 0u ? len : 1u);
    if (err_out != NULL) { *err_out = (p != NULL) ? 0 : 12; }
    return p;
#endif
}

static inline int32_t mb_sys_munmap(uint8_t *addr, size_t len) {
#if MBLAZE_PAL_POSIX
    if (munmap((void *)addr, len) != 0) {
        return (int32_t)errno;
    }
    return 0;
#else
    (void)len;
    free(addr);
    return 0;
#endif
}

static inline int32_t mb_sys_mprotect(uint8_t *addr, size_t len, uint32_t prot_bits) {
#if MBLAZE_PAL_POSIX
    int prot = PROT_NONE;
    if ((prot_bits & 1u) != 0u) { prot |= PROT_READ; }
    if ((prot_bits & 2u) != 0u) { prot |= PROT_WRITE; }
    if ((prot_bits & 4u) != 0u) { prot |= PROT_EXEC; }
    if (mprotect((void *)addr, len, prot) != 0) {
        return (int32_t)errno;
    }
    return 0;
#else
    (void)addr;
    (void)len;
    (void)prot_bits;
    return 0;
#endif
}

static inline int32_t mb_sys_madvise(uint8_t *addr, size_t len, uint32_t advice_code) {
#if MBLAZE_PAL_POSIX && defined(MADV_NORMAL) && defined(MADV_DONTNEED)
    int adv = MADV_NORMAL;
    switch (advice_code) {
        case 1u: adv = MADV_DONTNEED; break;
#if defined(MADV_FREE_REUSABLE)
        case 2u: adv = MADV_FREE_REUSABLE; break;
#else
        case 2u: adv = MADV_DONTNEED; break;
#endif
#if defined(MADV_FREE_REUSE)
        case 3u: adv = MADV_FREE_REUSE; break;
#endif
#if defined(MADV_WILLNEED)
        case 4u: adv = MADV_WILLNEED; break;
#endif
        default: adv = MADV_NORMAL; break;
    }
    if (madvise((void *)addr, len, adv) != 0) {
        return (int32_t)errno;
    }
    return 0;
#elif MBLAZE_PAL_POSIX && defined(POSIX_MADV_NORMAL) && defined(POSIX_MADV_DONTNEED)
    int adv = POSIX_MADV_NORMAL;
    int rc;
    switch (advice_code) {
        case 1u: adv = POSIX_MADV_DONTNEED; break;
        case 2u: adv = POSIX_MADV_DONTNEED; break;
#if defined(POSIX_MADV_WILLNEED)
        case 4u: adv = POSIX_MADV_WILLNEED; break;
#endif
        default: adv = POSIX_MADV_NORMAL; break;
    }
    rc = posix_madvise((void *)addr, len, adv);
    return (rc != 0) ? (int32_t)rc : 0;
#else
    (void)addr;
    (void)len;
    (void)advice_code;
    return 0;
#endif
}

static inline int32_t mb_sys_clock_gettime(uint32_t clk_id, int64_t *sec_out, int64_t *nsec_out) {
#if MBLAZE_PAL_POSIX && defined(CLOCK_MONOTONIC)
    struct timespec ts;
    clockid_t cid = (clk_id == 0u) ? CLOCK_MONOTONIC : CLOCK_REALTIME;
    if (clock_gettime(cid, &ts) != 0) {
        return (int32_t)errno;
    }
    if (sec_out != NULL) { *sec_out = (int64_t)ts.tv_sec; }
    if (nsec_out != NULL) { *nsec_out = (int64_t)ts.tv_nsec; }
    return 0;
#else
    (void)clk_id;
    if (sec_out != NULL) { *sec_out = 0; }
    if (nsec_out != NULL) { *nsec_out = 0; }
    return 0;
#endif
}

static inline int32_t mb_sys_sched_yield(void) {
#if MBLAZE_PAL_POSIX
    if (sched_yield() != 0) {
        return (int32_t)errno;
    }
    return 0;
#else
    return 0;
#endif
}

static inline int32_t mb_sys_uname_copy(int8_t *sysname_out, size_t sys_cap, int8_t *release_out, size_t rel_cap) {
#if MBLAZE_PAL_POSIX
    struct utsname u;
    size_t slen;
    size_t rlen;
    if (uname(&u) != 0) {
        return (int32_t)errno;
    }
    slen = strlen(u.sysname);
    if (slen >= sys_cap) { slen = sys_cap - 1u; }
    memcpy(sysname_out, u.sysname, slen);
    sysname_out[slen] = 0;
    rlen = strlen(u.release);
    if (rlen >= rel_cap) { rlen = rel_cap - 1u; }
    memcpy(release_out, u.release, rlen);
    release_out[rlen] = 0;
    return 0;
#else
    if (sys_cap > 3u) { memcpy(sysname_out, "c99", 4u); }
    if (rel_cap > 1u) { memcpy(release_out, "0", 2u); }
    return 0;
#endif
}

static inline void mb_sys_abort(void) {
    abort();
}

#endif /* MBLAZE_SYS_PAL_H */
