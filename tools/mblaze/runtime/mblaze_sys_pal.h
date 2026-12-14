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

#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__APPLE__) || defined(__linux__) || defined(__unix__)
#include <fcntl.h>
#include <sched.h>
#include <sys/mman.h>
#include <sys/types.h>
#include <sys/utsname.h>
#include <time.h>
#include <unistd.h>
#define MBLAZE_PAL_POSIX 1
#else
#define MBLAZE_PAL_POSIX 0
#endif

#if defined(__linux__)
/* The kernel UAPI exposes anonymous mmap flags even in glibc's C99 namespace. */
#if !defined(MAP_ANON) && !defined(MAP_ANONYMOUS)
#include <asm/mman.h>
#endif
#include <linux/futex.h>
#include <sys/syscall.h>
#if defined(SYS_futex)
/* libc exports syscall on Linux even when its extension prototype is hidden. */
extern long syscall(long number, ...);
#endif
#elif defined(__APPLE__)
#include <mach/mach_time.h>
#endif

#ifndef MBLAZE_SYS_BRIDGE_H
static inline size_t mb_sys_page_size(void) {
#if MBLAZE_PAL_POSIX && defined(_SC_PAGESIZE)
    long p = sysconf(_SC_PAGESIZE);
    return (p > 0) ? (size_t)p : (size_t)4096u;
#else
    return (size_t)4096u;
#endif
}
#endif

static inline int32_t mb_sys_errno(void) {
    return (int32_t)errno;
}

static inline uint8_t *mb_sys_mmap_at(uint8_t *addr, size_t len, uint32_t prot_bits,
                                      uint32_t flags_bits, int32_t fd, int64_t offset,
                                      int32_t *err_out) {
#if MBLAZE_PAL_POSIX
    int prot = PROT_NONE;
    int flags = MAP_PRIVATE;
    off_t native_offset = (off_t)offset;
    void *p;
    if ((int64_t)native_offset != offset) {
        errno = EOVERFLOW;
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return NULL;
    }
    if ((prot_bits & 1u) != 0u) { prot |= PROT_READ; }
    if ((prot_bits & 2u) != 0u) { prot |= PROT_WRITE; }
    if ((prot_bits & 4u) != 0u) { prot |= PROT_EXEC; }
#if defined(MAP_ANON)
    if ((flags_bits & 2u) != 0u) { flags |= MAP_ANON; }
#elif defined(MAP_ANONYMOUS)
    if ((flags_bits & 2u) != 0u) { flags |= MAP_ANONYMOUS; }
#endif
#if defined(MAP_FIXED)
    if ((flags_bits & 4u) != 0u) { flags |= MAP_FIXED; }
#endif
#if defined(MAP_NORESERVE)
    if ((flags_bits & 8u) != 0u) { flags |= MAP_NORESERVE; }
#endif
#if defined(MAP_HUGETLB)
    if ((flags_bits & 16u) != 0u) { flags |= MAP_HUGETLB; }
#endif
#if defined(MAP_HUGE_2MB)
    if ((flags_bits & 32u) != 0u) { flags |= MAP_HUGE_2MB; }
#endif
    {
        uint32_t supported = UINT32_C(1);
#if defined(MAP_ANON) || defined(MAP_ANONYMOUS)
        supported |= UINT32_C(2);
#endif
#if defined(MAP_FIXED)
        supported |= UINT32_C(4);
#endif
#if defined(MAP_NORESERVE)
        supported |= UINT32_C(8);
#endif
#if defined(MAP_HUGETLB)
        supported |= UINT32_C(16);
#endif
#if defined(MAP_HUGE_2MB)
        supported |= UINT32_C(32);
#endif
        if ((flags_bits & ~supported) != 0u) {
            errno = ENOTSUP;
            if (err_out != NULL) { *err_out = mb_sys_errno(); }
            return NULL;
        }
    }
    p = mmap(addr, len, prot, flags, (int)fd, native_offset);
    if (p == MAP_FAILED) {
        if (err_out != NULL) { *err_out = (int32_t)errno; }
        return NULL;
    }
    if (err_out != NULL) { *err_out = 0; }
    return (uint8_t *)p;
#else
    (void)addr;
    (void)len;
    (void)prot_bits;
    (void)flags_bits;
    (void)fd;
    (void)offset;
    if (err_out != NULL) { *err_out = 38; }
    return NULL;
#endif
}

static inline uint8_t *mb_sys_mmap(size_t len, uint32_t prot_bits, uint32_t flags_bits, int32_t *err_out) {
#if MBLAZE_PAL_POSIX
    return mb_sys_mmap_at(NULL, len, prot_bits, flags_bits, -1, INT64_C(0), err_out);
#else
    (void)prot_bits;
    (void)flags_bits;
    uint8_t *p = (uint8_t *)calloc(1u, len > 0u ? len : 1u);
    if (err_out != NULL) { *err_out = (p != NULL) ? 0 : 12; }
    return p;
#endif
}

static inline int32_t mb_sys_open_ro(const uint8_t *path, size_t path_len, int32_t *err_out) {
#if MBLAZE_PAL_POSIX
    char *terminated;
    int fd;
    int saved;
    int flags = O_RDONLY;
    if (path == NULL || path_len == 0u || path_len == SIZE_MAX ||
        memchr(path, '\0', path_len) != NULL) {
        errno = EINVAL;
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return -1;
    }
    terminated = (char *)malloc(path_len + 1u);
    if (terminated == NULL) {
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return -1;
    }
    memcpy(terminated, path, path_len);
    terminated[path_len] = '\0';
#if defined(O_CLOEXEC)
    flags |= O_CLOEXEC;
#endif
    fd = open(terminated, flags);
    saved = errno;
    free(terminated);
#if !defined(O_CLOEXEC)
    if (fd >= 0 && fcntl(fd, F_SETFD, FD_CLOEXEC) == -1) {
        saved = errno;
        (void)close(fd);
        fd = -1;
    }
#endif
    errno = saved;
    if (err_out != NULL) { *err_out = (fd < 0) ? (int32_t)saved : 0; }
    return (int32_t)fd;
#else
    (void)path;
    (void)path_len;
    if (err_out != NULL) { *err_out = 38; }
    return -1;
#endif
}

static inline ptrdiff_t mb_sys_read_fd(int32_t fd, uint8_t *buf, size_t len, int32_t *err_out) {
#if MBLAZE_PAL_POSIX
    ssize_t n = read((int)fd, buf, len > (size_t)PTRDIFF_MAX ? (size_t)PTRDIFF_MAX : len);
    if (err_out != NULL) { *err_out = (n < 0) ? mb_sys_errno() : 0; }
    return (ptrdiff_t)n;
#else
    (void)fd;
    (void)buf;
    (void)len;
    if (err_out != NULL) { *err_out = 38; }
    return -1;
#endif
}

static inline int32_t mb_sys_close_fd(int32_t fd) {
#if MBLAZE_PAL_POSIX
    return (close((int)fd) == 0) ? 0 : mb_sys_errno();
#else
    (void)fd;
    return 38;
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
#if MBLAZE_PAL_POSIX && defined(MADV_NORMAL) && defined(MADV_DONTNEED) && \
    (defined(__APPLE__) || defined(__USE_MISC) || defined(_DEFAULT_SOURCE) || \
     defined(_GNU_SOURCE) || defined(_BSD_SOURCE))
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
#elif MBLAZE_PAL_POSIX && defined(POSIX_MADV_NORMAL) && defined(POSIX_MADV_DONTNEED) && \
    (defined(__APPLE__) || defined(__USE_XOPEN2K) || \
     (defined(_POSIX_C_SOURCE) && (_POSIX_C_SOURCE >= 200112L)))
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
#if MBLAZE_PAL_POSIX && defined(CLOCK_MONOTONIC) && defined(CLOCK_REALTIME)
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

static inline uint64_t mb_sys_monotonic_ns_pal(void) {
    int64_t sec;
    int64_t nsec;
    if (mb_sys_clock_gettime(0u, &sec, &nsec) != 0 || sec < 0 || nsec < 0) {
        return UINT64_C(0);
    }
    if ((uint64_t)sec > (UINT64_MAX - (uint64_t)nsec) / UINT64_C(1000000000)) {
        return UINT64_MAX;
    }
    return (uint64_t)sec * UINT64_C(1000000000) + (uint64_t)nsec;
}

#if defined(__APPLE__)
static inline int32_t mb_sys_mach_timebase(uint32_t *numer_out, uint32_t *denom_out) {
    mach_timebase_info_data_t info;
    if (mach_timebase_info(&info) != KERN_SUCCESS || info.denom == 0u) {
        return (int32_t)EIO;
    }
    if (numer_out != NULL) { *numer_out = info.numer; }
    if (denom_out != NULL) { *denom_out = info.denom; }
    return 0;
}
#else
static inline int32_t mb_sys_mach_timebase(uint32_t *numer_out, uint32_t *denom_out) {
    if (numer_out != NULL) { *numer_out = 1u; }
    if (denom_out != NULL) { *denom_out = 1u; }
    return 0;
}
#endif

#if defined(__linux__)
static inline int32_t mb_sys_futex_wait_bitset(const uint32_t *word, uint32_t expected,
                                               const int64_t *sec, const int64_t *nsec,
                                               uint32_t bitset) {
#if defined(SYS_futex) && defined(FUTEX_WAIT_BITSET_PRIVATE)
    /* SYS_futex uses the kernel's native-long timespec, independent of libc's time_t. */
    struct { long seconds; long nanoseconds; } deadline;
    const void *timeout = NULL;
    if (sec != NULL && nsec != NULL) {
        deadline.seconds = (long)*sec;
        deadline.nanoseconds = (long)*nsec;
        if ((int64_t)deadline.seconds != *sec || (int64_t)deadline.nanoseconds != *nsec) {
            return (int32_t)EOVERFLOW;
        }
        timeout = &deadline;
    }
    return (syscall(SYS_futex, word, FUTEX_WAIT_BITSET_PRIVATE, expected,
                    timeout, (void *)NULL, bitset) == 0L) ? 0 : mb_sys_errno();
#else
    (void)word;
    (void)expected;
    (void)sec;
    (void)nsec;
    (void)bitset;
    return (int32_t)ENOSYS;
#endif
}

static inline int32_t mb_sys_futex_wake(const uint32_t *word, uint32_t most, uint32_t *count_out) {
#if defined(SYS_futex) && defined(FUTEX_WAKE_PRIVATE)
    long rc = syscall(SYS_futex, word, FUTEX_WAKE_PRIVATE, most, (void *)NULL,
                      (void *)NULL, 0u);
    if (rc < 0L) { return mb_sys_errno(); }
    if (count_out != NULL) { *count_out = (uint32_t)rc; }
    return 0;
#else
    (void)word;
    (void)most;
    (void)count_out;
    return (int32_t)ENOSYS;
#endif
}
#endif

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
    if (sysname_out != NULL && sys_cap != 0u) {
        slen = strlen(u.sysname);
        if (slen >= sys_cap) { slen = sys_cap - 1u; }
        memcpy(sysname_out, u.sysname, slen);
        sysname_out[slen] = 0;
    }
    if (release_out != NULL && rel_cap != 0u) {
        rlen = strlen(u.release);
        if (rlen >= rel_cap) { rlen = rel_cap - 1u; }
        memcpy(release_out, u.release, rlen);
        release_out[rlen] = 0;
    }
    return 0;
#else
    if (sysname_out != NULL && sys_cap > 3u) { memcpy(sysname_out, "c99", 4u); }
    if (release_out != NULL && rel_cap > 1u) { memcpy(release_out, "0", 2u); }
    return 0;
#endif
}

static inline void mb_sys_abort(void) {
    abort();
}

#if defined(_WIN32)
/* Windows thread and performance-counter calls live in the linked bridge. */
#include "mblaze_sys_bridge.h"
#endif

#endif /* MBLAZE_SYS_PAL_H */
