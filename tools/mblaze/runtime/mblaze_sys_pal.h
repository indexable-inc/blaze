#ifndef MBLAZE_SYS_PAL_H
#define MBLAZE_SYS_PAL_H

/*
 * mblaze_sys_pal.h — Portable C99 OS Platform Abstraction Layer for blaze_sys_c99.rs.
 *
 * Backs the bootstrap `blaze-sys` PAL (mmap, munmap, mprotect, madvise, page_size,
 * monotonic clock, sched_yield, uname, abort) with real OS primitives on POSIX
 * (macOS / Linux / Fil-C) and Win32. Unsupported calls return ENOSYS.
 *
 * Pure ISO C99 (-std=c99 -Wall -Wextra -Werror -Wpedantic -Wconversion).
 */

#include "mblaze_sys_state.h"
#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include "mblaze_os_shim.h"
#include <stdio.h>
#include <fcntl.h>
#include <io.h>
#if defined(_MSC_VER)
#include <share.h>
#endif
#define MBLAZE_PAL_POSIX 0
#elif defined(__APPLE__) || defined(__linux__) || defined(__unix__)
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
#elif defined(_WIN32)
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    return (size_t)info.dwPageSize;
#else
    return (size_t)4096u;
#endif
}
#endif

static inline int32_t mb_sys_errno(void) {
    return (int32_t)errno;
}

#if defined(_WIN32)
static inline DWORD mb_pal_win_protection(uint32_t bits) {
    if ((bits & 4u) != 0u) {
        if ((bits & 2u) != 0u) { return PAGE_EXECUTE_READWRITE; }
        return (bits & 1u) != 0u ? PAGE_EXECUTE_READ : PAGE_EXECUTE;
    }
    if ((bits & 2u) != 0u) { return PAGE_READWRITE; }
    return (bits & 1u) != 0u ? PAGE_READONLY : PAGE_NOACCESS;
}

static inline int mb_pal_win_vm_error(void) {
    switch (GetLastError()) {
        case ERROR_NOT_ENOUGH_MEMORY:
        case ERROR_OUTOFMEMORY:
        case ERROR_COMMITMENT_LIMIT: return ENOMEM;
        case ERROR_ACCESS_DENIED: return EACCES;
        case ERROR_INVALID_ADDRESS:
        case ERROR_INVALID_PARAMETER: return EINVAL;
        default: return EIO;
    }
}
#endif

static inline uint8_t *mb_sys_mmap_at(uint8_t *addr, size_t len, uint32_t prot_bits,
                                      uint32_t flags_bits, int32_t fd, int64_t offset,
                                      int32_t *err_out) {
    if (len == 0u || prot_bits > 7u) {
        errno = EINVAL;
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return NULL;
    }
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
    do {
        p = mmap(addr, len, prot, flags, (int)fd, native_offset);
    } while (p == MAP_FAILED && errno == EINTR);
    /* The Rust side reserves null for errors, even on hosts mapping page zero. */
    if (p == NULL) {
        if (munmap(p, len) == 0) { errno = ENOMEM; }
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return NULL;
    }
    if (p == MAP_FAILED) {
        if (err_out != NULL) { *err_out = (int32_t)errno; }
        return NULL;
    }
    if (err_out != NULL) { *err_out = 0; }
    return (uint8_t *)p;
#elif defined(_WIN32)
    void *p = NULL;
    /* VirtualAlloc cannot replace a live mapping or map a file. */
    if ((flags_bits & ~UINT32_C(1)) != 2u || fd != -1 || offset != 0) {
        errno = 38; /* blaze_sys_c99::Errno::NoSys */
    } else {
        if (addr != NULL) {
            SYSTEM_INFO info;
            GetSystemInfo(&info);
            if ((uintptr_t)addr % info.dwAllocationGranularity != 0u ||
                len > UINTPTR_MAX - (uintptr_t)addr) { addr = NULL; }
        }
        p = VirtualAlloc(addr, len, MEM_RESERVE | MEM_COMMIT, mb_pal_win_protection(prot_bits));
        if (p == NULL && addr != NULL && GetLastError() == ERROR_INVALID_ADDRESS) {
            p = VirtualAlloc(NULL, len, MEM_RESERVE | MEM_COMMIT, mb_pal_win_protection(prot_bits));
        }
        if (p == NULL) { errno = mb_pal_win_vm_error(); }
    }
    if (err_out != NULL) { *err_out = p == NULL ? mb_sys_errno() : 0; }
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
    return mb_sys_mmap_at(NULL, len, prot_bits, flags_bits, -1, INT64_C(0), err_out);
}

static inline int32_t mb_sys_open_ro(const uint8_t *path, size_t path_len, int32_t *err_out) {
#if MBLAZE_PAL_POSIX || defined(_WIN32)
    int fd;
    int saved;
    if (path == NULL || path_len == 0u || path_len > (size_t)INT_MAX ||
        memchr(path, '\0', path_len) != NULL) {
        errno = EINVAL;
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return -1;
    }
#if MBLAZE_PAL_POSIX
    int flags = O_RDONLY;
    char *terminated = (char *)malloc(path_len + 1u);
    if (terminated == NULL) {
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return -1;
    }
    memcpy(terminated, path, path_len);
    terminated[path_len] = '\0';
#if defined(O_CLOEXEC)
    flags |= O_CLOEXEC;
#endif
    do { fd = open(terminated, flags); } while (fd < 0 && errno == EINTR);
    saved = errno;
    free(terminated);
#if !defined(O_CLOEXEC)
    if (fd >= 0) {
        int rc;
        do { rc = fcntl(fd, F_SETFD, FD_CLOEXEC); } while (rc < 0 && errno == EINTR);
        if (rc < 0) {
            saved = errno;
            (void)close(fd);
            fd = -1;
        }
    }
#endif
#else
    wchar_t *wide;
    int count = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)path,
                                    (int)path_len, NULL, 0);
    if (count <= 0 || count >= 32768) {
        errno = EINVAL;
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return -1;
    }
    wide = (wchar_t *)malloc(((size_t)count + 1u) * sizeof(*wide));
    if (wide == NULL) {
        errno = ENOMEM;
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return -1;
    }
    if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, (const char *)path,
                            (int)path_len, wide, count) != count) {
        fd = -1;
        saved = EINVAL;
    } else {
        wide[count] = L'\0';
#if defined(_MSC_VER)
        saved = _wsopen_s(&fd, wide, _O_RDONLY | _O_BINARY | _O_NOINHERIT, _SH_DENYNO, 0);
        if (saved != 0) { fd = -1; }
#else
        fd = _wopen(wide, _O_RDONLY | _O_BINARY | _O_NOINHERIT);
        saved = errno;
#endif
    }
    free(wide);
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
#if MBLAZE_PAL_POSIX || defined(_WIN32)
    if (fd < 0 || (len != 0u && buf == NULL)) {
        errno = fd < 0 ? EBADF : EINVAL;
        if (err_out != NULL) { *err_out = mb_sys_errno(); }
        return -1;
    }
    if (len > (size_t)INT_MAX) { len = (size_t)INT_MAX; }
#if MBLAZE_PAL_POSIX
    ssize_t n;
    do { n = read((int)fd, buf, len); } while (n < 0 && errno == EINTR);
#else
    int n = len == 0u ? 0 : mb_os_fd_transfer((int)fd, buf, NULL, (unsigned int)len);
#endif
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
    /* Retrying close after EINTR can close a recycled descriptor. */
#if MBLAZE_PAL_POSIX
    return (close((int)fd) == 0) ? 0 : mb_sys_errno();
#elif defined(_WIN32)
    if (fd < 0) { return EBADF; }
    return (mb_os_fd_close((int)fd) == 0) ? 0 : mb_sys_errno();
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
#elif defined(_WIN32)
    /* MEM_RELEASE frees the entire reservation. Reject partial unmaps,
     * including a prefix that ends at a protection boundary. */
    MEMORY_BASIC_INFORMATION info;
    uintptr_t start = (uintptr_t)addr;
    uintptr_t end = start;
    size_t page = mb_os_page_size();
    if (len == 0u || addr == NULL || len > UINTPTR_MAX - start) { return EINVAL; }
    for (;;) {
        if (VirtualQuery((const void *)end, &info, sizeof(info)) == 0u) {
            if (end != start && GetLastError() == ERROR_INVALID_PARAMETER) { break; }
            return mb_pal_win_vm_error();
        }
        if (info.AllocationBase != addr) { break; }
        if (info.RegionSize == 0u || info.RegionSize > UINTPTR_MAX - end) { return EINVAL; }
        end += info.RegionSize;
    }
    if (end - start < len || end - start - len >= page) { return EINVAL; }
    return VirtualFree(addr, 0, MEM_RELEASE) ? 0 : mb_pal_win_vm_error();
#else
    (void)len;
    (void)addr;
    return 38;
#endif
}

static inline int32_t mb_sys_mprotect(uint8_t *addr, size_t len, uint32_t prot_bits) {
    if (prot_bits > 7u) { return EINVAL; }
#if MBLAZE_PAL_POSIX
    int prot = PROT_NONE;
    if ((prot_bits & 1u) != 0u) { prot |= PROT_READ; }
    if ((prot_bits & 2u) != 0u) { prot |= PROT_WRITE; }
    if ((prot_bits & 4u) != 0u) { prot |= PROT_EXEC; }
    if (mprotect((void *)addr, len, prot) != 0) {
        return (int32_t)errno;
    }
    return 0;
#elif defined(_WIN32)
    DWORD old;
    if (addr == NULL || len == 0u || (uintptr_t)addr % mb_os_page_size() != 0u ||
        len > UINTPTR_MAX - (uintptr_t)addr) { return EINVAL; }
    return VirtualProtect(addr, len, mb_pal_win_protection(prot_bits), &old)
        ? 0 : mb_pal_win_vm_error();
#else
    (void)addr;
    (void)len;
    (void)prot_bits;
    return 38;
#endif
}

static inline int32_t mb_sys_madvise(uint8_t *addr, size_t len, uint32_t advice_code) {
#if MBLAZE_PAL_POSIX && defined(MADV_NORMAL) && defined(MADV_DONTNEED) && \
    (defined(__USE_MISC) || (!defined(__GLIBC__) && (defined(__APPLE__) || \
     defined(_DEFAULT_SOURCE) || defined(_GNU_SOURCE) || defined(_BSD_SOURCE))))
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
        case 0u: break;
        default: return ENOTSUP;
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
        case 0u: break;
        default: return ENOTSUP;
    }
    rc = posix_madvise((void *)addr, len, adv);
    return (rc != 0) ? (int32_t)rc : 0;
#else
    (void)addr;
    (void)len;
    return advice_code == 0u ? 0 : 38;
#endif
}

static inline int32_t mb_sys_clock_gettime(uint32_t clk_id, int64_t *sec_out, int64_t *nsec_out) {
    if (clk_id > 1u) { return EINVAL; }
#if MBLAZE_PAL_POSIX && defined(CLOCK_MONOTONIC) && defined(CLOCK_REALTIME)
    struct timespec ts;
    clockid_t cid = (clk_id == 0u) ? CLOCK_MONOTONIC : CLOCK_REALTIME;
    if (clock_gettime(cid, &ts) != 0) {
        return (int32_t)errno;
    }
    if (sec_out != NULL) { *sec_out = (int64_t)ts.tv_sec; }
    if (nsec_out != NULL) { *nsec_out = (int64_t)ts.tv_nsec; }
    return 0;
#elif defined(_WIN32)
    uint64_t ns;
    if (clk_id == 0u) {
        LARGE_INTEGER freq, ticks;
        if (!QueryPerformanceFrequency(&freq) || freq.QuadPart <= 0 ||
            !QueryPerformanceCounter(&ticks) || ticks.QuadPart < 0) { return EIO; }
        ns = mb_os_ticks_ns((uint64_t)ticks.QuadPart, (uint64_t)freq.QuadPart);
    } else {
        FILETIME ft;
        GetSystemTimeAsFileTime(&ft);
        ns = mb_os_filetime_ns(((uint64_t)ft.dwHighDateTime << 32u) | (uint64_t)ft.dwLowDateTime);
    }
    if (sec_out != NULL) { *sec_out = (int64_t)(ns / UINT64_C(1000000000)); }
    if (nsec_out != NULL) { *nsec_out = (int64_t)(ns % UINT64_C(1000000000)); }
    return 0;
#else
    (void)sec_out;
    (void)nsec_out;
    return 38;
#endif
}

static inline uint64_t mb_sys_monotonic_ns_pal(void) {
    int64_t sec;
    int64_t nsec;
    if (mb_sys_clock_gettime(0u, &sec, &nsec) != 0 || sec < 0 || nsec < 0) {
        return UINT64_C(0);
    }
    return mb_os_ns((uint64_t)sec, (uint64_t)nsec);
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
    MbSysFutexTime deadline;
    const void *timeout = NULL;
    if (word == NULL || ((uintptr_t)word & 3u) != 0u || bitset == 0u ||
        (sec == NULL) != (nsec == NULL)) { return EINVAL; }
    if (sec != NULL && nsec != NULL) {
        if (*sec < 0 || *nsec < 0 || *nsec >= INT64_C(1000000000)) { return EINVAL; }
        deadline.seconds = (MbSysFutexSec)*sec;
        deadline.nanoseconds = (MbSysFutexSec)*nsec;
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
    if (word == NULL || ((uintptr_t)word & 3u) != 0u) { return EINVAL; }
    if (most > (uint32_t)INT_MAX) { most = (uint32_t)INT_MAX; }
    if (most == 0u) {
        if (count_out != NULL) { *count_out = 0u; }
        return 0;
    }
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
#elif defined(_WIN32)
    (void)SwitchToThread();
    return 0;
#else
    return 38;
#endif
}

static inline int32_t mb_sys_uname_copy(int8_t *sysname_out, size_t sys_cap, int8_t *release_out, size_t rel_cap) {
#if MBLAZE_PAL_POSIX || defined(_WIN32)
    const char *sysname;
    const char *release;
#if MBLAZE_PAL_POSIX
    struct utsname u;
    if (uname(&u) != 0) {
        return (int32_t)errno;
    }
    sysname = u.sysname;
    release = u.release;
#else
    /* GetVersionEx can report a compatibility version depending on the
     * application's manifest. Query the running kernel's version instead. */
    typedef LONG (WINAPI *MbPalVersionFn)(OSVERSIONINFOW *);
    HMODULE module = GetModuleHandleW(L"ntdll.dll");
    FARPROC proc;
    MbPalVersionFn version;
    OSVERSIONINFOW info;
    char text[36];
    int written;
    if (module == NULL) { return 38; }
    proc = GetProcAddress(module, "RtlGetVersion");
    if (proc == NULL || sizeof(proc) != sizeof(version)) { return 38; }
    memcpy(&version, &proc, sizeof(version));
    memset(&info, 0, sizeof(info));
    info.dwOSVersionInfoSize = (DWORD)sizeof(info);
    if (version(&info) != 0) { return EIO; }
    written = snprintf(text, sizeof(text), "%lu.%lu.%lu", (unsigned long)info.dwMajorVersion,
                       (unsigned long)info.dwMinorVersion, (unsigned long)info.dwBuildNumber);
    if (written < 0 || (size_t)written >= sizeof(text)) { return EIO; }
    sysname = "Windows_NT";
    release = text;
#endif
    if (sysname_out != NULL && sys_cap != 0u) {
        size_t slen = strlen(sysname);
        if (slen >= sys_cap) { slen = sys_cap - 1u; }
        memcpy(sysname_out, sysname, slen);
        sysname_out[slen] = 0;
    }
    if (release_out != NULL && rel_cap != 0u) {
        size_t rlen = strlen(release);
        if (rlen >= rel_cap) { rlen = rel_cap - 1u; }
        memcpy(release_out, release, rlen);
        release_out[rlen] = 0;
    }
    return 0;
#else
    (void)sysname_out;
    (void)sys_cap;
    (void)release_out;
    (void)rel_cap;
    return 38;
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
