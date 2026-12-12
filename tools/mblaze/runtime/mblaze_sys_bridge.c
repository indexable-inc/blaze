/*
 * mblaze_sys_bridge.c — Clean zero-inline-asm ISO C99 OS/syscall bridge
 * implementation for mblaze Stage-0/Stage-1 bootstrap.
 *
 * Strictly ISO C99 clean under:
 *   -std=c99 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -Wpedantic
 *   -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes
 *   -fsanitize=address,undefined
 *
 * Zero inline asm, zero ULL/LL literals (uses UINT64_C / INT64_C throughout),
 * zero libSystem/libc symbol collisions (all exported symbols are mb_sys_*).
 */

#if !defined(_WIN32)
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif
#endif

#include "mblaze_sys_bridge.h"

#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(_WIN32)
#define MB_SYS_OS_WINDOWS 1
#define MB_SYS_OS_POSIX 0
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <bcrypt.h>
#include <direct.h>
#include <fcntl.h>
#include <io.h>
#include <psapi.h>
#include <sys/stat.h>
#if defined(_MSC_VER)
#pragma comment(lib, "Synchronization.lib")
#pragma comment(lib, "Bcrypt.lib")
#pragma comment(lib, "Psapi.lib")
#endif
#elif defined(__unix__) || defined(__APPLE__) || defined(__linux__) || defined(_POSIX_VERSION)
#define MB_SYS_OS_WINDOWS 0
#define MB_SYS_OS_POSIX 1
#include <dirent.h>
#include <fcntl.h>
#include <sched.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <AvailabilityMacros.h>
#include <libproc.h>
#include <sys/random.h>
#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && \
    defined(MAC_OS_VERSION_14_4) && \
    defined(__MAC_OS_X_VERSION_MIN_REQUIRED) && \
    (__MAC_OS_X_VERSION_MIN_REQUIRED >= 140400)
#include <os/os_sync_wait_on_address.h>
#define MB_SYS_HAVE_DARWIN_SYNC_WAIT 1
#else
#define MB_SYS_HAVE_DARWIN_SYNC_WAIT 0
#endif
#elif defined(__linux__)
#include <sys/syscall.h>
#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS)
#include <linux/futex.h>
#if defined(SYS_futex) && defined(FUTEX_WAIT_PRIVATE) && defined(FUTEX_WAKE_PRIVATE)
#define MB_SYS_HAVE_LINUX_FUTEX 1
#endif
#endif
#endif
#else
#define MB_SYS_OS_WINDOWS 0
#define MB_SYS_OS_POSIX 0
#endif

#ifndef MB_SYS_HAVE_DARWIN_SYNC_WAIT
#define MB_SYS_HAVE_DARWIN_SYNC_WAIT 0
#endif
#ifndef MB_SYS_HAVE_LINUX_FUTEX
#define MB_SYS_HAVE_LINUX_FUTEX 0
#endif

#if MB_SYS_OS_POSIX
#if defined(MAP_ANONYMOUS)
#define MB_SYS_MAP_ANON MAP_ANONYMOUS
#elif defined(MAP_ANON)
#define MB_SYS_MAP_ANON MAP_ANON
#endif
#endif

#define MB_SYS_NS_PER_SEC UINT64_C(1000000000)

/* -------------------------------------------------------------------------
 * Error helpers
 * ------------------------------------------------------------------------- */

static void mb_sys_set_err(MbSysErr *err_out, MbSysErr code) {
    if (err_out != NULL) {
        *err_out = code;
    }
}

static MbSysErr mb_sys_errno_to_err(int e) {
    switch (e) {
        case 0:          return MB_SYS_OK;
        case EINVAL:     return MB_SYS_ERR_INVALID;
        case ENOENT:     return MB_SYS_ERR_NOT_FOUND;
        case EACCES:
        case EPERM:      return MB_SYS_ERR_PERMISSION;
        case EEXIST:     return MB_SYS_ERR_ALREADY_EXISTS;
        case EISDIR:     return MB_SYS_ERR_IS_DIR;
        case ENOTDIR:    return MB_SYS_ERR_NOT_DIR;
        case ENOMEM:     return MB_SYS_ERR_NO_MEM;
        case EAGAIN:
#if defined(EWOULDBLOCK) && (EWOULDBLOCK != EAGAIN)
        case EWOULDBLOCK:
#endif
                         return MB_SYS_ERR_AGAIN;
        case ETIMEDOUT:  return MB_SYS_ERR_TIMED_OUT;
        case EINTR:      return MB_SYS_ERR_INTERRUPTED;
        case EBADF:      return MB_SYS_ERR_BAD_FD;
        case ERANGE:     return MB_SYS_ERR_RANGE;
        case ENOTEMPTY:  return MB_SYS_ERR_NOT_EMPTY;
        case EXDEV:      return MB_SYS_ERR_CROSS_DEV;
        case ENOSPC:     return MB_SYS_ERR_NO_SPACE;
        case ENOSYS:     return MB_SYS_ERR_UNSUPPORTED;
        default:         return MB_SYS_ERR_IO;
    }
}

#if MB_SYS_OS_WINDOWS
static MbSysErr mb_sys_winerr_to_err(DWORD e) {
    switch (e) {
        case ERROR_SUCCESS:             return MB_SYS_OK;
        case ERROR_INVALID_PARAMETER:
        case ERROR_INVALID_NAME:        return MB_SYS_ERR_INVALID;
        case ERROR_FILE_NOT_FOUND:
        case ERROR_PATH_NOT_FOUND:      return MB_SYS_ERR_NOT_FOUND;
        case ERROR_ACCESS_DENIED:
        case ERROR_SHARING_VIOLATION:   return MB_SYS_ERR_PERMISSION;
        case ERROR_ALREADY_EXISTS:
        case ERROR_FILE_EXISTS:         return MB_SYS_ERR_ALREADY_EXISTS;
        case ERROR_DIRECTORY:           return MB_SYS_ERR_NOT_DIR;
        case ERROR_NOT_ENOUGH_MEMORY:
        case ERROR_OUTOFMEMORY:         return MB_SYS_ERR_NO_MEM;
        case ERROR_INVALID_HANDLE:      return MB_SYS_ERR_BAD_FD;
        case ERROR_TIMEOUT:
        case WAIT_TIMEOUT:              return MB_SYS_ERR_TIMED_OUT;
        case ERROR_DIR_NOT_EMPTY:       return MB_SYS_ERR_NOT_EMPTY;
        case ERROR_NOT_SAME_DEVICE:     return MB_SYS_ERR_CROSS_DEV;
        case ERROR_DISK_FULL:
        case ERROR_HANDLE_DISK_FULL:    return MB_SYS_ERR_NO_SPACE;
        case ERROR_ARITHMETIC_OVERFLOW:
        case ERROR_INSUFFICIENT_BUFFER: return MB_SYS_ERR_RANGE;
        default:                        return MB_SYS_ERR_IO;
    }
}
#endif

const char *mb_sys_err_str(MbSysErr err) {
    switch (err) {
        case MB_SYS_OK:                 return "ok";
        case MB_SYS_ERR_INVALID:        return "invalid argument";
        case MB_SYS_ERR_NOT_FOUND:      return "not found";
        case MB_SYS_ERR_PERMISSION:     return "permission denied";
        case MB_SYS_ERR_ALREADY_EXISTS: return "already exists";
        case MB_SYS_ERR_IS_DIR:         return "is a directory";
        case MB_SYS_ERR_NOT_DIR:        return "not a directory";
        case MB_SYS_ERR_NO_MEM:         return "out of memory";
        case MB_SYS_ERR_IO:             return "io error";
        case MB_SYS_ERR_AGAIN:          return "try again";
        case MB_SYS_ERR_TIMED_OUT:      return "timed out";
        case MB_SYS_ERR_INTERRUPTED:    return "interrupted";
        case MB_SYS_ERR_BAD_FD:         return "bad file descriptor";
        case MB_SYS_ERR_RANGE:          return "value out of range";
        case MB_SYS_ERR_NOT_EMPTY:      return "directory not empty";
        case MB_SYS_ERR_CROSS_DEV:      return "cross-device link";
        case MB_SYS_ERR_NO_SPACE:       return "no space left on device";
        case MB_SYS_ERR_UNSUPPORTED:    return "unsupported on host";
        default:                        return "unknown sys error";
    }
}

/* -------------------------------------------------------------------------
 * 1. Virtual memory (blaze-mem / blaze-sys::posix::io::mem)
 * ------------------------------------------------------------------------- */

static bool mb_sys_is_pow2_size(size_t n) {
    return n != 0u && (n & (n - 1u)) == 0u;
}

static size_t mb_sys_load_size_relaxed(const size_t *p) {
#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && \
    (defined(__GNUC__) || defined(__clang__)) && \
    defined(__ATOMIC_RELAXED)
    return __atomic_load_n(p, __ATOMIC_RELAXED);
#else
    return *p;
#endif
}

static void mb_sys_store_size_relaxed(size_t *p, size_t v) {
#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && \
    (defined(__GNUC__) || defined(__clang__)) && \
    defined(__ATOMIC_RELAXED)
    __atomic_store_n(p, v, __ATOMIC_RELAXED);
#else
    *p = v;
#endif
}

size_t mb_sys_page_size(void) {
    static size_t cached_page = 0u;
    size_t detected = mb_sys_load_size_relaxed(&cached_page);

    if (detected != 0u) {
        return detected;
    }

#if MB_SYS_OS_POSIX
    {
        long ps = sysconf(_SC_PAGESIZE);
        if (ps > 0L) {
            detected = (size_t)ps;
        }
    }
#elif MB_SYS_OS_WINDOWS
    {
        SYSTEM_INFO si;
        GetSystemInfo(&si);
        if (si.dwPageSize > 0u) {
            detected = (size_t)si.dwPageSize;
        }
    }
#endif

    if (!mb_sys_is_pow2_size(detected)) {
        detected = 4096u;
    }
    mb_sys_store_size_relaxed(&cached_page, detected);
    return detected;
}

void *mb_sys_vm_reserve(size_t bytes, MbSysErr *err_out) {
    if (bytes == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return NULL;
    }
#if MB_SYS_OS_POSIX
#if defined(MB_SYS_MAP_ANON)
    {
        int flags = MAP_PRIVATE | MB_SYS_MAP_ANON;
        void *addr;
#if defined(MAP_NORESERVE)
        flags |= MAP_NORESERVE;
#endif
        errno = 0;
        addr = mmap(NULL, bytes, PROT_NONE, flags, -1, (off_t)0);
        if (addr == MAP_FAILED) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return NULL;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return addr;
    }
#else
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return NULL;
#endif
#elif MB_SYS_OS_WINDOWS
    {
        void *addr = VirtualAlloc(NULL, bytes, MEM_RESERVE, PAGE_NOACCESS);
        if (addr == NULL) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return NULL;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return addr;
    }
#else
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return NULL;
#endif
}

bool mb_sys_vm_commit(void *ptr, size_t bytes, MbSysErr *err_out) {
    if (ptr == NULL || bytes == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (mprotect(ptr, bytes, PROT_READ | PROT_WRITE) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    {
        void *got = VirtualAlloc(ptr, bytes, MEM_COMMIT, PAGE_READWRITE);
        if (got == NULL) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return false;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    (void)ptr;
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_vm_decommit(void *ptr, size_t bytes, MbSysErr *err_out) {
    if (ptr == NULL || bytes == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
#if defined(__linux__) && defined(MADV_DONTNEED)
    /* Drop backing physical pages (reads zeros on next commit) and unprotect. */
    errno = 0;
    if (madvise(ptr, bytes, MADV_DONTNEED) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    errno = 0;
    if (mprotect(ptr, bytes, PROT_NONE) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif defined(MB_SYS_MAP_ANON)
    /* Atomically replace range with fresh zero-on-demand PROT_NONE anonymous pages. */
    {
        int flags = MAP_FIXED | MAP_PRIVATE | MB_SYS_MAP_ANON;
        void *got;
#if defined(MAP_NORESERVE)
        flags |= MAP_NORESERVE;
#endif
        errno = 0;
        got = mmap(ptr, bytes, PROT_NONE, flags, -1, (off_t)0);
        if (got == MAP_FAILED) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    (void)ptr;
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
#elif MB_SYS_OS_WINDOWS
    if (!VirtualFree(ptr, bytes, MEM_DECOMMIT)) {
        mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#else
    (void)ptr;
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_vm_protect_none(void *ptr, size_t bytes, MbSysErr *err_out) {
    if (ptr == NULL || bytes == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (mprotect(ptr, bytes, PROT_NONE) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    {
        DWORD old_prot = 0u;
        if (!VirtualProtect(ptr, bytes, PAGE_NOACCESS, &old_prot)) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return false;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    (void)ptr;
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_vm_protect_rw(void *ptr, size_t bytes, MbSysErr *err_out) {
    if (ptr == NULL || bytes == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (mprotect(ptr, bytes, PROT_READ | PROT_WRITE) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    {
        DWORD old_prot = 0u;
        if (!VirtualProtect(ptr, bytes, PAGE_READWRITE, &old_prot)) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return false;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    (void)ptr;
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_vm_release(void *ptr, size_t bytes, MbSysErr *err_out) {
    if (ptr == NULL || bytes == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (munmap(ptr, bytes) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    (void)bytes;
    if (!VirtualFree(ptr, 0u, MEM_RELEASE)) {
        mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#else
    (void)ptr;
    (void)bytes;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

/* -------------------------------------------------------------------------
 * 2. Synchronization & futex/ulock (blaze-lock / blaze-spin)
 * ------------------------------------------------------------------------- */

static uint32_t mb_sys_load_u32_acq(uint32_t *addr) {
#if !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && \
    (defined(__GNUC__) || defined(__clang__)) && \
    defined(__ATOMIC_ACQUIRE)
    return __atomic_load_n(addr, __ATOMIC_ACQUIRE);
#elif !defined(MBLAZE_SINGLE_THREAD_ATOMICS) && MB_SYS_OS_WINDOWS
    return (uint32_t)InterlockedCompareExchange((volatile LONG *)addr, (LONG)0, (LONG)0);
#else
    return *addr;
#endif
}

static bool mb_sys_addr_aligned_u32(const uint32_t *addr) {
    return addr != NULL && (((uintptr_t)addr) & (uintptr_t)3u) == (uintptr_t)0u;
}

void mb_sys_cpu_pause(void) {
#if MB_SYS_OS_WINDOWS
    YieldProcessor();
#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))
    __builtin_ia32_pause();
#elif defined(__clang__) && (defined(__aarch64__) || defined(__arm64__))
    __builtin_arm_yield();
#elif (defined(__GNUC__) || defined(__clang__)) && defined(__ATOMIC_SEQ_CST)
    __atomic_signal_fence(__ATOMIC_SEQ_CST);
#else
    volatile uint32_t pause_sink = 0u;
    (void)pause_sink;
#endif
}

void mb_sys_thread_yield(void) {
#if defined(MBLAZE_SINGLE_THREAD_ATOMICS)
    mb_sys_cpu_pause();
#elif MB_SYS_OS_POSIX
    (void)sched_yield();
#elif MB_SYS_OS_WINDOWS
    (void)SwitchToThread();
#else
    mb_sys_cpu_pause();
#endif
}

MbSysWaitResult mb_sys_wait_u32(uint32_t *addr, uint32_t expected, uint64_t timeout_ns) {
    if (!mb_sys_addr_aligned_u32(addr)) {
        return MB_SYS_WAIT_INVALID;
    }

    /* Fast path: return immediately on value mismatch across all backends. */
    if (mb_sys_load_u32_acq(addr) != expected) {
        return MB_SYS_WAIT_MISMATCH;
    }

    if (timeout_ns == UINT64_C(0)) {
        return MB_SYS_WAIT_TIMED_OUT;
    }

#if defined(MBLAZE_SINGLE_THREAD_ATOMICS)
    /* Single-threaded deterministic mode: no peer thread can mutate *addr. */
    mb_sys_cpu_pause();
    return MB_SYS_WAIT_TIMED_OUT;
#elif MB_SYS_HAVE_DARWIN_SYNC_WAIT
    if (timeout_ns == MB_SYS_WAIT_INFINITE) {
        for (;;) {
            int rc;
            errno = 0;
            rc = os_sync_wait_on_address(
                (void *)addr,
                (uint64_t)expected,
                sizeof(uint32_t),
                OS_SYNC_WAIT_ON_ADDRESS_NONE
            );
            if (rc >= 0) {
                return MB_SYS_WAIT_WOKEN;
            }
            if (errno == EINTR || errno == ENOMEM || errno == EFAULT) {
                if (mb_sys_load_u32_acq(addr) != expected) {
                    return MB_SYS_WAIT_WOKEN;
                }
                continue;
            }
            return MB_SYS_WAIT_INVALID;
        }
    } else {
        uint64_t start_ns = mb_sys_mono_ns();
        uint64_t deadline_ns = (timeout_ns > UINT64_MAX - start_ns)
            ? UINT64_MAX
            : (start_ns + timeout_ns);
        for (;;) {
            uint64_t now_ns = mb_sys_mono_ns();
            uint64_t rem_ns;
            int rc;
            if (now_ns >= deadline_ns) {
                return (mb_sys_load_u32_acq(addr) != expected)
                    ? MB_SYS_WAIT_WOKEN
                    : MB_SYS_WAIT_TIMED_OUT;
            }
            rem_ns = deadline_ns - now_ns;
            errno = 0;
            rc = os_sync_wait_on_address_with_timeout(
                (void *)addr,
                (uint64_t)expected,
                sizeof(uint32_t),
                OS_SYNC_WAIT_ON_ADDRESS_NONE,
                OS_CLOCK_MACH_ABSOLUTE_TIME,
                rem_ns
            );
            if (rc >= 0) {
                return MB_SYS_WAIT_WOKEN;
            }
            if (errno == ETIMEDOUT) {
                return MB_SYS_WAIT_TIMED_OUT;
            }
            if (errno == EINTR || errno == ENOMEM || errno == EFAULT) {
                if (mb_sys_load_u32_acq(addr) != expected) {
                    return MB_SYS_WAIT_WOKEN;
                }
                continue;
            }
            return MB_SYS_WAIT_INVALID;
        }
    }
#elif MB_SYS_HAVE_LINUX_FUTEX
    if (timeout_ns == MB_SYS_WAIT_INFINITE) {
        for (;;) {
            long rc;
            errno = 0;
            rc = syscall(SYS_futex, addr, FUTEX_WAIT_PRIVATE, expected, NULL, NULL, 0);
            if (rc == 0L) {
                return MB_SYS_WAIT_WOKEN;
            }
            if (errno == EAGAIN) {
                return MB_SYS_WAIT_MISMATCH;
            }
            if (errno == EINTR) {
                if (mb_sys_load_u32_acq(addr) != expected) {
                    return MB_SYS_WAIT_WOKEN;
                }
                continue;
            }
            return MB_SYS_WAIT_INVALID;
        }
    } else {
        uint64_t start_ns = mb_sys_mono_ns();
        uint64_t deadline_ns = (timeout_ns > UINT64_MAX - start_ns)
            ? UINT64_MAX
            : (start_ns + timeout_ns);
        for (;;) {
            uint64_t now_ns = mb_sys_mono_ns();
            uint64_t rem_ns;
            struct timespec ts;
            long rc;
            if (now_ns >= deadline_ns) {
                return (mb_sys_load_u32_acq(addr) != expected)
                    ? MB_SYS_WAIT_WOKEN
                    : MB_SYS_WAIT_TIMED_OUT;
            }
            rem_ns = deadline_ns - now_ns;
            {
                uint64_t secs = rem_ns / MB_SYS_NS_PER_SEC;
                ts.tv_sec = (secs > (uint64_t)INT_MAX) ? (time_t)INT_MAX : (time_t)secs;
                ts.tv_nsec = (long)(rem_ns % MB_SYS_NS_PER_SEC);
            }
            errno = 0;
            rc = syscall(SYS_futex, addr, FUTEX_WAIT_PRIVATE, expected, &ts, NULL, 0);
            if (rc == 0L) {
                return MB_SYS_WAIT_WOKEN;
            }
            if (errno == EAGAIN) {
                return MB_SYS_WAIT_MISMATCH;
            }
            if (errno == ETIMEDOUT) {
                return MB_SYS_WAIT_TIMED_OUT;
            }
            if (errno == EINTR) {
                if (mb_sys_load_u32_acq(addr) != expected) {
                    return MB_SYS_WAIT_WOKEN;
                }
                continue;
            }
            return MB_SYS_WAIT_INVALID;
        }
    }
#elif MB_SYS_OS_WINDOWS
    {
        uint32_t cmp = expected;
        if (timeout_ns == MB_SYS_WAIT_INFINITE) {
            if (WaitOnAddress((volatile VOID *)addr, &cmp, sizeof(uint32_t), INFINITE)) {
                return MB_SYS_WAIT_WOKEN;
            }
            return MB_SYS_WAIT_INVALID;
        } else {
            const DWORD max_finite_ms = (DWORD)(INFINITE - (DWORD)1u);
            uint64_t rem_ms = (timeout_ns / UINT64_C(1000000)) +
                ((timeout_ns % UINT64_C(1000000)) != UINT64_C(0) ? UINT64_C(1) : UINT64_C(0));
            for (;;) {
                DWORD step_ms = (rem_ms > (uint64_t)max_finite_ms)
                    ? max_finite_ms
                    : (DWORD)rem_ms;
                if (WaitOnAddress((volatile VOID *)addr, &cmp, sizeof(uint32_t), step_ms)) {
                    return MB_SYS_WAIT_WOKEN;
                }
                if (GetLastError() == ERROR_TIMEOUT) {
                    rem_ms = (rem_ms > (uint64_t)step_ms)
                        ? (rem_ms - (uint64_t)step_ms)
                        : UINT64_C(0);
                    if (rem_ms == UINT64_C(0)) {
                        return MB_SYS_WAIT_TIMED_OUT;
                    }
                    if (mb_sys_load_u32_acq(addr) != expected) {
                        return MB_SYS_WAIT_WOKEN;
                    }
                    continue;
                }
                return MB_SYS_WAIT_INVALID;
            }
        }
    }
#else
    /* Portable fallback for targets without native futex/ulock. */
    if (timeout_ns == MB_SYS_WAIT_INFINITE) {
        while (mb_sys_load_u32_acq(addr) == expected) {
            mb_sys_thread_yield();
        }
        return MB_SYS_WAIT_WOKEN;
    } else {
        uint64_t start_ns = mb_sys_mono_ns();
        uint64_t deadline_ns = (timeout_ns > UINT64_MAX - start_ns)
            ? UINT64_MAX
            : (start_ns + timeout_ns);
        while (mb_sys_load_u32_acq(addr) == expected) {
            if (mb_sys_mono_ns() >= deadline_ns) {
                return MB_SYS_WAIT_TIMED_OUT;
            }
            mb_sys_thread_yield();
        }
        return MB_SYS_WAIT_WOKEN;
    }
#endif
}

void mb_sys_wake_one_u32(uint32_t *addr) {
    if (!mb_sys_addr_aligned_u32(addr)) {
        return;
    }
#if defined(MBLAZE_SINGLE_THREAD_ATOMICS)
    (void)addr;
#elif MB_SYS_HAVE_DARWIN_SYNC_WAIT
    (void)os_sync_wake_by_address_any(
        (void *)addr,
        sizeof(uint32_t),
        OS_SYNC_WAKE_BY_ADDRESS_NONE
    );
#elif MB_SYS_HAVE_LINUX_FUTEX
    (void)syscall(SYS_futex, addr, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
#elif MB_SYS_OS_WINDOWS
    WakeByAddressSingle((PVOID)addr);
#else
    (void)addr;
#endif
}

void mb_sys_wake_all_u32(uint32_t *addr) {
    if (!mb_sys_addr_aligned_u32(addr)) {
        return;
    }
#if defined(MBLAZE_SINGLE_THREAD_ATOMICS)
    (void)addr;
#elif MB_SYS_HAVE_DARWIN_SYNC_WAIT
    (void)os_sync_wake_by_address_all(
        (void *)addr,
        sizeof(uint32_t),
        OS_SYNC_WAKE_BY_ADDRESS_NONE
    );
#elif MB_SYS_HAVE_LINUX_FUTEX
    (void)syscall(SYS_futex, addr, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0);
#elif MB_SYS_OS_WINDOWS
    WakeByAddressAll((PVOID)addr);
#else
    (void)addr;
#endif
}

/* -------------------------------------------------------------------------
 * 3. File & directory I/O (blaze-sys::posix::io / proc)
 * ------------------------------------------------------------------------- */

#if MB_SYS_OS_POSIX
static uint64_t mb_sys_sec_nsec_to_u64(int64_t sec_i, int64_t nsec_i) {
    uint64_t sec = (sec_i > INT64_C(0)) ? (uint64_t)sec_i : UINT64_C(0);
    uint64_t nsec = (nsec_i > INT64_C(0)) ? (uint64_t)nsec_i : UINT64_C(0);
    if (sec > (UINT64_MAX - nsec) / MB_SYS_NS_PER_SEC) {
        return UINT64_MAX;
    }
    return sec * MB_SYS_NS_PER_SEC + nsec;
}

static void mb_sys_fill_stat_posix(const struct stat *st, MbSysStat *out) {
    out->size = (st->st_size > 0) ? (uint64_t)st->st_size : UINT64_C(0);
    out->ino = (uint64_t)st->st_ino;
    out->dev = (uint64_t)st->st_dev;
    out->mode = (uint32_t)(st->st_mode & (mode_t)07777u);
    if (S_ISREG(st->st_mode)) {
        out->kind = MB_SYS_FILE_REGULAR;
    } else if (S_ISDIR(st->st_mode)) {
        out->kind = MB_SYS_FILE_DIR;
    } else if (S_ISLNK(st->st_mode)) {
        out->kind = MB_SYS_FILE_SYMLINK;
    } else {
        out->kind = MB_SYS_FILE_OTHER;
    }
#if defined(__APPLE__)
    out->mtime_ns = mb_sys_sec_nsec_to_u64((int64_t)st->st_mtimespec.tv_sec,
                                           (int64_t)st->st_mtimespec.tv_nsec);
#else
    out->mtime_ns = mb_sys_sec_nsec_to_u64((int64_t)st->st_mtim.tv_sec,
                                           (int64_t)st->st_mtim.tv_nsec);
#endif
}
#endif

#if MB_SYS_OS_WINDOWS
static uint64_t mb_sys_filetime_to_unix_ns(FILETIME ft) {
    uint64_t ticks = (((uint64_t)ft.dwHighDateTime) << 32u) | (uint64_t)ft.dwLowDateTime;
    const uint64_t epoch_diff = UINT64_C(116444736000000000);
    uint64_t delta;
    if (ticks <= epoch_diff) {
        return UINT64_C(0);
    }
    delta = ticks - epoch_diff;
    if (delta > UINT64_MAX / UINT64_C(100)) {
        return UINT64_MAX;
    }
    return delta * UINT64_C(100);
}

static void mb_sys_fill_stat_win(const BY_HANDLE_FILE_INFORMATION *info, MbSysStat *out) {
    out->size = (((uint64_t)info->nFileSizeHigh) << 32u) | (uint64_t)info->nFileSizeLow;
    out->mtime_ns = mb_sys_filetime_to_unix_ns(info->ftLastWriteTime);
    out->ino = (((uint64_t)info->nFileIndexHigh) << 32u) | (uint64_t)info->nFileIndexLow;
    out->dev = (uint64_t)info->dwVolumeSerialNumber;
    if ((info->dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != (DWORD)0u) {
        out->kind = MB_SYS_FILE_DIR;
        out->mode = (uint32_t)0755u;
    } else if ((info->dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) != (DWORD)0u) {
        out->kind = MB_SYS_FILE_SYMLINK;
        out->mode = (uint32_t)0777u;
    } else {
        out->kind = MB_SYS_FILE_REGULAR;
        out->mode = ((info->dwFileAttributes & FILE_ATTRIBUTE_READONLY) != (DWORD)0u)
            ? (uint32_t)0444u
            : (uint32_t)0644u;
    }
}
#endif

int32_t mb_sys_open(const char *path, uint32_t flags, uint32_t mode, MbSysErr *err_out) {
    const uint32_t known_mask =
        MB_SYS_O_RDONLY | MB_SYS_O_WRONLY | MB_SYS_O_RDWR |
        MB_SYS_O_CREAT | MB_SYS_O_TRUNC | MB_SYS_O_APPEND |
        MB_SYS_O_EXCL | MB_SYS_O_CLOEXEC;
    uint32_t access = flags & MB_SYS_O_RDWR;

    if (path == NULL || path[0] == '\0' || (flags & ~known_mask) != 0u || access == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return -1;
    }

#if MB_SYS_OS_POSIX
    {
        int oflags = 0;
        int fd;
        if (access == MB_SYS_O_RDONLY) {
            oflags = O_RDONLY;
        } else if (access == MB_SYS_O_WRONLY) {
            oflags = O_WRONLY;
        } else {
            oflags = O_RDWR;
        }
        if ((flags & MB_SYS_O_CREAT) != 0u) { oflags |= O_CREAT; }
        if ((flags & MB_SYS_O_TRUNC) != 0u) { oflags |= O_TRUNC; }
        if ((flags & MB_SYS_O_APPEND) != 0u) { oflags |= O_APPEND; }
        if ((flags & MB_SYS_O_EXCL) != 0u) { oflags |= O_EXCL; }
#if defined(O_CLOEXEC)
        if ((flags & MB_SYS_O_CLOEXEC) != 0u) { oflags |= O_CLOEXEC; }
#endif
        do {
            errno = 0;
            fd = open(path, oflags, (mode_t)(mode & (uint32_t)07777u));
        } while (fd < 0 && errno == EINTR);
        if (fd < 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return -1;
        }
#if !defined(O_CLOEXEC)
        if ((flags & MB_SYS_O_CLOEXEC) != 0u) {
            int cur_fd_flags = fcntl(fd, F_GETFD);
            if (cur_fd_flags >= 0) {
                (void)fcntl(fd, F_SETFD, cur_fd_flags | FD_CLOEXEC);
            }
        }
#endif
        mb_sys_set_err(err_out, MB_SYS_OK);
        return (int32_t)fd;
    }
#elif MB_SYS_OS_WINDOWS
    {
        DWORD desired_access = 0u;
        DWORD creation = OPEN_EXISTING;
        int crt_flags = _O_BINARY;
        HANDLE h;
        int fd;
        (void)mode;

        if (access == MB_SYS_O_RDONLY) {
            desired_access = GENERIC_READ;
            crt_flags |= _O_RDONLY;
        } else if (access == MB_SYS_O_WRONLY) {
            desired_access = ((flags & MB_SYS_O_APPEND) != 0u) ? FILE_APPEND_DATA : GENERIC_WRITE;
            crt_flags |= _O_WRONLY;
        } else {
            desired_access = GENERIC_READ |
                (((flags & MB_SYS_O_APPEND) != 0u) ? FILE_APPEND_DATA : GENERIC_WRITE);
            crt_flags |= _O_RDWR;
        }
        if ((flags & MB_SYS_O_APPEND) != 0u) {
            crt_flags |= _O_APPEND;
        }
        if ((flags & MB_SYS_O_CLOEXEC) != 0u) {
            crt_flags |= _O_NOINHERIT;
        }

        if ((flags & MB_SYS_O_CREAT) != 0u) {
            if ((flags & MB_SYS_O_EXCL) != 0u) {
                creation = CREATE_NEW;
            } else if ((flags & MB_SYS_O_TRUNC) != 0u) {
                creation = CREATE_ALWAYS;
            } else {
                creation = OPEN_ALWAYS;
            }
        } else if ((flags & MB_SYS_O_TRUNC) != 0u) {
            creation = TRUNCATE_EXISTING;
        }

        h = CreateFileA(
            path,
            desired_access,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            NULL,
            creation,
            FILE_ATTRIBUTE_NORMAL,
            NULL
        );
        if (h == INVALID_HANDLE_VALUE) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return -1;
        }
        fd = _open_osfhandle((intptr_t)h, crt_flags);
        if (fd < 0) {
            (void)CloseHandle(h);
            mb_sys_set_err(err_out, MB_SYS_ERR_IO);
            return -1;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return (int32_t)fd;
    }
#else
    (void)mode;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return -1;
#endif
}

bool mb_sys_close(int32_t fd, MbSysErr *err_out) {
    if (fd < 0) {
        mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (close((int)fd) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    errno = 0;
    if (_close((int)fd) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_read(int32_t fd, void *buf, size_t len, size_t *nread_out, MbSysErr *err_out) {
    if (nread_out != NULL) {
        *nread_out = 0u;
    }
    if (fd < 0) {
        mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
        return false;
    }
    if (len == 0u) {
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
    if (buf == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    {
        size_t req = (len > (size_t)INT_MAX) ? (size_t)INT_MAX : len;
        ssize_t n;
        do {
            errno = 0;
            n = read((int)fd, buf, req);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        if (nread_out != NULL) {
            *nread_out = (size_t)n;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_WINDOWS
    {
        unsigned int req = (len > (size_t)INT_MAX) ? (unsigned int)INT_MAX : (unsigned int)len;
        int n;
        errno = 0;
        n = _read((int)fd, buf, req);
        if (n < 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        if (nread_out != NULL) {
            *nread_out = (size_t)n;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_write(int32_t fd, const void *buf, size_t len, size_t *nwritten_out, MbSysErr *err_out) {
    if (nwritten_out != NULL) {
        *nwritten_out = 0u;
    }
    if (fd < 0) {
        mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
        return false;
    }
    if (len == 0u) {
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
    if (buf == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    {
        size_t req = (len > (size_t)INT_MAX) ? (size_t)INT_MAX : len;
        ssize_t n;
        do {
            errno = 0;
            n = write((int)fd, buf, req);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        if (nwritten_out != NULL) {
            *nwritten_out = (size_t)n;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_WINDOWS
    {
        unsigned int req = (len > (size_t)INT_MAX) ? (unsigned int)INT_MAX : (unsigned int)len;
        int n;
        errno = 0;
        n = _write((int)fd, buf, req);
        if (n < 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        if (nwritten_out != NULL) {
            *nwritten_out = (size_t)n;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_pread(
    int32_t fd, void *buf, size_t len, uint64_t offset, size_t *nread_out, MbSysErr *err_out) {
    if (nread_out != NULL) {
        *nread_out = 0u;
    }
    if (fd < 0) {
        mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
        return false;
    }
    if (offset > (uint64_t)INT64_MAX) {
        mb_sys_set_err(err_out, MB_SYS_ERR_RANGE);
        return false;
    }
    if (len == 0u) {
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
    if (buf == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    {
        size_t req = (len > (size_t)INT_MAX) ? (size_t)INT_MAX : len;
        ssize_t n;
        do {
            errno = 0;
            n = pread((int)fd, buf, req, (off_t)offset);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        if (nread_out != NULL) {
            *nread_out = (size_t)n;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_WINDOWS
    {
        intptr_t osf = _get_osfhandle((int)fd);
        OVERLAPPED ov;
        DWORD chunk;
        DWORD got = 0u;
        if (osf == (intptr_t)-1) {
            mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
            return false;
        }
        memset(&ov, 0, sizeof(ov));
        ov.Offset = (DWORD)(offset & UINT64_C(0xFFFFFFFF));
        ov.OffsetHigh = (DWORD)(offset >> 32u);
        chunk = (len > (size_t)UINT32_MAX) ? (DWORD)UINT32_MAX : (DWORD)len;
        if (!ReadFile((HANDLE)osf, buf, chunk, &got, &ov)) {
            DWORD e = GetLastError();
            if (e == ERROR_HANDLE_EOF) {
                if (nread_out != NULL) {
                    *nread_out = 0u;
                }
                mb_sys_set_err(err_out, MB_SYS_OK);
                return true;
            }
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(e));
            return false;
        }
        if (nread_out != NULL) {
            *nread_out = (size_t)got;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_pwrite(
    int32_t fd, const void *buf, size_t len, uint64_t offset, size_t *nwritten_out, MbSysErr *err_out) {
    if (nwritten_out != NULL) {
        *nwritten_out = 0u;
    }
    if (fd < 0) {
        mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
        return false;
    }
    if (offset > (uint64_t)INT64_MAX) {
        mb_sys_set_err(err_out, MB_SYS_ERR_RANGE);
        return false;
    }
    if (len == 0u) {
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
    if (buf == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    {
        size_t req = (len > (size_t)INT_MAX) ? (size_t)INT_MAX : len;
        ssize_t n;
        do {
            errno = 0;
            n = pwrite((int)fd, buf, req, (off_t)offset);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        if (nwritten_out != NULL) {
            *nwritten_out = (size_t)n;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_WINDOWS
    {
        intptr_t osf = _get_osfhandle((int)fd);
        OVERLAPPED ov;
        DWORD chunk;
        DWORD wrote = 0u;
        if (osf == (intptr_t)-1) {
            mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
            return false;
        }
        memset(&ov, 0, sizeof(ov));
        ov.Offset = (DWORD)(offset & UINT64_C(0xFFFFFFFF));
        ov.OffsetHigh = (DWORD)(offset >> 32u);
        chunk = (len > (size_t)UINT32_MAX) ? (DWORD)UINT32_MAX : (DWORD)len;
        if (!WriteFile((HANDLE)osf, buf, chunk, &wrote, &ov)) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return false;
        }
        if (nwritten_out != NULL) {
            *nwritten_out = (size_t)wrote;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_fstat(int32_t fd, MbSysStat *out, MbSysErr *err_out) {
    if (out != NULL) {
        memset(out, 0, sizeof(*out));
    }
    if (fd < 0) {
        mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
        return false;
    }
    if (out == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    {
        struct stat st;
        errno = 0;
        if (fstat((int)fd, &st) != 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        mb_sys_fill_stat_posix(&st, out);
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_WINDOWS
    {
        intptr_t osf = _get_osfhandle((int)fd);
        BY_HANDLE_FILE_INFORMATION info;
        if (osf == (intptr_t)-1) {
            mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
            return false;
        }
        if (!GetFileInformationByHandle((HANDLE)osf, &info)) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return false;
        }
        mb_sys_fill_stat_win(&info, out);
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_stat(const char *path, MbSysStat *out, MbSysErr *err_out) {
    if (out != NULL) {
        memset(out, 0, sizeof(*out));
    }
    if (path == NULL || path[0] == '\0' || out == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    {
        struct stat st;
        errno = 0;
        if (stat(path, &st) != 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        mb_sys_fill_stat_posix(&st, out);
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_WINDOWS
    {
        HANDLE h = CreateFileA(
            path,
            0u,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            NULL,
            OPEN_EXISTING,
            FILE_FLAG_BACKUP_SEMANTICS,
            NULL
        );
        BY_HANDLE_FILE_INFORMATION info;
        if (h == INVALID_HANDLE_VALUE) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return false;
        }
        if (!GetFileInformationByHandle(h, &info)) {
            DWORD e = GetLastError();
            (void)CloseHandle(h);
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(e));
            return false;
        }
        (void)CloseHandle(h);
        mb_sys_fill_stat_win(&info, out);
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_fsync(int32_t fd, MbSysErr *err_out) {
    if (fd < 0) {
        mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
        return false;
    }
#if MB_SYS_OS_POSIX
    {
        int rc;
        do {
            errno = 0;
            rc = fsync((int)fd);
        } while (rc != 0 && errno == EINTR);
        if (rc != 0) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_WINDOWS
    {
        intptr_t osf = _get_osfhandle((int)fd);
        if (osf == (intptr_t)-1) {
            mb_sys_set_err(err_out, MB_SYS_ERR_BAD_FD);
            return false;
        }
        if (!FlushFileBuffers((HANDLE)osf)) {
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
            return false;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_mkdir(const char *path, uint32_t mode, MbSysErr *err_out) {
    if (path == NULL || path[0] == '\0') {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (mkdir(path, (mode_t)(mode & (uint32_t)07777u)) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    (void)mode;
    errno = 0;
    if (_mkdir(path) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#else
    (void)mode;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_unlink(const char *path, MbSysErr *err_out) {
    if (path == NULL || path[0] == '\0') {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (unlink(path) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    if (!DeleteFileA(path)) {
        mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_rmdir(const char *path, MbSysErr *err_out) {
    if (path == NULL || path[0] == '\0') {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (rmdir(path) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    if (!RemoveDirectoryA(path)) {
        mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

bool mb_sys_rename(const char *old_path, const char *new_path, MbSysErr *err_out) {
    if (old_path == NULL || old_path[0] == '\0' || new_path == NULL || new_path[0] == '\0') {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_WINDOWS
    if (!MoveFileExA(old_path, new_path, MOVEFILE_REPLACE_EXISTING)) {
        mb_sys_set_err(err_out, mb_sys_winerr_to_err(GetLastError()));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#else
    errno = 0;
    if (rename(old_path, new_path) != 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#endif
}

bool mb_sys_getcwd(char *buf, size_t buf_len, size_t *out_len, MbSysErr *err_out) {
    if (out_len != NULL) {
        *out_len = 0u;
    }
    if (buf == NULL || buf_len == 0u) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }
#if MB_SYS_OS_POSIX
    errno = 0;
    if (getcwd(buf, buf_len) == NULL) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    if (out_len != NULL) {
        *out_len = strlen(buf);
    }
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
#elif MB_SYS_OS_WINDOWS
    {
        int cap = (buf_len > (size_t)INT_MAX) ? INT_MAX : (int)buf_len;
        errno = 0;
        if (_getcwd(buf, cap) == NULL) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
        if (out_len != NULL) {
            *out_len = strlen(buf);
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

static bool mb_sys_dir_list_push(MbSysDirList *list, const char *name, MbSysFileKind kind) {
    size_t name_len;
    char *copy;

    if (list->len == list->cap) {
        size_t new_cap = (list->cap == 0u) ? 16u : (list->cap * 2u);
        MbSysDirEntry *grown;
        if (list->cap > SIZE_MAX / 2u || new_cap > SIZE_MAX / sizeof(MbSysDirEntry)) {
            return false;
        }
        grown = (MbSysDirEntry *)realloc(list->entries, new_cap * sizeof(MbSysDirEntry));
        if (grown == NULL) {
            return false;
        }
        list->entries = grown;
        list->cap = new_cap;
    }

    name_len = strlen(name);
    copy = (char *)malloc(name_len + 1u);
    if (copy == NULL) {
        return false;
    }
    memcpy(copy, name, name_len + 1u);
    list->entries[list->len].name = copy;
    list->entries[list->len].kind = kind;
    list->len += 1u;
    return true;
}

static int mb_sys_dir_entry_cmp(const void *a_ptr, const void *b_ptr) {
    const MbSysDirEntry *a = (const MbSysDirEntry *)a_ptr;
    const MbSysDirEntry *b = (const MbSysDirEntry *)b_ptr;
    return strcmp(a->name, b->name);
}

void mb_sys_dir_list_free(MbSysDirList *list) {
    size_t i;
    if (list == NULL) {
        return;
    }
    if (list->entries != NULL) {
        for (i = 0u; i < list->len; ++i) {
            free(list->entries[i].name);
        }
        free(list->entries);
    }
    list->entries = NULL;
    list->len = 0u;
    list->cap = 0u;
}

bool mb_sys_readdir_sorted(const char *path, MbSysDirList *out, MbSysErr *err_out) {
    MbSysDirList list;
    list.entries = NULL;
    list.len = 0u;
    list.cap = 0u;

    if (out != NULL) {
        *out = list;
    }
    if (path == NULL || path[0] == '\0' || out == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }

#if MB_SYS_OS_POSIX
    {
        DIR *dir_handle;
        size_t base_len = strlen(path);
        bool needs_sep = (base_len > 0u && path[base_len - 1u] != '/');
        char *scratch = NULL;
        size_t scratch_cap = 0u;

        errno = 0;
        dir_handle = opendir(path);
        if (dir_handle == NULL) {
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }

        for (;;) {
            struct dirent *de;
            size_t name_len;
            size_t needed;
            struct stat st;
            MbSysFileKind kind = MB_SYS_FILE_UNKNOWN;

            errno = 0;
            de = readdir(dir_handle);
            if (de == NULL) {
                if (errno != 0) {
                    int saved = errno;
                    free(scratch);
                    (void)closedir(dir_handle);
                    mb_sys_dir_list_free(&list);
                    mb_sys_set_err(err_out, mb_sys_errno_to_err(saved));
                    return false;
                }
                break;
            }
            if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) {
                continue;
            }

            name_len = strlen(de->d_name);
            if (name_len > SIZE_MAX - base_len - 2u) {
                free(scratch);
                (void)closedir(dir_handle);
                mb_sys_dir_list_free(&list);
                mb_sys_set_err(err_out, MB_SYS_ERR_RANGE);
                return false;
            }
            needed = base_len + (needs_sep ? 1u : 0u) + name_len + 1u;
            if (needed > scratch_cap) {
                size_t next_cap = needed < 256u ? 256u : needed;
                char *grown = (char *)realloc(scratch, next_cap);
                if (grown == NULL) {
                    free(scratch);
                    (void)closedir(dir_handle);
                    mb_sys_dir_list_free(&list);
                    mb_sys_set_err(err_out, MB_SYS_ERR_NO_MEM);
                    return false;
                }
                scratch = grown;
                scratch_cap = next_cap;
            }

            memcpy(scratch, path, base_len);
            if (needs_sep) {
                scratch[base_len] = '/';
                memcpy(scratch + base_len + 1u, de->d_name, name_len + 1u);
            } else {
                memcpy(scratch + base_len, de->d_name, name_len + 1u);
            }

            if (lstat(scratch, &st) == 0) {
                if (S_ISREG(st.st_mode)) {
                    kind = MB_SYS_FILE_REGULAR;
                } else if (S_ISDIR(st.st_mode)) {
                    kind = MB_SYS_FILE_DIR;
                } else if (S_ISLNK(st.st_mode)) {
                    kind = MB_SYS_FILE_SYMLINK;
                } else {
                    kind = MB_SYS_FILE_OTHER;
                }
            }

            if (!mb_sys_dir_list_push(&list, de->d_name, kind)) {
                free(scratch);
                (void)closedir(dir_handle);
                mb_sys_dir_list_free(&list);
                mb_sys_set_err(err_out, MB_SYS_ERR_NO_MEM);
                return false;
            }
        }

        free(scratch);
        (void)closedir(dir_handle);
    }
#elif MB_SYS_OS_WINDOWS
    {
        size_t base_len = strlen(path);
        bool needs_sep = (base_len > 0u && path[base_len - 1u] != '/' && path[base_len - 1u] != '\\');
        char *pattern;
        WIN32_FIND_DATAA fd;
        HANDLE h;

        if (base_len > SIZE_MAX - 3u) {
            mb_sys_set_err(err_out, MB_SYS_ERR_RANGE);
            return false;
        }
        pattern = (char *)malloc(base_len + (needs_sep ? 3u : 2u));

        if (pattern == NULL) {
            mb_sys_set_err(err_out, MB_SYS_ERR_NO_MEM);
            return false;
        }
        memcpy(pattern, path, base_len);
        if (needs_sep) {
            pattern[base_len] = '\\';
            pattern[base_len + 1u] = '*';
            pattern[base_len + 2u] = '\0';
        } else {
            pattern[base_len] = '*';
            pattern[base_len + 1u] = '\0';
        }

        h = FindFirstFileA(pattern, &fd);
        free(pattern);
        if (h == INVALID_HANDLE_VALUE) {
            DWORD e = GetLastError();
            if (e == ERROR_FILE_NOT_FOUND) {
                *out = list;
                mb_sys_set_err(err_out, MB_SYS_OK);
                return true;
            }
            mb_sys_set_err(err_out, mb_sys_winerr_to_err(e));
            return false;
        }

        do {
            if (strcmp(fd.cFileName, ".") != 0 && strcmp(fd.cFileName, "..") != 0) {
                MbSysFileKind kind = MB_SYS_FILE_REGULAR;
                if ((fd.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) != (DWORD)0u &&
                    (fd.dwReserved0 == IO_REPARSE_TAG_SYMLINK ||
                     fd.dwReserved0 == IO_REPARSE_TAG_MOUNT_POINT)) {
                    kind = MB_SYS_FILE_SYMLINK;
                } else if ((fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != (DWORD)0u) {
                    kind = MB_SYS_FILE_DIR;
                }
                if (!mb_sys_dir_list_push(&list, fd.cFileName, kind)) {
                    (void)FindClose(h);
                    mb_sys_dir_list_free(&list);
                    mb_sys_set_err(err_out, MB_SYS_ERR_NO_MEM);
                    return false;
                }
            }
        } while (FindNextFileA(h, &fd) != 0);
        (void)FindClose(h);
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif

    if (list.len > 1u) {
        qsort(list.entries, list.len, sizeof(MbSysDirEntry), mb_sys_dir_entry_cmp);
    }
    *out = list;
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
}

/* -------------------------------------------------------------------------
 * 4. Clocks, entropy, process & telemetry (blaze-sys / meter / trace / spawn)
 * ------------------------------------------------------------------------- */

#if MB_SYS_OS_WINDOWS
uint32_t mb_sys_qpc_sample(int64_t *ticks_out, int64_t *frequency_out) {
    LARGE_INTEGER ticks;
    LARGE_INTEGER frequency;
    if (ticks_out == NULL || frequency_out == NULL) {
        return (uint32_t)ERROR_INVALID_PARAMETER;
    }
    if (!QueryPerformanceCounter(&ticks) || !QueryPerformanceFrequency(&frequency)) {
        DWORD error = GetLastError();
        return (uint32_t)(error != ERROR_SUCCESS ? error : ERROR_INVALID_FUNCTION);
    }
    if (ticks.QuadPart < 0 || frequency.QuadPart <= 0) {
        return (uint32_t)ERROR_INVALID_FUNCTION;
    }
    *ticks_out = (int64_t)ticks.QuadPart;
    *frequency_out = (int64_t)frequency.QuadPart;
    return (uint32_t)ERROR_SUCCESS;
}
#endif

uint64_t mb_sys_mono_ns(void) {
#if MB_SYS_OS_POSIX
    {
        struct timespec ts;
        if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0) {
            return mb_sys_sec_nsec_to_u64((int64_t)ts.tv_sec, (int64_t)ts.tv_nsec);
        }
    }
#elif MB_SYS_OS_WINDOWS
    {
        int64_t counter;
        int64_t freq;
        if (mb_sys_qpc_sample(&counter, &freq) == ERROR_SUCCESS) {
            uint64_t c = (uint64_t)counter;
            uint64_t f = (uint64_t)freq;
            uint64_t sec = c / f;
            uint64_t rem = c % f;
            uint64_t rem_ns = (rem <= UINT64_MAX / MB_SYS_NS_PER_SEC)
                ? ((rem * MB_SYS_NS_PER_SEC) / f)
                : ((rem / f) * MB_SYS_NS_PER_SEC);
            return sec * MB_SYS_NS_PER_SEC + rem_ns;
        }
    }
#endif
    {
        clock_t c = clock();
        if (c > (clock_t)0) {
            return ((uint64_t)c * MB_SYS_NS_PER_SEC) / (uint64_t)CLOCKS_PER_SEC;
        }
        return UINT64_C(0);
    }
}

uint64_t mb_sys_wall_ns(void) {
#if MB_SYS_OS_POSIX
    {
        struct timespec ts;
        if (clock_gettime(CLOCK_REALTIME, &ts) == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0) {
            return mb_sys_sec_nsec_to_u64((int64_t)ts.tv_sec, (int64_t)ts.tv_nsec);
        }
    }
#elif MB_SYS_OS_WINDOWS
    {
        FILETIME ft;
        GetSystemTimeAsFileTime(&ft);
        return mb_sys_filetime_to_unix_ns(ft);
    }
#endif
    {
        time_t t = time(NULL);
        if (t > (time_t)0) {
            return (uint64_t)t * MB_SYS_NS_PER_SEC;
        }
        return UINT64_C(0);
    }
}

bool mb_sys_sleep_ns(uint64_t ns, MbSysErr *err_out) {
    if (ns == UINT64_C(0)) {
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#if MB_SYS_OS_POSIX
    {
        struct timespec req;
        struct timespec rem;
        uint64_t secs = ns / MB_SYS_NS_PER_SEC;
        uint64_t nsecs = ns % MB_SYS_NS_PER_SEC;
        req.tv_sec = (secs > (uint64_t)INT_MAX) ? (time_t)INT_MAX : (time_t)secs;
        req.tv_nsec = (long)nsecs;
        for (;;) {
            errno = 0;
            if (nanosleep(&req, &rem) == 0) {
                mb_sys_set_err(err_out, MB_SYS_OK);
                return true;
            }
            if (errno == EINTR) {
                req = rem;
                continue;
            }
            mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
            return false;
        }
    }
#elif MB_SYS_OS_WINDOWS
    {
        const DWORD max_step = (DWORD)(INFINITE - (DWORD)1u);
        uint64_t rem_ms = (ns / UINT64_C(1000000)) +
            ((ns % UINT64_C(1000000)) != UINT64_C(0) ? UINT64_C(1) : UINT64_C(0));
        while (rem_ms > UINT64_C(0)) {
            DWORD step = (rem_ms > (uint64_t)max_step) ? max_step : (DWORD)rem_ms;
            Sleep(step);
            rem_ms -= (uint64_t)step;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    (void)ns;
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

/* Deterministic SplitMix64 entropy override for reproducible bootstrap builds. */
static bool g_entropy_deterministic = false;
static uint64_t g_entropy_state = UINT64_C(0);

void mb_sys_entropy_set_deterministic(bool enabled, uint64_t seed) {
    g_entropy_deterministic = enabled;
    g_entropy_state = seed;
}

bool mb_sys_entropy_is_deterministic(void) {
    return g_entropy_deterministic;
}

static uint64_t mb_sys_splitmix64_next(uint64_t *state) {
    uint64_t z;
    *state += UINT64_C(0x9E3779B97F4A7C15);
    z = *state;
    z = (z ^ (z >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31u);
}

#if MB_SYS_OS_POSIX && !defined(__APPLE__)
static bool mb_sys_fill_urandom(uint8_t *dst, size_t len, MbSysErr *err_out) {
    int oflags = O_RDONLY;
    int fd;
    size_t done = 0u;
#if defined(O_CLOEXEC)
    oflags |= O_CLOEXEC;
#endif
    do {
        errno = 0;
        fd = open("/dev/urandom", oflags);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
        return false;
    }
    while (done < len) {
        ssize_t n;
        do {
            errno = 0;
            n = read(fd, dst + done, len - done);
        } while (n < 0 && errno == EINTR);
        if (n <= 0) {
            int saved = (n < 0) ? errno : EIO;
            (void)close(fd);
            mb_sys_set_err(err_out, mb_sys_errno_to_err(saved));
            return false;
        }
        done += (size_t)n;
    }
    (void)close(fd);
    mb_sys_set_err(err_out, MB_SYS_OK);
    return true;
}
#endif

#if MB_SYS_OS_WINDOWS
/* Preserve the OS draw even when the bootstrap's own entropy is deterministic. */
int32_t mb_sys_process_prng(uint8_t *buf, size_t len) {
    typedef BOOL (WINAPI *ProcessPrngFn)(PBYTE, SIZE_T);
    HMODULE library = LoadLibraryExW(L"bcryptprimitives.dll", NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (library == NULL) { return 0; }
    ProcessPrngFn draw = (ProcessPrngFn)(void (*)(void))GetProcAddress(library, "ProcessPrng");
    BOOL result = draw == NULL ? FALSE : draw(buf, len);
    (void)FreeLibrary(library);
    return result != FALSE ? 1 : 0;
}
#endif

bool mb_sys_getentropy(void *buf, size_t len, MbSysErr *err_out) {
    uint8_t *dst = (uint8_t *)buf;

    if (len == 0u) {
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
    if (dst == NULL) {
        mb_sys_set_err(err_out, MB_SYS_ERR_INVALID);
        return false;
    }

    if (g_entropy_deterministic) {
        size_t offset = 0u;
        while (offset < len) {
            uint64_t word = mb_sys_splitmix64_next(&g_entropy_state);
            size_t j;
            for (j = 0u; j < 8u && offset < len; ++j, ++offset) {
                dst[offset] = (uint8_t)((word >> (j * 8u)) & UINT64_C(0xFF));
            }
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }

#if defined(__APPLE__)
    {
        size_t offset = 0u;
        while (offset < len) {
            size_t chunk = (len - offset > 256u) ? 256u : (len - offset);
            errno = 0;
            if (getentropy(dst + offset, chunk) != 0) {
                mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
                return false;
            }
            offset += chunk;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif defined(__linux__) && defined(SYS_getrandom)
    {
        size_t offset = 0u;
        while (offset < len) {
            size_t chunk = (len - offset > 256u) ? 256u : (len - offset);
            long got;
            do {
                errno = 0;
                got = syscall(SYS_getrandom, dst + offset, chunk, 0u);
            } while (got < 0L && errno == EINTR);
            if (got < 0L) {
                if (errno == ENOSYS) {
                    return mb_sys_fill_urandom(dst + offset, len - offset, err_out);
                }
                mb_sys_set_err(err_out, mb_sys_errno_to_err(errno));
                return false;
            }
            if (got == 0L) {
                mb_sys_set_err(err_out, MB_SYS_ERR_IO);
                return false;
            }
            offset += (size_t)got;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#elif MB_SYS_OS_POSIX
    return mb_sys_fill_urandom(dst, len, err_out);
#elif MB_SYS_OS_WINDOWS
    {
        size_t offset = 0u;
        while (offset < len) {
            ULONG chunk = (len - offset > (size_t)ULONG_MAX)
                ? ULONG_MAX
                : (ULONG)(len - offset);
            NTSTATUS st = BCryptGenRandom(
                NULL,
                (PUCHAR)(dst + offset),
                chunk,
                BCRYPT_USE_SYSTEM_PREFERRED_RNG
            );
            if (st != (NTSTATUS)0) {
                mb_sys_set_err(err_out, MB_SYS_ERR_IO);
                return false;
            }
            offset += (size_t)chunk;
        }
        mb_sys_set_err(err_out, MB_SYS_OK);
        return true;
    }
#else
    mb_sys_set_err(err_out, MB_SYS_ERR_UNSUPPORTED);
    return false;
#endif
}

uint32_t mb_sys_getpid(void) {
#if MB_SYS_OS_POSIX
    pid_t p = getpid();
    return (p > 0) ? (uint32_t)p : (uint32_t)0u;
#elif MB_SYS_OS_WINDOWS
    return (uint32_t)GetCurrentProcessId();
#else
    return (uint32_t)0u;
#endif
}

uint32_t mb_sys_cpu_count(void) {
#if MB_SYS_OS_POSIX
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n > 0L) {
        if ((uint64_t)n > (uint64_t)UINT32_MAX) {
            return UINT32_MAX;
        }
        return (uint32_t)n;
    }
    return (uint32_t)1u;
#elif MB_SYS_OS_WINDOWS
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return (si.dwNumberOfProcessors > (DWORD)0u)
        ? (uint32_t)si.dwNumberOfProcessors
        : (uint32_t)1u;
#else
    return (uint32_t)1u;
#endif
}

uint64_t mb_sys_rss_bytes(void) {
#if defined(__APPLE__)
    {
        union {
            struct rusage_info_v4 v4;
            rusage_info_t raw;
        } info;
        struct rusage ru;
        memset(&info, 0, sizeof(info));
        if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, &info.raw) == 0) {
            if (info.v4.ri_resident_size > UINT64_C(0)) {
                return info.v4.ri_resident_size;
            }
            if (info.v4.ri_phys_footprint > UINT64_C(0)) {
                return info.v4.ri_phys_footprint;
            }
        }
        if (getrusage(RUSAGE_SELF, &ru) == 0 && ru.ru_maxrss > 0L) {
            /* macOS reports ru_maxrss in bytes. */
            return (uint64_t)ru.ru_maxrss;
        }
        return UINT64_C(0);
    }
#elif defined(__linux__)
    {
        int oflags = O_RDONLY;
        int fd;
        struct rusage ru;
#if defined(O_CLOEXEC)
        oflags |= O_CLOEXEC;
#endif
        fd = open("/proc/self/statm", oflags);
        if (fd >= 0) {
            char buf[128];
            ssize_t n = read(fd, buf, sizeof(buf) - 1u);
            (void)close(fd);
            if (n > 0) {
                size_t i = 0u;
                size_t total_len = (size_t)n;
                uint64_t pages = UINT64_C(0);
                bool parsed = false;
                buf[total_len] = '\0';
                /* Skip first field (VmSize), parse second field (VmRSS in pages). */
                while (i < total_len && buf[i] != ' ' && buf[i] != '\t') { ++i; }
                while (i < total_len && (buf[i] == ' ' || buf[i] == '\t')) { ++i; }
                while (i < total_len && buf[i] >= '0' && buf[i] <= '9') {
                    uint64_t digit = (uint64_t)(buf[i] - '0');
                    if (pages <= (UINT64_MAX - digit) / UINT64_C(10)) {
                        pages = pages * UINT64_C(10) + digit;
                        parsed = true;
                    }
                    ++i;
                }
                if (parsed) {
                    uint64_t ps = (uint64_t)mb_sys_page_size();
                    if (pages <= UINT64_MAX / ps) {
                        return pages * ps;
                    }
                }
            }
        }
        if (getrusage(RUSAGE_SELF, &ru) == 0 && ru.ru_maxrss > 0L) {
            /* Linux reports ru_maxrss in KiB. */
            return (uint64_t)ru.ru_maxrss * UINT64_C(1024);
        }
        return UINT64_C(0);
    }
#elif MB_SYS_OS_POSIX
    {
        struct rusage ru;
        if (getrusage(RUSAGE_SELF, &ru) == 0 && ru.ru_maxrss > 0L) {
            return (uint64_t)ru.ru_maxrss * UINT64_C(1024);
        }
        return UINT64_C(0);
    }
#elif MB_SYS_OS_WINDOWS
    {
        PROCESS_MEMORY_COUNTERS pmc;
        memset(&pmc, 0, sizeof(pmc));
        if (GetProcessMemoryInfo(GetCurrentProcess(), &pmc, (DWORD)sizeof(pmc))) {
            return (uint64_t)pmc.WorkingSetSize;
        }
        return UINT64_C(0);
    }
#else
    return UINT64_C(0);
#endif
}

bool mb_sys_isatty(int32_t fd) {
    if (fd < 0) {
        return false;
    }
#if MB_SYS_OS_POSIX
    return isatty((int)fd) != 0;
#elif MB_SYS_OS_WINDOWS
    return _isatty((int)fd) != 0;
#else
    return false;
#endif
}

size_t mb_sys_backtrace_capture(uintptr_t *frames_out, size_t max_frames) {
    /*
     * Clean zero-inline-asm portable stub returning 0 frames so
     * `blaze-sys/src/backtrace.rs` never requires target inline `asm!`
     * during C99 bootstrap.
     */
    (void)frames_out;
    (void)max_frames;
    return 0u;
}
