#ifndef MBLAZE_SYS_BRIDGE_H
#define MBLAZE_SYS_BRIDGE_H

/*
 * mblaze_sys_bridge.h — Clean zero-inline-asm ISO C99 OS/syscall bridge for
 * mblaze Stage-0/Stage-1 bootstrap.
 *
 * Implements the host OS/syscall surface called by `blaze-sys`, `blaze-mem`,
 * `blaze-lock`, `blaze-spin`, `blaze-meter`, `blaze-trace`, and `blaze-spawn`
 * across macOS, Linux, and Windows with:
 *   - Zero inline `asm!` (strict ISO C99 + portable compiler builtins only)
 *   - Zero `libSystem` / libc symbol collisions (every symbol is `mb_sys_*`)
 *   - Zero `ULL`/`LL` literals (uses `UINT64_C`/`INT64_C` for LP64 cleanliness)
 *   - Deterministic single-thread fallback when `MBLAZE_SINGLE_THREAD_ATOMICS`
 *     is defined, plus deterministic entropy override for reproducible builds
 *   - Full co-includability with `mblaze_os_shim.h`, `mblaze_core.h`,
 *     `mblaze_rt.h`, `mblaze_intrinsics.h`, `mblaze_atomics.h`, and
 *     `mblaze_std_shim.h` in any order
 */

#include "mblaze_sys_state.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* -------------------------------------------------------------------------
 * Typed OS bridge error codes (zero silent fallbacks)
 * ------------------------------------------------------------------------- */

typedef enum MbSysErr {
    MB_SYS_OK = 0,
    MB_SYS_ERR_INVALID = 1,
    MB_SYS_ERR_NOT_FOUND = 2,
    MB_SYS_ERR_PERMISSION = 3,
    MB_SYS_ERR_ALREADY_EXISTS = 4,
    MB_SYS_ERR_IS_DIR = 5,
    MB_SYS_ERR_NOT_DIR = 6,
    MB_SYS_ERR_NO_MEM = 7,
    MB_SYS_ERR_IO = 8,
    MB_SYS_ERR_AGAIN = 9,
    MB_SYS_ERR_TIMED_OUT = 10,
    MB_SYS_ERR_INTERRUPTED = 11,
    MB_SYS_ERR_BAD_FD = 12,
    MB_SYS_ERR_RANGE = 13,
    MB_SYS_ERR_NOT_EMPTY = 14,
    MB_SYS_ERR_CROSS_DEV = 15,
    MB_SYS_ERR_NO_SPACE = 16,
    MB_SYS_ERR_UNSUPPORTED = 17
} MbSysErr;

const char *mb_sys_err_str(MbSysErr err);

/* -------------------------------------------------------------------------
 * 1. Virtual memory (blaze-mem / blaze-sys::posix::io::mem)
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_SYS_PAL_H
size_t mb_sys_page_size(void);
#endif
void *mb_sys_vm_reserve(size_t bytes, MbSysErr *err_out);
/* Operate on page-aligned ranges inside the reservation. The final partial
 * page is included. Release takes the original base and reservation size. */
bool mb_sys_vm_commit(void *ptr, size_t bytes, MbSysErr *err_out);
bool mb_sys_vm_decommit(void *ptr, size_t bytes, MbSysErr *err_out);
bool mb_sys_vm_protect_none(void *ptr, size_t bytes, MbSysErr *err_out);
bool mb_sys_vm_protect_rw(void *ptr, size_t bytes, MbSysErr *err_out);
bool mb_sys_vm_release(void *ptr, size_t bytes, MbSysErr *err_out);

/* -------------------------------------------------------------------------
 * 2. Synchronization & futex/ulock (blaze-lock / blaze-spin)
 * ------------------------------------------------------------------------- */

#define MB_SYS_WAIT_INFINITE UINT64_MAX

typedef enum MbSysWaitResult {
    MB_SYS_WAIT_WOKEN = 0,
    MB_SYS_WAIT_MISMATCH = 1,
    MB_SYS_WAIT_TIMED_OUT = 2,
    MB_SYS_WAIT_INVALID = 3
} MbSysWaitResult;

MbSysWaitResult mb_sys_wait_u32(uint32_t *addr, uint32_t expected, uint64_t timeout_ns);
void mb_sys_wake_one_u32(uint32_t *addr);
void mb_sys_wake_all_u32(uint32_t *addr);
void mb_sys_thread_yield(void);
void mb_sys_cpu_pause(void);

/* -------------------------------------------------------------------------
 * 3. File & directory I/O (blaze-sys::posix::io / proc)
 * ------------------------------------------------------------------------- */

#define MB_SYS_O_RDONLY  ((uint32_t)0x0001u)
#define MB_SYS_O_WRONLY  ((uint32_t)0x0002u)
#define MB_SYS_O_RDWR    ((uint32_t)0x0003u)
#define MB_SYS_O_CREAT   ((uint32_t)0x0004u)
#define MB_SYS_O_TRUNC   ((uint32_t)0x0008u)
#define MB_SYS_O_APPEND  ((uint32_t)0x0010u)
#define MB_SYS_O_EXCL    ((uint32_t)0x0020u)
#define MB_SYS_O_CLOEXEC ((uint32_t)0x0040u)

typedef enum MbSysFileKind {
    MB_SYS_FILE_UNKNOWN = 0,
    MB_SYS_FILE_REGULAR = 1,
    MB_SYS_FILE_DIR = 2,
    MB_SYS_FILE_SYMLINK = 3,
    MB_SYS_FILE_OTHER = 4
} MbSysFileKind;

typedef struct MbSysStat {
    uint64_t size;
    uint64_t mtime_ns;
    uint64_t ino;
    uint64_t dev;
    uint32_t mode;
    MbSysFileKind kind;
} MbSysStat;

typedef struct MbSysDirEntry {
    char *name;
    MbSysFileKind kind;
} MbSysDirEntry;

typedef struct MbSysDirList {
    MbSysDirEntry *entries;
    size_t len;
    size_t cap;
} MbSysDirList;

int32_t mb_sys_open(const char *path, uint32_t flags, uint32_t mode, MbSysErr *err_out);
bool mb_sys_close(int32_t fd, MbSysErr *err_out);
bool mb_sys_read(int32_t fd, void *buf, size_t len, size_t *nread_out, MbSysErr *err_out);
bool mb_sys_write(int32_t fd, const void *buf, size_t len, size_t *nwritten_out, MbSysErr *err_out);
bool mb_sys_pread(int32_t fd, void *buf, size_t len, uint64_t offset, size_t *nread_out, MbSysErr *err_out);
bool mb_sys_pwrite(int32_t fd, const void *buf, size_t len, uint64_t offset, size_t *nwritten_out, MbSysErr *err_out);
bool mb_sys_fstat(int32_t fd, MbSysStat *out, MbSysErr *err_out);
bool mb_sys_stat(const char *path, MbSysStat *out, MbSysErr *err_out);
bool mb_sys_fsync(int32_t fd, MbSysErr *err_out);
bool mb_sys_mkdir(const char *path, uint32_t mode, MbSysErr *err_out);
bool mb_sys_unlink(const char *path, MbSysErr *err_out);
bool mb_sys_rmdir(const char *path, MbSysErr *err_out);
bool mb_sys_rename(const char *old_path, const char *new_path, MbSysErr *err_out);
bool mb_sys_getcwd(char *buf, size_t buf_len, size_t *out_len, MbSysErr *err_out);
bool mb_sys_readdir_sorted(const char *path, MbSysDirList *out, MbSysErr *err_out);
void mb_sys_dir_list_free(MbSysDirList *list);

/* -------------------------------------------------------------------------
 * 4. Clocks, entropy, process & telemetry (blaze-sys / meter / trace / spawn)
 * ------------------------------------------------------------------------- */

uint64_t mb_sys_mono_ns(void);
#if defined(_WIN32)
/* A Win32 error code, or zero with nonnegative ticks and positive frequency. */
uint32_t mb_sys_qpc_sample(int64_t *ticks_out, int64_t *frequency_out);
#endif
uint64_t mb_sys_wall_ns(void);
bool mb_sys_sleep_ns(uint64_t ns, MbSysErr *err_out);

void mb_sys_entropy_set_deterministic(bool enabled, uint64_t seed);
bool mb_sys_entropy_is_deterministic(void);
bool mb_sys_getentropy(void *buf, size_t len, MbSysErr *err_out);
#if defined(_WIN32)
int32_t mb_sys_process_prng(uint8_t *buf, size_t len);
#endif

uint32_t mb_sys_getpid(void);
uint32_t mb_sys_cpu_count(void);
uint64_t mb_sys_rss_bytes(void);
bool mb_sys_isatty(int32_t fd);
size_t mb_sys_backtrace_capture(uintptr_t *frames_out, size_t max_frames);

#ifdef __cplusplus
}
#endif

#endif /* MBLAZE_SYS_BRIDGE_H */
