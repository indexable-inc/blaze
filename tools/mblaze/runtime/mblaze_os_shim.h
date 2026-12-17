#ifndef MBLAZE_OS_SHIM_H
#define MBLAZE_OS_SHIM_H

/*
 * mblaze_os_shim.h — Minimal #![no_std] blaze-sys host OS shim in pure ISO C99.
 *
 * Provides the exact POSIX/stdio host surface required by Stage-1 `blaze-min`
 * to read `.rs` source trees, manage directories/metadata, map read-only files,
 * inspect environment/arguments, time compilation phases, and emit executable
 * output binaries:
 *   - File I/O: read/write/append/executable write, pread/pwrite, fsync, rename, remove
 *   - Filesystem: stat, lstat, exists, is_file, is_dir, mkdir, mkdir_all, rmdir, getcwd
 *   - Memory mapping: page_size, mmap_file_ro, mmap_anon_rw, munmap
 *   - Process & env: getenv, setenv, unsetenv, args init/count/get, exit, abort
 *   - Clocks: monotonic_ns, monotonic_elapsed_ns, realtime_ns
 *
 * Include this header or mblaze_sys_state.h before system headers so the
 * feature macros expose POSIX prototypes even under strict C99.
 */

#include "mblaze_sys_state.h"
#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(_WIN32)
#define MBLAZE_OS_WINDOWS 1
#define MBLAZE_OS_POSIX 0
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
/* Keep Win32 resource macros such as DIFFERENCE out of generated C. */
#ifndef NORESOURCE
#define NORESOURCE
#endif
#include <windows.h>
/* Empty SDK annotations erase ordinary identifiers in generated code. */
#undef IN
#undef OUT
#undef OPTIONAL
#include <direct.h>
#include <fcntl.h>
#include <io.h>
#include <sys/stat.h>
#elif defined(__unix__) || defined(__APPLE__) || defined(__linux__) || defined(_POSIX_VERSION)
#define MBLAZE_OS_WINDOWS 0
#define MBLAZE_OS_POSIX 1
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#else
#define MBLAZE_OS_WINDOWS 0
#define MBLAZE_OS_POSIX 0
#endif

/* -------------------------------------------------------------------------
 * Typed OS error codes (zero silent fallbacks)
 * ------------------------------------------------------------------------- */

typedef enum MbOsErr {
    MB_OS_OK = 0,
    MB_OS_ERR_INVALID = 1,
    MB_OS_ERR_NOT_FOUND = 2,
    MB_OS_ERR_PERMISSION = 3,
    MB_OS_ERR_ALREADY_EXISTS = 4,
    MB_OS_ERR_IS_DIR = 5,
    MB_OS_ERR_NOT_DIR = 6,
    MB_OS_ERR_NO_MEM = 7,
    MB_OS_ERR_IO = 8,
    MB_OS_ERR_UNSUPPORTED = 9,
    MB_OS_ERR_RANGE = 10
} MbOsErr;

static inline void mb_os_set_err(MbOsErr *err_out, MbOsErr code) {
    if (err_out != NULL) {
        *err_out = code;
    }
}

static inline MbOsErr mb_os_errno_to_err(int e) {
    switch (e) {
        case 0:      return MB_OS_OK;
        case EINVAL: return MB_OS_ERR_INVALID;
        case ENOENT: return MB_OS_ERR_NOT_FOUND;
        case EACCES:
        case EPERM:  return MB_OS_ERR_PERMISSION;
        case EEXIST: return MB_OS_ERR_ALREADY_EXISTS;
        case EISDIR: return MB_OS_ERR_IS_DIR;
        case ENOTDIR:return MB_OS_ERR_NOT_DIR;
        case ENOMEM: return MB_OS_ERR_NO_MEM;
#ifdef EOVERFLOW
        case EOVERFLOW:
#endif
        case ENAMETOOLONG:
        case ERANGE: return MB_OS_ERR_RANGE;
        default:     return MB_OS_ERR_IO;
    }
}

#if MBLAZE_OS_WINDOWS
static inline MbOsErr mb_os_winerr_to_err(DWORD e) {
    switch (e) {
        case ERROR_SUCCESS:          return MB_OS_OK;
        case ERROR_INVALID_HANDLE:
        case ERROR_INVALID_PARAMETER:
        case ERROR_INVALID_NAME:     return MB_OS_ERR_INVALID;
        case ERROR_FILE_NOT_FOUND:
        case ERROR_PATH_NOT_FOUND:   return MB_OS_ERR_NOT_FOUND;
        case ERROR_ACCESS_DENIED:
        case ERROR_SHARING_VIOLATION:return MB_OS_ERR_PERMISSION;
        case ERROR_ALREADY_EXISTS:
        case ERROR_FILE_EXISTS:      return MB_OS_ERR_ALREADY_EXISTS;
        case ERROR_NOT_SUPPORTED:    return MB_OS_ERR_UNSUPPORTED;
        case ERROR_DIRECTORY:        return MB_OS_ERR_NOT_DIR;
        case ERROR_NOT_ENOUGH_MEMORY:
        case ERROR_OUTOFMEMORY:      return MB_OS_ERR_NO_MEM;
        case ERROR_FILENAME_EXCED_RANGE:
        case ERROR_ARITHMETIC_OVERFLOW:
        case ERROR_INSUFFICIENT_BUFFER:return MB_OS_ERR_RANGE;
        default:                     return MB_OS_ERR_IO;
    }
}
#endif

static inline const char *mb_os_err_str(MbOsErr err) {
    switch (err) {
        case MB_OS_OK:                 return "ok";
        case MB_OS_ERR_INVALID:        return "invalid argument";
        case MB_OS_ERR_NOT_FOUND:      return "not found";
        case MB_OS_ERR_PERMISSION:     return "permission denied";
        case MB_OS_ERR_ALREADY_EXISTS: return "already exists";
        case MB_OS_ERR_IS_DIR:         return "is a directory";
        case MB_OS_ERR_NOT_DIR:        return "not a directory";
        case MB_OS_ERR_NO_MEM:         return "out of memory";
        case MB_OS_ERR_IO:             return "io error";
        case MB_OS_ERR_UNSUPPORTED:    return "unsupported on host";
        case MB_OS_ERR_RANGE:          return "value out of range";
        default:                       return "unknown os error";
    }
}

/* -------------------------------------------------------------------------
 * Owned byte buffer (always NUL-terminated at data[len], zero leaks)
 * ------------------------------------------------------------------------- */

typedef struct MbOsBuf {
    uint8_t *data;
    size_t len;
    size_t cap;
} MbOsBuf;

static inline MbOsBuf mb_os_buf_empty(void) {
    MbOsBuf b;
    b.data = NULL;
    b.len = 0u;
    b.cap = 0u;
    return b;
}

static inline void mb_os_buf_free(MbOsBuf *buf) {
    if (buf != NULL) {
        if (buf->data != NULL) {
            free(buf->data);
        }
        buf->data = NULL;
        buf->len = 0u;
        buf->cap = 0u;
    }
}

/* -------------------------------------------------------------------------
 * Whole-file read / write / append / executable / rename / remove
 * ------------------------------------------------------------------------- */

#if MBLAZE_OS_POSIX
static inline int mb_os_open_cloexec(const char *path, int flags, mode_t mode) {
    int fd;
#ifdef O_CLOEXEC
    flags |= O_CLOEXEC;
#endif
    do {
        fd = open(path, flags, mode);
    } while (fd < 0 && errno == EINTR);
#ifndef O_CLOEXEC
    if (fd >= 0) {
        int rc;
        do {
            rc = fcntl(fd, F_SETFD, FD_CLOEXEC);
        } while (rc < 0 && errno == EINTR);
        if (rc < 0) {
            int saved = errno;
            (void)close(fd);
            errno = saved;
            return -1;
        }
    }
#endif
    return fd;
}
#endif

static inline FILE *mb_os_open_stream(const char *path, const char *mode) {
    FILE *stream;
    bool reading = strcmp(mode, "rb") == 0;
    bool writing = strcmp(mode, "wb") == 0;
    bool appending = strcmp(mode, "ab") == 0;
#if MBLAZE_OS_POSIX
    if (reading || writing || appending) {
        int flags = reading ? O_RDONLY : (O_WRONLY | O_CREAT | (appending ? O_APPEND : O_TRUNC));
        int fd = mb_os_open_cloexec(path, flags, (mode_t)0666);
        if (fd < 0) { return NULL; }
        stream = fdopen(fd, mode);
        if (stream == NULL) {
            int saved = errno;
            (void)close(fd);
            errno = saved;
        }
        return stream;
    }
#elif MBLAZE_OS_WINDOWS
    /* The CRT's N modifier suppresses descriptor inheritance. */
    if (reading || writing || appending) {
        mode = reading ? "rbN" : (appending ? "abN" : "wbN");
    }
#else
    (void)reading;
    (void)writing;
    (void)appending;
#endif
    do {
        stream = fopen(path, mode);
    } while (stream == NULL && errno == EINTR);
    return stream;
}

static inline bool mb_os_read_file(const char *path, MbOsBuf *out, MbOsErr *err_out) {
    FILE *f;
    uint8_t *buf = NULL;
    size_t len = 0u;
    size_t cap = 0u;
    uint8_t chunk[4096];

    if (out != NULL) {
        *out = mb_os_buf_empty();
    }
    if (path == NULL || path[0] == '\0' || out == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }

    errno = 0;
    f = mb_os_open_stream(path, "rb");
    if (f == NULL) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }

    /* Never seek to EOF to size a stream. A failed rewind would lose data. */
    cap = sizeof(chunk);
#if MBLAZE_OS_POSIX
    {
        struct stat st;
        if (fstat(fileno(f), &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0 &&
            (uintmax_t)st.st_size < SIZE_MAX) {
            cap = (size_t)st.st_size + 1u;
        }
    }
#endif
    buf = (uint8_t *)malloc(cap);
    if (buf == NULL) {
        int saved = errno;
        (void)fclose(f);
        errno = saved;
        mb_os_set_err(err_out, MB_OS_ERR_NO_MEM);
        return false;
    }

    for (;;) {
        size_t n;
        int saved;
        errno = 0;
        n = fread(chunk, 1u, sizeof(chunk), f);
        saved = errno;
        if (n > 0u) {
            if (n > SIZE_MAX - 1u - len) {
                free(buf);
                (void)fclose(f);
                mb_os_set_err(err_out, MB_OS_ERR_RANGE);
                return false;
            }
            if (len + n + 1u > cap) {
                size_t new_cap = cap;
                uint8_t *grown;
                while (new_cap < len + n + 1u) {
                    if (new_cap > SIZE_MAX / 2u) {
                        new_cap = len + n + 1u;
                        break;
                    }
                    new_cap *= 2u;
                }
                grown = (uint8_t *)realloc(buf, new_cap);
                if (grown == NULL) {
                    saved = errno;
                    free(buf);
                    (void)fclose(f);
                    errno = saved;
                    mb_os_set_err(err_out, MB_OS_ERR_NO_MEM);
                    return false;
                }
                buf = grown;
                cap = new_cap;
            }
            memcpy(buf + len, chunk, n);
            len += n;
        }
        if (n < sizeof(chunk)) {
            if (ferror(f) != 0) {
                if (saved == EINTR) {
                    clearerr(f);
                    continue;
                }
                free(buf);
                (void)fclose(f);
                errno = saved;
                mb_os_set_err(err_out, saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO);
                return false;
            }
            break;
        }
    }

    if (fclose(f) != 0) {
        int saved = errno;
        free(buf);
        errno = saved;
        mb_os_set_err(err_out, saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO);
        return false;
    }
    buf[len] = (uint8_t)'\0';
    out->data = buf;
    out->len = len;
    out->cap = cap;
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
}

#if MBLAZE_OS_WINDOWS
/* COFF coalesces these definitions across translation units, including
 * standalone PAL/shim consumers that do not link the bridge. */
__declspec(selectany) SRWLOCK mb_os_cursor_lock = SRWLOCK_INIT;
static inline intptr_t mb_os_fd_handle(int fd);
#endif

static inline bool mb_os_write_stream(FILE *stream, const void *data, size_t len, MbOsErr *err_out) {
    size_t done = 0u;
    MbOsErr result = MB_OS_OK;
    if (len > 0u && data == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_WINDOWS
    intptr_t osf = mb_os_fd_handle(_fileno(stream));
    bool disk = osf != (intptr_t)-1 && GetFileType((HANDLE)osf) == FILE_TYPE_DISK;
    if (disk) { AcquireSRWLockShared(&mb_os_cursor_lock); }
#endif
    while (done < len) {
        size_t written;
        int saved;
        size_t chunk = len - done;
        if (chunk > (size_t)INT_MAX) { chunk = (size_t)INT_MAX; }
        errno = 0;
        written = fwrite((const unsigned char *)data + done, 1u, chunk, stream);
        saved = errno;
        done += written;
        if (ferror(stream) != 0 || written == 0u) {
            if (saved == EINTR && written < chunk) {
                clearerr(stream);
                continue;
            }
            result = saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO;
            break;
        }
    }
#if MBLAZE_OS_WINDOWS
    if (disk) {
        if (result == MB_OS_OK && len != 0u && fflush(stream) != 0) {
            result = errno != 0 ? mb_os_errno_to_err(errno) : MB_OS_ERR_IO;
        }
        ReleaseSRWLockShared(&mb_os_cursor_lock);
    }
#endif
    mb_os_set_err(err_out, result);
    return result == MB_OS_OK;
}

static inline bool mb_os_write_file_mode(
    const char *path, const void *data, size_t len, const char *mode, MbOsErr *err_out) {
    FILE *f;
    if (path == NULL || path[0] == '\0' || mode == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    if (len > 0u && data == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }

    errno = 0;
    f = mb_os_open_stream(path, mode);
    if (f == NULL) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    if (len > 0u) {
        /* Avoid a deferred, non-retryable flush on fclose after EINTR. */
        if (setvbuf(f, NULL, _IONBF, 0u) != 0) {
            (void)fclose(f);
            mb_os_set_err(err_out, MB_OS_ERR_IO);
            return false;
        }
        if (!mb_os_write_stream(f, data, len, err_out)) {
            int saved = errno;
            (void)fclose(f);
            errno = saved;
            return false;
        }
    }
    if (fclose(f) != 0) {
        int saved = errno;
        mb_os_set_err(err_out, saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO);
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
}

static inline bool mb_os_write_file(const char *path, const void *data, size_t len, MbOsErr *err_out) {
    return mb_os_write_file_mode(path, data, len, "wb", err_out);
}

static inline bool mb_os_append_file(const char *path, const void *data, size_t len, MbOsErr *err_out) {
    return mb_os_write_file_mode(path, data, len, "ab", err_out);
}

static inline bool mb_os_write_file_executable(
    const char *path, const void *data, size_t len, MbOsErr *err_out) {
    if (!mb_os_write_file(path, data, len, err_out)) {
        return false;
    }
#if MBLAZE_OS_POSIX
    int rc;
    do {
        rc = chmod(path, (mode_t)0755);
    } while (rc < 0 && errno == EINTR);
    if (rc != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
#endif
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
}

static inline bool mb_os_remove_file(const char *path, MbOsErr *err_out) {
    if (path == NULL || path[0] == '\0') {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    errno = 0;
#if MBLAZE_OS_POSIX
    /* Rust remove_file must never delete a directory, even an empty one. */
    if (unlink(path) != 0) {
#else
    if (remove(path) != 0) {
#endif
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
}

static inline bool mb_os_rename(const char *old_path, const char *new_path, MbOsErr *err_out) {
    if (old_path == NULL || old_path[0] == '\0' || new_path == NULL || new_path[0] == '\0') {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_WINDOWS
    if (!MoveFileExA(old_path, new_path, MOVEFILE_REPLACE_EXISTING)) {
        mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#else
    errno = 0;
    if (rename(old_path, new_path) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#endif
}

/* -------------------------------------------------------------------------
 * Low-level fd I/O (open, close, pread, pwrite, fsync, stdout/stderr)
 * ------------------------------------------------------------------------- */

static inline bool mb_os_open_read(const char *path, int *fd_out, MbOsErr *err_out) {
    if (fd_out != NULL) {
        *fd_out = -1;
    }
    if (path == NULL || path[0] == '\0' || fd_out == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    {
        int fd = mb_os_open_cloexec(path, O_RDONLY, (mode_t)0);
        if (fd < 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        *fd_out = fd;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        HANDLE h = CreateFileA(
            path,
            GENERIC_READ,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            NULL,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL,
            NULL
        );
        int fd;
        if (h == INVALID_HANDLE_VALUE) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        fd = _open_osfhandle((intptr_t)h, _O_RDONLY | _O_BINARY | _O_NOINHERIT);
        if (fd < 0) {
            int saved = errno;
            CloseHandle(h);
            errno = saved;
            mb_os_set_err(err_out, saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO);
            return false;
        }
        *fd_out = fd;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_open_write_create(
    const char *path, uint32_t mode, int *fd_out, MbOsErr *err_out) {
    if (fd_out != NULL) {
        *fd_out = -1;
    }
    if (path == NULL || path[0] == '\0' || fd_out == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    {
        int fd = mb_os_open_cloexec(path, O_WRONLY | O_CREAT | O_TRUNC, (mode_t)(mode & 07777u));
        if (fd < 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        *fd_out = fd;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        HANDLE h;
        int fd;
        (void)mode;
        h = CreateFileA(
            path,
            GENERIC_WRITE | GENERIC_READ,
            FILE_SHARE_READ,
            NULL,
            CREATE_ALWAYS,
            FILE_ATTRIBUTE_NORMAL,
            NULL
        );
        if (h == INVALID_HANDLE_VALUE) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        fd = _open_osfhandle((intptr_t)h, _O_RDWR | _O_BINARY | _O_NOINHERIT);
        if (fd < 0) {
            int saved = errno;
            CloseHandle(h);
            errno = saved;
            mb_os_set_err(err_out, saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO);
            return false;
        }
        *fd_out = fd;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    (void)mode;
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

#if MBLAZE_OS_WINDOWS
#if defined(_MSC_VER)
/* Let the UCRT report EBADF to the caller instead of terminating. */
static inline void __cdecl mb_os_invalid_fd(const wchar_t *expr, const wchar_t *fn,
                                            const wchar_t *file, unsigned int line,
                                            uintptr_t reserved) {
    (void)expr; (void)fn; (void)file; (void)line; (void)reserved;
}
#define MB_OS_FD_CALL(result, call) do {                                      \
    _invalid_parameter_handler previous =                                    \
        _set_thread_local_invalid_parameter_handler(mb_os_invalid_fd);        \
    int saved_errno;                                                         \
    (result) = (call);                                                       \
    saved_errno = errno;                                                     \
    _set_thread_local_invalid_parameter_handler(previous);                    \
    errno = saved_errno;                                                      \
} while (0)
#else
#define MB_OS_FD_CALL(result, call) ((result) = (call))
#endif

static inline intptr_t mb_os_fd_handle(int fd) {
    intptr_t osf;
    MB_OS_FD_CALL(osf, _get_osfhandle(fd));
    /* A detached standard stream may also return _NO_CONSOLE_FILENO. */
    if (osf == (intptr_t)-1 || osf == (intptr_t)-2) {
        errno = EBADF;
        return (intptr_t)-1;
    }
    return osf;
}

static inline int mb_os_fd_close(int fd) {
    int rc;
    AcquireSRWLockExclusive(&mb_os_cursor_lock);
    MB_OS_FD_CALL(rc, _close(fd));
    ReleaseSRWLockExclusive(&mb_os_cursor_lock);
    return rc;
}

static inline int mb_os_fd_transfer(int fd, void *dst, const void *src, unsigned int len) {
    intptr_t osf = mb_os_fd_handle(fd);
    bool disk;
    int n;
    if (osf == (intptr_t)-1) { return -1; }
    /* A pipe may block indefinitely waiting for its peer. */
    disk = GetFileType((HANDLE)osf) == FILE_TYPE_DISK;
    if (disk) { AcquireSRWLockShared(&mb_os_cursor_lock); }
    MB_OS_FD_CALL(n, dst != NULL ? _read(fd, dst, len) : _write(fd, src, len));
    if (disk) { ReleaseSRWLockShared(&mb_os_cursor_lock); }
    return n;
}
#undef MB_OS_FD_CALL
#endif

static inline bool mb_os_close(int fd, MbOsErr *err_out) {
#if MBLAZE_OS_POSIX
    if (fd < 0) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    errno = 0;
    /* Retrying close can close a descriptor reused by another thread. */
    if (close(fd) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    if (fd < 0) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    errno = 0;
    if (mb_os_fd_close(fd) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#else
    (void)fd;
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

#if MBLAZE_OS_WINDOWS
/* Synchronous disk handles can advance the cursor even with OVERLAPPED.
 * Wait for pending operations before releasing the stack OVERLAPPED. */
static inline DWORD mb_os_handle_transfer_at(HANDLE h, void *dst, const void *src, size_t len,
                                      uint64_t offset, size_t *count) {
    OVERLAPPED ov;
    LARGE_INTEGER zero, cursor;
    DWORD chunk = (len > (size_t)INT_MAX) ? (DWORD)INT_MAX : (DWORD)len;
    DWORD done = 0u;
    DWORD e = ERROR_SUCCESS;
    if (GetFileType(h) != FILE_TYPE_DISK) { return ERROR_NOT_SUPPORTED; }
    memset(&ov, 0, sizeof(ov));
    ov.Offset = (DWORD)(offset & UINT64_C(0xFFFFFFFF));
    ov.OffsetHigh = (DWORD)(offset >> 32u);
    ov.hEvent = CreateEventW(NULL, TRUE, FALSE, NULL);
    if (ov.hEvent == NULL) { return GetLastError(); }
    zero.QuadPart = 0;
    AcquireSRWLockExclusive(&mb_os_cursor_lock);
    if (!SetFilePointerEx(h, zero, &cursor, FILE_CURRENT)) {
        e = GetLastError();
    } else {
        BOOL ok = dst != NULL ? ReadFile(h, dst, chunk, &done, &ov)
                              : WriteFile(h, src, chunk, &done, &ov);
        if (!ok) {
            e = GetLastError();
            if (e == ERROR_IO_PENDING) {
                e = GetOverlappedResult(h, &ov, &done, TRUE) ? ERROR_SUCCESS : GetLastError();
            }
            if (dst != NULL && e == ERROR_HANDLE_EOF) {
                done = 0u;
                e = ERROR_SUCCESS;
            }
        }
        if (!SetFilePointerEx(h, cursor, NULL, FILE_BEGIN) && e == ERROR_SUCCESS) {
            e = GetLastError();
        }
    }
    ReleaseSRWLockExclusive(&mb_os_cursor_lock);
    if (!CloseHandle(ov.hEvent) && e == ERROR_SUCCESS) {
        e = GetLastError();
    }
    if (e == ERROR_SUCCESS && count != NULL) { *count = (size_t)done; }
    return e;
}

static inline DWORD mb_os_transfer_at(int fd, void *dst, const void *src, size_t len,
                                      uint64_t offset, size_t *count) {
    HANDLE process = GetCurrentProcess();
    HANDLE h = NULL;
    intptr_t osf;
    DWORD e = ERROR_SUCCESS;
    /* Pin the file before allowing close to recycle its handle. */
    AcquireSRWLockShared(&mb_os_cursor_lock);
    osf = mb_os_fd_handle(fd);
    if (osf == (intptr_t)-1) {
        e = ERROR_INVALID_HANDLE;
    } else if (!DuplicateHandle(process, (HANDLE)osf, process, &h, 0u, FALSE, DUPLICATE_SAME_ACCESS)) {
        e = GetLastError();
    }
    ReleaseSRWLockShared(&mb_os_cursor_lock);
    if (e != ERROR_SUCCESS) { return e; }
    e = mb_os_handle_transfer_at(h, dst, src, len, offset, count);
    if (!CloseHandle(h) && e == ERROR_SUCCESS) { e = GetLastError(); }
    return e;
}
#endif

static inline bool mb_os_pread(
    int fd, void *buf, size_t len, uint64_t offset, size_t *nread_out, MbOsErr *err_out) {
    if (nread_out != NULL) {
        *nread_out = 0u;
    }
    if (len == 0u) {
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
    if (buf == NULL || fd < 0) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    if (offset > (uint64_t)INT64_MAX) {
        mb_os_set_err(err_out, MB_OS_ERR_RANGE);
        return false;
    }
#if MBLAZE_OS_POSIX
    {
        ssize_t n;
        if (sizeof(off_t) < sizeof(int64_t) && offset > INT32_MAX) {
            mb_os_set_err(err_out, MB_OS_ERR_RANGE);
            return false;
        }
        if (len > (size_t)INT_MAX) { len = (size_t)INT_MAX; }
        do {
            errno = 0;
            n = pread(fd, buf, len, (off_t)offset);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        if (nread_out != NULL) {
            *nread_out = (size_t)n;
        }
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        DWORD e = mb_os_transfer_at(fd, buf, NULL, len, offset, nread_out);
        if (e != ERROR_SUCCESS) { SetLastError(e); }
        mb_os_set_err(err_out, mb_os_winerr_to_err(e));
        return e == ERROR_SUCCESS;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_pwrite(
    int fd, const void *buf, size_t len, uint64_t offset, size_t *nwritten_out, MbOsErr *err_out) {
    if (nwritten_out != NULL) {
        *nwritten_out = 0u;
    }
    if (len == 0u) {
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
    if (buf == NULL || fd < 0) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    if (offset > (uint64_t)INT64_MAX) {
        mb_os_set_err(err_out, MB_OS_ERR_RANGE);
        return false;
    }
#if MBLAZE_OS_POSIX
    {
        ssize_t n;
        if (sizeof(off_t) < sizeof(int64_t) && offset > INT32_MAX) {
            mb_os_set_err(err_out, MB_OS_ERR_RANGE);
            return false;
        }
        if (len > (size_t)INT_MAX) { len = (size_t)INT_MAX; }
        do {
            errno = 0;
            n = pwrite(fd, buf, len, (off_t)offset);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        if (nwritten_out != NULL) {
            *nwritten_out = (size_t)n;
        }
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        DWORD e = mb_os_transfer_at(fd, NULL, buf, len, offset, nwritten_out);
        if (e != ERROR_SUCCESS) { SetLastError(e); }
        mb_os_set_err(err_out, mb_os_winerr_to_err(e));
        return e == ERROR_SUCCESS;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_fsync(int fd, MbOsErr *err_out) {
#if MBLAZE_OS_POSIX
    if (fd < 0) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    int rc;
    do {
        rc = fsync(fd);
    } while (rc < 0 && errno == EINTR);
    if (rc != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    {
        intptr_t osf;
        if (fd < 0) {
            mb_os_set_err(err_out, MB_OS_ERR_INVALID);
            return false;
        }
        osf = mb_os_fd_handle(fd);
        if (osf == -1) {
            mb_os_set_err(err_out, MB_OS_ERR_INVALID);
            return false;
        }
        if (!FlushFileBuffers((HANDLE)osf)) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    (void)fd;
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_write_stdout(const void *data, size_t len, MbOsErr *err_out) {
    return mb_os_write_stream(stdout, data, len, err_out);
}

static inline bool mb_os_write_stderr(const void *data, size_t len, MbOsErr *err_out) {
    return mb_os_write_stream(stderr, data, len, err_out);
}

/* -------------------------------------------------------------------------
 * Stat, directories, and path inspection
 * ------------------------------------------------------------------------- */

typedef enum MbOsFileKind {
    MB_OS_FILE_UNKNOWN = 0,
    MB_OS_FILE_REGULAR = 1,
    MB_OS_FILE_DIR = 2,
    MB_OS_FILE_SYMLINK = 3,
    MB_OS_FILE_OTHER = 4
} MbOsFileKind;

typedef struct MbOsStat {
    uint64_t size;
    uint64_t mtime_ns;
    uint32_t mode;
    MbOsFileKind kind;
    bool exists;
} MbOsStat;

#if MBLAZE_OS_POSIX
static inline void mb_os_fill_stat(const struct stat *st, MbOsStat *out) {
    out->size = (st->st_size > 0) ? (uint64_t)st->st_size : UINT64_C(0);
    out->mode = (uint32_t)(st->st_mode & 07777u);
    out->exists = true;
    if (S_ISREG(st->st_mode)) {
        out->kind = MB_OS_FILE_REGULAR;
    } else if (S_ISDIR(st->st_mode)) {
        out->kind = MB_OS_FILE_DIR;
#if defined(S_ISLNK)
    } else if (S_ISLNK(st->st_mode)) {
        out->kind = MB_OS_FILE_SYMLINK;
#endif
    } else {
        out->kind = MB_OS_FILE_OTHER;
    }
#if defined(__APPLE__)
    out->mtime_ns = st->st_mtimespec.tv_sec < 0 ? 0u :
        mb_os_ns((uint64_t)st->st_mtimespec.tv_sec, (uint64_t)st->st_mtimespec.tv_nsec);
#elif (defined(_POSIX_C_SOURCE) && _POSIX_C_SOURCE >= 200809L) || defined(_GNU_SOURCE) || defined(_DEFAULT_SOURCE)
    out->mtime_ns = st->st_mtim.tv_sec < 0 ? 0u :
        mb_os_ns((uint64_t)st->st_mtim.tv_sec, (uint64_t)st->st_mtim.tv_nsec);
#else
    out->mtime_ns = st->st_mtime < 0 ? 0u : mb_os_ns((uint64_t)st->st_mtime, 0u);
#endif
}
#endif /* MBLAZE_OS_POSIX */

#if MBLAZE_OS_WINDOWS
static inline uint64_t mb_os_filetime_to_unix_ns(FILETIME ft) {
    uint64_t ticks = (((uint64_t)ft.dwHighDateTime) << 32u) | (uint64_t)ft.dwLowDateTime;
    return mb_os_filetime_ns(ticks);
}

static inline void mb_os_fill_win_attrs(
    DWORD attrs, uint64_t size, FILETIME mtime, bool is_symlink, MbOsStat *out) {
    out->size = size;
    out->mtime_ns = mb_os_filetime_to_unix_ns(mtime);
    out->exists = true;
    if (is_symlink) {
        out->kind = MB_OS_FILE_SYMLINK;
        out->mode = 0777u;
    } else if ((attrs & FILE_ATTRIBUTE_DIRECTORY) != 0u) {
        out->kind = MB_OS_FILE_DIR;
        out->mode = 0755u;
    } else {
        out->kind = MB_OS_FILE_REGULAR;
        out->mode = ((attrs & FILE_ATTRIBUTE_READONLY) != 0u) ? 0444u : 0644u;
    }
}
#endif /* MBLAZE_OS_WINDOWS */

static inline bool mb_os_stat(const char *path, MbOsStat *out, MbOsErr *err_out) {
    if (out != NULL) {
        memset(out, 0, sizeof(*out));
    }
    if (path == NULL || path[0] == '\0' || out == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    {
        struct stat st;
        int rc;
        do {
            rc = stat(path, &st);
        } while (rc < 0 && errno == EINTR);
        if (rc != 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        mb_os_fill_stat(&st, out);
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        /* Open target (following symlinks, including directories via FILE_FLAG_BACKUP_SEMANTICS). */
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
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        if (!GetFileInformationByHandle(h, &info)) {
            DWORD e = GetLastError();
            CloseHandle(h);
            mb_os_set_err(err_out, mb_os_winerr_to_err(e));
            return false;
        }
        if (!CloseHandle(h)) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        mb_os_fill_win_attrs(
            info.dwFileAttributes,
            (((uint64_t)info.nFileSizeHigh) << 32u) | (uint64_t)info.nFileSizeLow,
            info.ftLastWriteTime,
            false,
            out
        );
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_lstat(const char *path, MbOsStat *out, MbOsErr *err_out) {
    if (out != NULL) {
        memset(out, 0, sizeof(*out));
    }
    if (path == NULL || path[0] == '\0' || out == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    {
        struct stat st;
        int rc;
        do {
            rc = lstat(path, &st);
        } while (rc < 0 && errno == EINTR);
        if (rc != 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        mb_os_fill_stat(&st, out);
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        WIN32_FILE_ATTRIBUTE_DATA fad;
        bool is_symlink = false;
        if (!GetFileAttributesExA(path, GetFileExInfoStandard, &fad)) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        if ((fad.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) != 0u) {
            WIN32_FIND_DATAA fd;
            HANDLE fh = FindFirstFileA(path, &fd);
            if (fh == INVALID_HANDLE_VALUE) {
                mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
                return false;
            }
            /* All name-surrogate reparse tags can redirect directory walks. */
            is_symlink = (fd.dwReserved0 & UINT32_C(0x20000000)) != 0u;
            if (!FindClose(fh)) {
                mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
                return false;
            }
        }
        mb_os_fill_win_attrs(
            fad.dwFileAttributes,
            (((uint64_t)fad.nFileSizeHigh) << 32u) | (uint64_t)fad.nFileSizeLow,
            fad.ftLastWriteTime,
            is_symlink,
            out
        );
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_exists(const char *path) {
    MbOsStat st;
    return mb_os_stat(path, &st, NULL) && st.exists;
}

static inline bool mb_os_is_file(const char *path) {
    MbOsStat st;
    return mb_os_stat(path, &st, NULL) && st.kind == MB_OS_FILE_REGULAR;
}

static inline bool mb_os_is_dir(const char *path) {
    MbOsStat st;
    return mb_os_stat(path, &st, NULL) && st.kind == MB_OS_FILE_DIR;
}

static inline bool mb_os_mkdir(const char *path, uint32_t mode, MbOsErr *err_out) {
    if (path == NULL || path[0] == '\0') {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    errno = 0;
    if (mkdir(path, (mode_t)(mode & 07777u)) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    (void)mode;
    errno = 0;
    if (_mkdir(path) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#else
    (void)mode;
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_mkdir_all(const char *path, uint32_t mode, MbOsErr *err_out) {
    size_t len;
    char *tmp;
    size_t i;
    size_t start_i = 1u;

    if (path == NULL || path[0] == '\0') {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if !MBLAZE_OS_POSIX && !MBLAZE_OS_WINDOWS
    (void)mode;
    (void)start_i;
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#else
    len = strlen(path);
    tmp = (char *)malloc(len + 1u);
    if (tmp == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_NO_MEM);
        return false;
    }
    memcpy(tmp, path, len + 1u);

#if MBLAZE_OS_WINDOWS
    /* Strip trailing slashes except root ("/", "\", or "X:/"). */
    while (len > 1u && (tmp[len - 1u] == '/' || tmp[len - 1u] == '\\')) {
        if (len == 3u && tmp[1] == ':') {
            break;
        }
        tmp[len - 1u] = '\0';
        len -= 1u;
    }
    if (len >= 2u && tmp[1] == ':') {
        start_i = (len >= 3u && (tmp[2] == '/' || tmp[2] == '\\')) ? 3u : 2u;
    } else if (len >= 2u && (tmp[0] == '/' || tmp[0] == '\\') && (tmp[1] == '/' || tmp[1] == '\\')) {
        /* Skip UNC \\server\share prefix before creating subdirectories. */
        size_t p = 2u;
        while (p < len && tmp[p] != '/' && tmp[p] != '\\') {
            ++p;
        }
        while (p < len && (tmp[p] == '/' || tmp[p] == '\\')) {
            ++p;
        }
        while (p < len && tmp[p] != '/' && tmp[p] != '\\') {
            ++p;
        }
        while (p < len && (tmp[p] == '/' || tmp[p] == '\\')) {
            ++p;
        }
        start_i = (p <= len) ? p : len;
    }
#else
    /* Strip trailing slashes (except root "/"). */
    while (len > 1u && tmp[len - 1u] == '/') {
        tmp[len - 1u] = '\0';
        len -= 1u;
    }
#endif

    for (i = start_i; i <= len; ++i) {
        bool is_sep = (tmp[i] == '/' || tmp[i] == '\0');
#if MBLAZE_OS_WINDOWS
        if (tmp[i] == '\\') {
            is_sep = true;
        }
#endif
        if (is_sep) {
            char saved = tmp[i];
            MbOsErr e = MB_OS_OK;
            tmp[i] = '\0';
            if (tmp[0] != '\0' && !mb_os_mkdir(tmp, mode, &e)) {
                if (e != MB_OS_ERR_ALREADY_EXISTS || !mb_os_is_dir(tmp)) {
                    free(tmp);
                    mb_os_set_err(err_out, e == MB_OS_ERR_ALREADY_EXISTS ? MB_OS_ERR_NOT_DIR : e);
                    return false;
                }
            }
            tmp[i] = saved;
        }
    }

    free(tmp);
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#endif
}

static inline bool mb_os_rmdir(const char *path, MbOsErr *err_out) {
    if (path == NULL || path[0] == '\0') {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    errno = 0;
    if (rmdir(path) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    errno = 0;
    if (_rmdir(path) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_getcwd(char *buf, size_t buf_len, size_t *out_len, MbOsErr *err_out) {
    if (out_len != NULL) {
        *out_len = 0u;
    }
    if (buf == NULL || buf_len == 0u) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    errno = 0;
    if (getcwd(buf, buf_len) == NULL) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    if (out_len != NULL) {
        *out_len = strlen(buf);
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    {
        int cap = (buf_len > (size_t)INT_MAX) ? INT_MAX : (int)buf_len;
        errno = 0;
        if (_getcwd(buf, cap) == NULL) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        if (out_len != NULL) {
            *out_len = strlen(buf);
        }
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

/* -------------------------------------------------------------------------
 * Memory mapping (read-only file mmap & anonymous rw mmap)
 * ------------------------------------------------------------------------- */

typedef struct MbOsMmap {
    void *ptr;
    size_t len;
    bool is_mapped;
    bool is_file_view;
} MbOsMmap;

static inline MbOsMmap mb_os_mmap_empty(void) {
    MbOsMmap m;
    m.ptr = NULL;
    m.len = 0u;
    m.is_mapped = false;
    m.is_file_view = false;
    return m;
}

static inline size_t mb_os_page_size(void) {
#if MBLAZE_OS_POSIX
    long ps = sysconf(_SC_PAGESIZE);
    if (ps > 0L) {
        return (size_t)ps;
    }
#elif MBLAZE_OS_WINDOWS
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    if (si.dwPageSize > 0u) {
        return (size_t)si.dwPageSize;
    }
#endif
    return 4096u;
}

#if MBLAZE_OS_POSIX
static inline void *mb_os_map_nonnull(size_t len, int prot, int flags, int fd) {
    void *addr;
    do {
        addr = mmap(NULL, len, prot, flags, fd, (off_t)0);
    } while (addr == MAP_FAILED && errno == EINTR);
    /* Address zero is legal for mmap but cannot back a C byte slice. */
    if (addr == NULL) {
        if (munmap(addr, len) == 0) { errno = ENOMEM; }
        return MAP_FAILED;
    }
    return addr;
}
#endif

static inline bool mb_os_mmap_file_ro(const char *path, MbOsMmap *out, MbOsErr *err_out) {
    if (out != NULL) {
        *out = mb_os_mmap_empty();
    }
    if (path == NULL || path[0] == '\0' || out == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    {
        int fd = -1;
        struct stat st;
        size_t sz;
        void *addr;

        if (!mb_os_open_read(path, &fd, err_out)) {
            return false;
        }
        int rc;
        do {
            rc = fstat(fd, &st);
        } while (rc < 0 && errno == EINTR);
        if (rc != 0) {
            int saved = errno;
            (void)close(fd);
            errno = saved;
            mb_os_set_err(err_out, mb_os_errno_to_err(saved));
            return false;
        }
        if (S_ISDIR(st.st_mode)) {
            (void)close(fd);
            mb_os_set_err(err_out, MB_OS_ERR_IS_DIR);
            return false;
        }
        if (st.st_size <= 0) {
            if (!mb_os_close(fd, err_out)) { return false; }
            *out = mb_os_mmap_empty();
            mb_os_set_err(err_out, MB_OS_OK);
            return true;
        }
        if ((uint64_t)st.st_size > (uint64_t)SIZE_MAX) {
            (void)close(fd);
            mb_os_set_err(err_out, MB_OS_ERR_RANGE);
            return false;
        }
        sz = (size_t)st.st_size;
        addr = mb_os_map_nonnull(sz, PROT_READ, MAP_PRIVATE, fd);
        if (addr == MAP_FAILED) {
            int saved = errno;
            (void)close(fd);
            errno = saved;
            mb_os_set_err(err_out, mb_os_errno_to_err(saved));
            return false;
        }
        if (!mb_os_close(fd, err_out)) {
            int saved = errno;
            (void)munmap(addr, sz);
            errno = saved;
            return false;
        }
        out->ptr = addr;
        out->len = sz;
        out->is_mapped = true;
        out->is_file_view = true;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        DWORD attrs = GetFileAttributesA(path);
        HANDLE file;
        LARGE_INTEGER fsz;
        HANDLE mapping;
        void *view;
        DWORD status;

        if (attrs == INVALID_FILE_ATTRIBUTES) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        if ((attrs & FILE_ATTRIBUTE_DIRECTORY) != 0u) {
            mb_os_set_err(err_out, MB_OS_ERR_IS_DIR);
            return false;
        }
        file = CreateFileA(
            path,
            GENERIC_READ,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            NULL,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL,
            NULL
        );
        if (file == INVALID_HANDLE_VALUE) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        if (!GetFileSizeEx(file, &fsz)) {
            DWORD e = GetLastError();
            CloseHandle(file);
            SetLastError(e);
            mb_os_set_err(err_out, mb_os_winerr_to_err(e));
            return false;
        }
        if (fsz.QuadPart <= 0) {
            if (!CloseHandle(file)) {
                mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
                return false;
            }
            *out = mb_os_mmap_empty();
            mb_os_set_err(err_out, MB_OS_OK);
            return true;
        }
        if ((uint64_t)fsz.QuadPart > (uint64_t)SIZE_MAX) {
            CloseHandle(file);
            mb_os_set_err(err_out, MB_OS_ERR_RANGE);
            return false;
        }
        mapping = CreateFileMappingA(file, NULL, PAGE_READONLY, 0u, 0u, NULL);
        if (mapping == NULL) {
            DWORD e = GetLastError();
            CloseHandle(file);
            SetLastError(e);
            mb_os_set_err(err_out, mb_os_winerr_to_err(e));
            return false;
        }
        /* Reject a section shorter than the measured length after a concurrent shrink. */
        view = MapViewOfFile(mapping, FILE_MAP_READ, 0u, 0u, (SIZE_T)fsz.QuadPart);
        status = view == NULL ? GetLastError() : ERROR_SUCCESS;
        if (!CloseHandle(mapping) && status == ERROR_SUCCESS) { status = GetLastError(); }
        if (!CloseHandle(file) && status == ERROR_SUCCESS) { status = GetLastError(); }
        if (status != ERROR_SUCCESS) {
            if (view != NULL) { (void)UnmapViewOfFile(view); }
            SetLastError(status);
            mb_os_set_err(err_out, mb_os_winerr_to_err(status));
            return false;
        }
        out->ptr = view;
        out->len = (size_t)fsz.QuadPart;
        out->is_mapped = true;
        out->is_file_view = true;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_mmap_anon_rw(size_t len, MbOsMmap *out, MbOsErr *err_out) {
    if (out != NULL) {
        *out = mb_os_mmap_empty();
    }
    if (out == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    if (len == 0u) {
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#if MBLAZE_OS_POSIX
    {
        int flags = MAP_PRIVATE;
        void *addr;
#if defined(MAP_ANONYMOUS)
        flags |= MAP_ANONYMOUS;
#elif defined(MAP_ANON)
        flags |= MAP_ANON;
#else
        mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
        return false;
#endif
        addr = mb_os_map_nonnull(len, PROT_READ | PROT_WRITE, flags, -1);
        if (addr == MAP_FAILED) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        out->ptr = addr;
        out->len = len;
        out->is_mapped = true;
        out->is_file_view = false;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#elif MBLAZE_OS_WINDOWS
    {
        void *addr = VirtualAlloc(NULL, len, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
        if (addr == NULL) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        out->ptr = addr;
        out->len = len;
        out->is_mapped = true;
        out->is_file_view = false;
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_munmap(MbOsMmap *m, MbOsErr *err_out) {
    if (m == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    if (!m->is_mapped || m->len == 0u) {
        *m = mb_os_mmap_empty();
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#if MBLAZE_OS_POSIX
    errno = 0;
    if (munmap(m->ptr, m->len) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    *m = mb_os_mmap_empty();
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    {
        BOOL ok = m->is_file_view ? UnmapViewOfFile(m->ptr) : VirtualFree(m->ptr, 0u, MEM_RELEASE);
        if (!ok) {
            mb_os_set_err(err_out, mb_os_winerr_to_err(GetLastError()));
            return false;
        }
        *m = mb_os_mmap_empty();
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

/* -------------------------------------------------------------------------
 * Environment variables, CLI args, process exit, and monotonic clock
 * ------------------------------------------------------------------------- */

static inline const char *mb_os_getenv(const char *name) {
    if (name == NULL || name[0] == '\0') {
        return NULL;
    }
    return getenv(name);
}

static inline bool mb_os_setenv(
    const char *name, const char *value, bool overwrite, MbOsErr *err_out) {
    if (name == NULL || name[0] == '\0' || strchr(name, '=') != NULL || value == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    errno = 0;
    if (setenv(name, value, overwrite ? 1 : 0) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    if (!overwrite && getenv(name) != NULL) {
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
    int rc = _putenv_s(name, value);
    if (rc != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(rc));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#else
    (void)overwrite;
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_unsetenv(const char *name, MbOsErr *err_out) {
    if (name == NULL || name[0] == '\0' || strchr(name, '=') != NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if MBLAZE_OS_POSIX
    errno = 0;
    if (unsetenv(name) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#elif MBLAZE_OS_WINDOWS
    int rc = _putenv_s(name, "");
    if (rc != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(rc));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
#else
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

typedef struct MbOsArgs {
    int argc;
    const char *const *argv;
} MbOsArgs;

static inline MbOsArgs mb_os_args_from(int argc, const char *const *argv) {
    MbOsArgs a;
    a.argc = (argc > 0 && argv != NULL) ? argc : 0;
    a.argv = (argc > 0 && argv != NULL) ? argv : NULL;
    return a;
}

static inline size_t mb_os_args_count(const MbOsArgs *args) {
    if (args == NULL || args->argc <= 0 || args->argv == NULL) {
        return 0u;
    }
    return (size_t)args->argc;
}

static inline const char *mb_os_args_get(const MbOsArgs *args, size_t idx) {
    if (args == NULL || args->argc <= 0 || args->argv == NULL) {
        return NULL;
    }
    if (idx >= (size_t)args->argc) {
        return NULL;
    }
    return args->argv[idx];
}

/* Generated shards share the slot initialized by the entry point. */
#ifdef MBLAZE_SHARDED
extern MbOsArgs mb_os_process_args;
#define MBLAZE_DEFINE_OS_STATE MbOsArgs mb_os_process_args;
#endif
static inline MbOsArgs *mb_os_process_args_slot(void) {
#ifdef MBLAZE_SHARDED
    return &mb_os_process_args;
#else
    static MbOsArgs slot = { 0, NULL };
    return &slot;
#endif
}

static inline void mb_os_args_init(int argc, const char *const *argv) {
    *mb_os_process_args_slot() = mb_os_args_from(argc, argv);
}

static inline size_t mb_os_process_argc(void) {
    return mb_os_args_count(mb_os_process_args_slot());
}

static inline const char *mb_os_process_argv(size_t idx) {
    return mb_os_args_get(mb_os_process_args_slot(), idx);
}

static inline void mb_os_exit(int code) {
    exit(code);
}

static inline void mb_os_abort(void) {
    abort();
}

static inline uint64_t mb_os_monotonic_ns(void) {
#if MBLAZE_OS_POSIX && defined(CLOCK_MONOTONIC)
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0) {
        return mb_os_ns((uint64_t)ts.tv_sec, (uint64_t)ts.tv_nsec);
    }
#elif MBLAZE_OS_WINDOWS
    LARGE_INTEGER counter;
    LARGE_INTEGER freq;
    if (QueryPerformanceCounter(&counter) &&
        QueryPerformanceFrequency(&freq) &&
        counter.QuadPart >= 0 &&
        freq.QuadPart > 0) {
        return mb_os_ticks_ns((uint64_t)counter.QuadPart, (uint64_t)freq.QuadPart);
    }
#endif
    {
        clock_t c = clock();
        if (c > (clock_t)0) {
            return mb_os_ticks_ns((uint64_t)c, (uint64_t)CLOCKS_PER_SEC);
        }
        return UINT64_C(0);
    }
}

static inline uint64_t mb_os_monotonic_elapsed_ns(uint64_t start_ns) {
    uint64_t now = mb_os_monotonic_ns();
    return (now >= start_ns) ? (now - start_ns) : UINT64_C(0);
}

static inline uint64_t mb_os_realtime_ns(void) {
#if MBLAZE_OS_POSIX && defined(CLOCK_REALTIME)
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0) {
        return mb_os_ns((uint64_t)ts.tv_sec, (uint64_t)ts.tv_nsec);
    }
#elif MBLAZE_OS_WINDOWS
    {
        FILETIME ft;
        GetSystemTimeAsFileTime(&ft);
        return mb_os_filetime_to_unix_ns(ft);
    }
#endif
    {
        time_t t = time(NULL);
        if (t > (time_t)0) {
            return mb_os_ns((uint64_t)t, 0u);
        }
        return UINT64_C(0);
    }
}

#endif /* MBLAZE_OS_SHIM_H */
