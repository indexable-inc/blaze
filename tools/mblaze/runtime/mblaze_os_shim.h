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
 * NOTE: On Linux glibc under strict `-std=c99`, include this header before
 * `<stdlib.h>` / `<stdio.h>` or pass `-D_POSIX_C_SOURCE=200809L` so POSIX
 * prototypes (`setenv`, `clock_gettime`, `mmap`, `pread`, etc.) are exposed.
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif

#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__unix__) || defined(__APPLE__) || defined(__linux__) || defined(_POSIX_VERSION)
#define MBLAZE_OS_POSIX 1
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#else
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
        case ERANGE: return MB_OS_ERR_RANGE;
        default:     return MB_OS_ERR_IO;
    }
}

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
    f = fopen(path, "rb");
    if (f == NULL) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }

    /* Pre-size from fseek when regular file, fall back to growing chunks on pipes. */
    if (fseek(f, 0L, SEEK_END) == 0) {
        long sz = ftell(f);
        if (sz >= 0L && fseek(f, 0L, SEEK_SET) == 0) {
            size_t want = (size_t)sz;
            if (want < SIZE_MAX) {
                buf = (uint8_t *)malloc(want + 1u);
                if (buf == NULL) {
                    (void)fclose(f);
                    mb_os_set_err(err_out, MB_OS_ERR_NO_MEM);
                    return false;
                }
                cap = want + 1u;
            }
        } else {
            (void)fseek(f, 0L, SEEK_SET);
        }
    }

    if (buf == NULL) {
        cap = 4096u;
        buf = (uint8_t *)malloc(cap);
        if (buf == NULL) {
            (void)fclose(f);
            mb_os_set_err(err_out, MB_OS_ERR_NO_MEM);
            return false;
        }
    }

    for (;;) {
        size_t n = fread(chunk, 1u, sizeof(chunk), f);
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
                    free(buf);
                    (void)fclose(f);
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
                int saved = errno;
                free(buf);
                (void)fclose(f);
                mb_os_set_err(err_out, saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO);
                return false;
            }
            break;
        }
    }

    (void)fclose(f);
    buf[len] = (uint8_t)'\0';
    out->data = buf;
    out->len = len;
    out->cap = cap;
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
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
    f = fopen(path, mode);
    if (f == NULL) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    if (len > 0u) {
        size_t written = fwrite(data, 1u, len, f);
        if (written != len) {
            int saved = errno;
            (void)fclose(f);
            mb_os_set_err(err_out, saved != 0 ? mb_os_errno_to_err(saved) : MB_OS_ERR_IO);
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
    errno = 0;
    if (chmod(path, (mode_t)0755) != 0) {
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
    if (remove(path) != 0) {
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
    errno = 0;
    if (rename(old_path, new_path) != 0) {
        mb_os_set_err(err_out, mb_os_errno_to_err(errno));
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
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
        int fd;
        do {
            errno = 0;
            fd = open(path, O_RDONLY);
        } while (fd < 0 && errno == EINTR);
        if (fd < 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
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
        int fd;
        do {
            errno = 0;
            fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, (mode_t)(mode & 07777u));
        } while (fd < 0 && errno == EINTR);
        if (fd < 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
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

static inline bool mb_os_close(int fd, MbOsErr *err_out) {
#if MBLAZE_OS_POSIX
    if (fd < 0) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    errno = 0;
    if (close(fd) != 0) {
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
    errno = 0;
    if (fsync(fd) != 0) {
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

static inline bool mb_os_write_stdout(const void *data, size_t len, MbOsErr *err_out) {
    if (len == 0u) {
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
    if (data == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    if (fwrite(data, 1u, len, stdout) != len) {
        mb_os_set_err(err_out, MB_OS_ERR_IO);
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
}

static inline bool mb_os_write_stderr(const void *data, size_t len, MbOsErr *err_out) {
    if (len == 0u) {
        mb_os_set_err(err_out, MB_OS_OK);
        return true;
    }
    if (data == NULL) {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
    if (fwrite(data, 1u, len, stderr) != len) {
        mb_os_set_err(err_out, MB_OS_ERR_IO);
        return false;
    }
    mb_os_set_err(err_out, MB_OS_OK);
    return true;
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
    out->size = (st->st_size > 0) ? (uint64_t)st->st_size : 0ULL;
    out->mode = (uint32_t)(st->st_mode & 07777u);
    out->exists = true;
    if (S_ISREG(st->st_mode)) {
        out->kind = MB_OS_FILE_REGULAR;
    } else if (S_ISDIR(st->st_mode)) {
        out->kind = MB_OS_FILE_DIR;
    } else if (S_ISLNK(st->st_mode)) {
        out->kind = MB_OS_FILE_SYMLINK;
    } else {
        out->kind = MB_OS_FILE_OTHER;
    }
#if defined(__APPLE__)
    {
        uint64_t sec = (st->st_mtimespec.tv_sec > 0) ? (uint64_t)st->st_mtimespec.tv_sec : 0ULL;
        uint64_t nsec = (st->st_mtimespec.tv_nsec > 0) ? (uint64_t)st->st_mtimespec.tv_nsec : 0ULL;
        out->mtime_ns = sec * 1000000000ULL + nsec;
    }
#else
    {
        uint64_t sec = (st->st_mtim.tv_sec > 0) ? (uint64_t)st->st_mtim.tv_sec : 0ULL;
        uint64_t nsec = (st->st_mtim.tv_nsec > 0) ? (uint64_t)st->st_mtim.tv_nsec : 0ULL;
        out->mtime_ns = sec * 1000000000ULL + nsec;
    }
#endif
}
#endif /* MBLAZE_OS_POSIX */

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
        errno = 0;
        if (stat(path, &st) != 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        mb_os_fill_stat(&st, out);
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
        errno = 0;
        if (lstat(path, &st) != 0) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        mb_os_fill_stat(&st, out);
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

    if (path == NULL || path[0] == '\0') {
        mb_os_set_err(err_out, MB_OS_ERR_INVALID);
        return false;
    }
#if !MBLAZE_OS_POSIX
    (void)mode;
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

    /* Strip trailing slashes (except root "/"). */
    while (len > 1u && tmp[len - 1u] == '/') {
        tmp[len - 1u] = '\0';
        len -= 1u;
    }

    for (i = 1u; i <= len; ++i) {
        if (tmp[i] == '/' || tmp[i] == '\0') {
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
} MbOsMmap;

static inline MbOsMmap mb_os_mmap_empty(void) {
    MbOsMmap m;
    m.ptr = NULL;
    m.len = 0u;
    m.is_mapped = false;
    return m;
}

static inline size_t mb_os_page_size(void) {
#if MBLAZE_OS_POSIX
    long ps = sysconf(_SC_PAGESIZE);
    if (ps > 0L) {
        return (size_t)ps;
    }
#endif
    return 4096u;
}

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
        errno = 0;
        if (fstat(fd, &st) != 0) {
            int saved = errno;
            (void)close(fd);
            mb_os_set_err(err_out, mb_os_errno_to_err(saved));
            return false;
        }
        if (S_ISDIR(st.st_mode)) {
            (void)close(fd);
            mb_os_set_err(err_out, MB_OS_ERR_IS_DIR);
            return false;
        }
        if (st.st_size <= 0) {
            (void)close(fd);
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
        errno = 0;
        addr = mmap(NULL, sz, PROT_READ, MAP_PRIVATE, fd, (off_t)0);
        if (addr == MAP_FAILED) {
            int saved = errno;
            (void)close(fd);
            mb_os_set_err(err_out, mb_os_errno_to_err(saved));
            return false;
        }
        (void)close(fd);
        out->ptr = addr;
        out->len = sz;
        out->is_mapped = true;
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
        errno = 0;
        addr = mmap(NULL, len, PROT_READ | PROT_WRITE, flags, -1, (off_t)0);
        if (addr == MAP_FAILED) {
            mb_os_set_err(err_out, mb_os_errno_to_err(errno));
            return false;
        }
        out->ptr = addr;
        out->len = len;
        out->is_mapped = true;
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
    if (!m->is_mapped || m->ptr == NULL || m->len == 0u) {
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
    if (name == NULL || name[0] == '\0' || value == NULL) {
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
#else
    (void)overwrite;
    mb_os_set_err(err_out, MB_OS_ERR_UNSUPPORTED);
    return false;
#endif
}

static inline bool mb_os_unsetenv(const char *name, MbOsErr *err_out) {
    if (name == NULL || name[0] == '\0') {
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

/* Single-TU process args slot (matches mblaze single-file Stage-1 C output). */
static inline MbOsArgs *mb_os_process_args_slot(void) {
    static MbOsArgs slot = { 0, NULL };
    return &slot;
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
#if MBLAZE_OS_POSIX
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0) {
        return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
    }
#endif
    {
        clock_t c = clock();
        if (c > (clock_t)0) {
            return ((uint64_t)c * 1000000000ULL) / (uint64_t)CLOCKS_PER_SEC;
        }
        return 0ULL;
    }
}

static inline uint64_t mb_os_monotonic_elapsed_ns(uint64_t start_ns) {
    uint64_t now = mb_os_monotonic_ns();
    return (now >= start_ns) ? (now - start_ns) : 0ULL;
}

static inline uint64_t mb_os_realtime_ns(void) {
#if MBLAZE_OS_POSIX
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0) {
        return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
    }
#endif
    {
        time_t t = time(NULL);
        if (t > (time_t)0) {
            return (uint64_t)t * 1000000000ULL;
        }
        return 0ULL;
    }
}

#endif /* MBLAZE_OS_SHIM_H */
