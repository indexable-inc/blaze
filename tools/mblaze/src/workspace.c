#ifndef _WIN32
/* Darwin hides O_NOFOLLOW in its strict POSIX feature set. */
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif
#if !defined(_POSIX_C_SOURCE) || _POSIX_C_SOURCE < 200809L
#undef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#endif

#include "workspace.h"

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <direct.h>
#include <io.h>
#include <fcntl.h>
#else
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

/* =========================================================================
 * Internal Utilities (zero ambient state, strict C99, zero UB)
 * ========================================================================= */

void mb_ws_error_clear(MbWsError *err) {
    if (!err) {
        return;
    }
    err->code = MB_WS_OK;
    err->line = 0u;
    err->path[0] = '\0';
    err->message[0] = '\0';
}

static void mb_ws_set_err(
    MbWsError *err,
    MbWsErrCode code,
    const char *path,
    uint32_t line,
    const char *fmt,
    ...
) {
    va_list ap;
    if (!err) {
        return;
    }
    err->code = code;
    err->line = line;
    if (path) {
        (void)snprintf(err->path, sizeof(err->path), "%s", path);
    } else {
        err->path[0] = '\0';
    }
    va_start(ap, fmt);
    (void)vsnprintf(err->message, sizeof(err->message), fmt, ap);
    va_end(ap);
}

static char *mb_ws_strndup(const char *s, size_t n) {
    if (n == SIZE_MAX || (n && !s)) { return NULL; }
    char *out = (char *)malloc(n + 1u);
    if (!out) {
        return NULL;
    }
    if (n > 0u && s != NULL) {
        memcpy(out, s, n);
    }
    out[n] = '\0';
    return out;
}

static char *mb_ws_strdup(const char *s) {
    if (!s) {
        return mb_ws_strndup("", 0u);
    }
    return mb_ws_strndup(s, strlen(s));
}

static int mb_ws_strcmp(const char *a, const char *b) {
    if (!a) {
        a = "";
    }
    if (!b) {
        b = "";
    }
    return strcmp(a, b);
}

typedef struct MbBuf {
    char *data;
    size_t len;
    size_t cap;
} MbBuf;

static void mb_buf_init(MbBuf *b) {
    b->data = NULL;
    b->len = 0u;
    b->cap = 0u;
}

static void mb_buf_free(MbBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0u;
    b->cap = 0u;
}

static bool mb_buf_reserve(MbBuf *b, size_t extra) {
    size_t need;
    size_t new_cap;
    char *next;
    if (extra >= SIZE_MAX - b->len) {
        return false;
    }
    need = b->len + extra + 1u;
    if (need <= b->cap) {
        return true;
    }
    new_cap = b->cap == 0u ? 128u : b->cap;
    while (new_cap < need) {
        if (new_cap > SIZE_MAX / 2u) {
            new_cap = need;
            break;
        }
        new_cap *= 2u;
    }
    next = (char *)realloc(b->data, new_cap);
    if (!next) {
        return false;
    }
    b->data = next;
    b->cap = new_cap;
    return true;
}

static bool mb_buf_push_char(MbBuf *b, char c) {
    if (!mb_buf_reserve(b, 1u)) {
        return false;
    }
    b->data[b->len++] = c;
    b->data[b->len] = '\0';
    return true;
}

static bool mb_buf_push_mem(MbBuf *b, const char *s, size_t n) {
    if ((n && !s) || !mb_buf_reserve(b, n)) {
        return false;
    }
    if (n > 0u && s != NULL) {
        memcpy(b->data + b->len, s, n);
    }
    b->len += n;
    b->data[b->len] = '\0';
    return true;
}

static bool mb_buf_push_cstr(MbBuf *b, const char *s) {
    if (!s) {
        return true;
    }
    return mb_buf_push_mem(b, s, strlen(s));
}

static bool mb_buf_push_u64(MbBuf *b, uint64_t val) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%llu", (unsigned long long)val);
    if (n < 0 || (size_t)n >= sizeof(tmp)) {
        return false;
    }
    return mb_buf_push_mem(b, tmp, (size_t)n);
}

static bool mb_buf_push_hex64(MbBuf *b, uint64_t val) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%016llx", (unsigned long long)val);
    if (n < 0 || (size_t)n >= sizeof(tmp)) {
        return false;
    }
    return mb_buf_push_mem(b, tmp, (size_t)n);
}

static void *mb_ws_append_slot(void *ptr, size_t count, size_t elem_size) {
    if (count >= SIZE_MAX / elem_size) { return NULL; }
    return realloc(ptr, (count + 1u) * elem_size);
}

static bool mb_strlist_push(char ***list, size_t *count, const char *val) {
    char **next;
    char *copy;
    copy = mb_ws_strdup(val);
    if (!copy) {
        return false;
    }
    next = (char **)mb_ws_append_slot(*list, *count, sizeof(*next));
    if (!next) {
        free(copy);
        return false;
    }
    next[*count] = copy;
    *list = next;
    *count += 1u;
    return true;
}

static bool mb_strlist_contains(char *const *list, size_t count, const char *val) {
    size_t i;
    for (i = 0u; i < count; ++i) {
        if (strcmp(list[i], val) == 0) {
            return true;
        }
    }
    return false;
}

static bool mb_strlist_push_unique(char ***list, size_t *count, const char *val, bool *out_added) {
    if (out_added) {
        *out_added = false;
    }
    if (mb_strlist_contains(*list, *count, val)) {
        return true;
    }
    if (!mb_strlist_push(list, count, val)) {
        return false;
    }
    if (out_added) {
        *out_added = true;
    }
    return true;
}

static void mb_strlist_free(char **list, size_t count) {
    size_t i;
    for (i = 0u; list && i < count; ++i) {
        free(list[i]);
    }
    free(list);
}

/* =========================================================================
 * Filesystem & Lexical Path Normalization (POSIX.1-2008 + Win32)
 * ========================================================================= */

static bool mb_is_path_sep(char c) {
#ifdef _WIN32
    return c == '/' || c == '\\';
#else
    return c == '/';
#endif
}

#ifdef _WIN32
static bool mb_has_drive_prefix(const char *path) {
    return path != NULL &&
           isalpha((unsigned char)path[0]) != 0 &&
           path[1] == ':';
}

static bool mb_is_abs_path(const char *path) {
    if (!path || path[0] == '\0') {
        return false;
    }
    if (mb_is_path_sep(path[0])) {
        return true;
    }
    return mb_has_drive_prefix(path) && mb_is_path_sep(path[2]);
}
#else
static bool mb_is_abs_path(const char *path) {
    return path != NULL && path[0] == '/';
}
#endif

static bool mb_is_root_dir(const char *dir) {
    if (!dir || dir[0] == '\0') {
        return true;
    }
    if (strcmp(dir, "/") == 0 || strcmp(dir, ".") == 0) {
        return true;
    }
#ifdef _WIN32
    if (mb_has_drive_prefix(dir) &&
        mb_is_path_sep(dir[2]) &&
        dir[3] == '\0') {
        return true;
    }
    /* Normalized UNC paths stop at //server/share. */
    if (dir[0] == '/' && dir[1] == '/') {
        const char *share = strchr(dir + 2, '/');
        return !share || !strchr(share + 1, '/');
    }
#endif
    return false;
}

typedef enum MbPathKind {
    MB_PATH_ERROR, MB_PATH_MISSING, MB_PATH_FILE, MB_PATH_DIR, MB_PATH_LINK
} MbPathKind;

/* A probe may legitimately miss an optional module. Never turn other
 * filesystem failures into a missing package, feature or workspace. */
static MbPathKind mb_path_kind(const char *path, MbWsError *err) {
    if (!path || !*path) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "empty path");
        return MB_PATH_ERROR;
    }
    /* GetFileAttributesA cannot probe a bare UNC share. This applies both
     * to workspace discovery and to the prefixes of nested candidates. */
    if (mb_is_root_dir(path)) { return MB_PATH_DIR; }
#ifdef _WIN32
    {
        DWORD attrs = GetFileAttributesA(path);
        if (attrs == INVALID_FILE_ATTRIBUTES) {
            DWORD code = GetLastError();
            if (code == ERROR_FILE_NOT_FOUND || code == ERROR_PATH_NOT_FOUND) {
                return MB_PATH_MISSING;
            }
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot inspect '%s': win32 error %lu",
                          path, (unsigned long)code);
            return MB_PATH_ERROR;
        }
        if (attrs & FILE_ATTRIBUTE_REPARSE_POINT) { return MB_PATH_LINK; }
        if (!(attrs & FILE_ATTRIBUTE_DEVICE)) {
            return (attrs & FILE_ATTRIBUTE_DIRECTORY) ? MB_PATH_DIR : MB_PATH_FILE;
        }
    }
#else
    {
        struct stat st;
        if (lstat(path, &st) != 0) {
            if (errno == ENOENT) { return MB_PATH_MISSING; }
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot inspect '%s': %s", path, strerror(errno));
            return MB_PATH_ERROR;
        }
        if (S_ISLNK(st.st_mode)) { return MB_PATH_LINK; }
        if (S_ISREG(st.st_mode)) { return MB_PATH_FILE; }
        if (S_ISDIR(st.st_mode)) { return MB_PATH_DIR; }
    }
#endif
    mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "unsupported special file '%s'", path);
    return MB_PATH_ERROR;
}

/* Expand only Darwin's three root aliases. All other links stay visible. */
static bool mb_copy_workspace_path(const char *path, char *out, size_t cap, MbWsError *err) {
    const char *prefix = "";
    const char *tail = path;
#ifdef __APPLE__
    if (path[0] == '/') {
        const char *p = path;
        for (;;) {
            while (*p == '/') { ++p; }
            if (p[0] == '.' && (p[1] == '/' || p[1] == '\0')) {
                p += 1;
                continue;
            }
            break;
        }
        if ((strncmp(p, "tmp", 3u) == 0 || strncmp(p, "etc", 3u) == 0 ||
             strncmp(p, "var", 3u) == 0) && (p[3] == '/' || p[3] == '\0')) {
            prefix = "/private/";
            tail = p;
        }
    }
#endif
    int n = snprintf(out, cap, "%s%s", prefix, tail);
    if (n < 0 || (size_t)n >= cap) {
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "candidate path too long");
        return false;
    }
    return true;
}

/* Inspect each parent as a leaf. Keep ".." in the spelling so a link
 * immediately before it cannot disappear during lexical normalization. */
static MbPathKind mb_parent_kind(const char *base, const char *path, MbWsError *err) {
    char prefix[4096];
    size_t i = 0u;
    if (!mb_copy_workspace_path(path, prefix, sizeof(prefix), err)) { return MB_PATH_ERROR; }
#ifdef _WIN32
    /* mb_is_root_dir recognizes UNC prefixes with normalized separators. */
    for (i = 0u; prefix[i]; ++i) {
        if (prefix[i] == '\\') { prefix[i] = '/'; }
    }
    i = 0u;
#endif
    while (base[i] && base[i] == prefix[i]) { ++i; }
    for (; prefix[i]; ++i) {
        MbPathKind kind;
        if (prefix[i] != '/' || i == 0u || prefix[i - 1u] == '/') { continue; }
#ifdef _WIN32
        if (i == 2u && mb_has_drive_prefix(prefix)) { continue; }
#endif
        prefix[i] = '\0';
        kind = mb_path_kind(prefix, err);
        prefix[i] = '/';
        if (kind != MB_PATH_DIR) { return kind; }
    }
    return MB_PATH_DIR;
}

static MbPathKind mb_required_kind(const char *path, MbWsError *err) {
    MbPathKind kind = mb_path_kind(path, err);
    if (kind == MB_PATH_LINK) {
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot use symlink or reparse point '%s' as workspace input or output", path);
        return MB_PATH_ERROR;
    }
    return kind;
}

static bool mb_validate_file_path(const char *path, bool reading, MbWsError *err) {
    MbPathKind kind;
    if (!path || !*path) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "empty file path");
        return false;
    }
    kind = mb_parent_kind("", path, err);
    if (kind == MB_PATH_ERROR) { return false; }
    if (kind != MB_PATH_DIR) {
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u,
                      kind == MB_PATH_LINK ? "symlink or reparse point in parent of '%s'"
                                           : "missing or invalid parent directory for '%s'", path);
        return false;
    }
    kind = mb_required_kind(path, err);
    if (kind == MB_PATH_ERROR) { return false; }
    if (kind == MB_PATH_DIR || (reading && kind == MB_PATH_MISSING)) {
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "expected regular file at '%s'", path);
        return false;
    }
    return true;
}

/* Manifests and interfaces need actual bytes. Validate and stream the
 * same open object, even if the name is replaced after the initial probe. */
static FILE *mb_open_regular(const char *path, size_t *read_size, MbWsError *err) {
    FILE *fp;
    int fd;
    if (!mb_validate_file_path(path, read_size != NULL, err)) { return NULL; }
#ifdef _WIN32
    {
        HANDLE h = CreateFileA(path, read_size ? GENERIC_READ : GENERIC_WRITE,
                               FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                               read_size ? OPEN_EXISTING : OPEN_ALWAYS, FILE_FLAG_OPEN_REPARSE_POINT, NULL);
        BY_HANDLE_FILE_INFORMATION info;
        if (h == INVALID_HANDLE_VALUE) {
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot open '%s': win32 error %lu",
                          path, (unsigned long)GetLastError());
            return NULL;
        }
        if (GetFileType(h) != FILE_TYPE_DISK || !GetFileInformationByHandle(h, &info) ||
            (info.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DEVICE))) {
            CloseHandle(h);
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot verify regular file '%s'", path);
            return NULL;
        }
        if (read_size) {
            uint64_t sz = ((uint64_t)info.nFileSizeHigh << 32u) | info.nFileSizeLow;
            if (sz > (uint64_t)(SIZE_MAX - 1u)) {
                CloseHandle(h);
                mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "file too large: '%s'", path);
                return NULL;
            }
            *read_size = (size_t)sz;
        } else if (!SetEndOfFile(h)) {
            DWORD code = GetLastError();
            CloseHandle(h);
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot truncate '%s': win32 error %lu",
                          path, (unsigned long)code);
            return NULL;
        }
        fd = _open_osfhandle((intptr_t)h, _O_BINARY | (read_size ? _O_RDONLY : _O_WRONLY));
        if (fd < 0) {
            CloseHandle(h);
        }
        fp = fd < 0 ? NULL : _fdopen(fd, read_size ? "rb" : "wb");
        if (!fp && fd >= 0) { _close(fd); }
    }
#else
    {
        struct stat st;
        int flags = read_size ? O_RDONLY : (O_WRONLY | O_CREAT);
        fd = open(path, flags | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC, 0666);
        if (fd >= 0) {
            if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
                close(fd);
                mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot verify regular file '%s'", path);
                return NULL;
            }
            if (read_size) {
                if (st.st_size < 0 || (uintmax_t)st.st_size > (uintmax_t)(SIZE_MAX - 1u)) {
                    close(fd);
                    mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "file too large: '%s'", path);
                    return NULL;
                }
                *read_size = (size_t)st.st_size;
            } else if (ftruncate(fd, 0) != 0) {
                mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot truncate '%s': %s", path, strerror(errno));
                close(fd);
                return NULL;
            }
        }
        fp = fd < 0 ? NULL : fdopen(fd, read_size ? "rb" : "wb");
        if (!fp && fd >= 0) { close(fd); }
    }
#endif
    if (!fp) {
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "cannot open '%s': %s", path, strerror(errno));
    }
    return fp;
}

static bool mb_read_entire_file(const char *path, char **out_buf, size_t *out_len, MbWsError *err) {
    FILE *fp;
    size_t sz = 0u;
    char *buf;
    size_t nread;
    bool complete;

    *out_buf = NULL;
    if (out_len) {
        *out_len = 0u;
    }
    fp = mb_open_regular(path, &sz, err);
    if (!fp) { return false; }
    buf = (char *)malloc(sz + 1u);
    if (!buf) {
        fclose(fp);
        mb_ws_set_err(err, MB_WS_ERR_OOM, path, 0u, "out of memory reading '%s'", path);
        return false;
    }
    nread = sz > 0u ? fread(buf, 1u, sz, fp) : 0u;
    complete = nread == sz && fgetc(fp) == EOF && !ferror(fp);
    if (fclose(fp) != 0 || !complete) {
        free(buf);
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "incomplete or changing file '%s'", path);
        return false;
    }
    buf[sz] = '\0';
    *out_buf = buf;
    if (out_len) {
        *out_len = sz;
    }
    return true;
}

static bool mb_normalize_path(const char *path, char *out, size_t out_cap, MbWsError *err) {
    char combined[4096];
    char normalized[4096];
    size_t seg_offsets[512];
    size_t seg_count = 0u;
    size_t min_seg_depth = 0u;
    size_t non_dir_depth = 0u;
    bool is_abs = false;
    const char *p;
    size_t pos;
#ifdef _WIN32
    char drive_letter = '\0';
    bool is_unc = false;
#endif

    if (!path || path[0] == '\0' || !out || out_cap == 0u) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "invalid path argument");
        return false;
    }

    if (mb_is_abs_path(path)) {
        if (!mb_copy_workspace_path(path, combined, sizeof(combined), err)) { return false; }
    } else {
        char cwd[2048];
        int n;
#ifdef _WIN32
        if (mb_has_drive_prefix(path)) {
            /* Resolve only the drive CWD. Win32 would collapse link/.. in the suffix. */
            char drive_cwd[] = { path[0], ':', '.', '\0' };
            DWORD full_len = GetFullPathNameA(drive_cwd, (DWORD)sizeof(cwd), cwd, NULL);
            if (full_len == 0u || (size_t)full_len >= sizeof(cwd)) {
                mb_ws_set_err(
                    err,
                    MB_WS_ERR_IO,
                    path,
                    0u,
                    "GetFullPathNameA failed for '%s': win32 error %lu",
                    path,
                    (unsigned long)GetLastError()
                );
                return false;
            }
            n = snprintf(combined, sizeof(combined), "%s/%s", cwd, path + 2);
        } else {
            if (!_getcwd(cwd, (int)sizeof(cwd))) {
                mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "_getcwd failed: %s", strerror(errno));
                return false;
            }
            n = snprintf(combined, sizeof(combined), "%s/%s", cwd, path);
        }
#else
        if (!getcwd(cwd, sizeof(cwd))) {
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "getcwd failed: %s", strerror(errno));
            return false;
        }
        n = snprintf(combined, sizeof(combined), "%s/%s", cwd, path);
#endif
        if (n < 0 || (size_t)n >= sizeof(combined)) {
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "normalized path too long");
            return false;
        }
    }

    p = combined;
#ifdef _WIN32
    if (mb_has_drive_prefix(p)) {
        drive_letter = (char)toupper((unsigned char)p[0]);
        p += 2;
        if (mb_is_path_sep(*p)) {
            is_abs = true;
            ++p;
        }
    } else if (mb_is_path_sep(p[0]) && mb_is_path_sep(p[1])) {
        is_unc = true;
        is_abs = true;
        min_seg_depth = 2u; /* Preserve //server/share against ".." popping */
        p += 2;
    } else if (mb_is_path_sep(p[0])) {
        is_abs = true;
        ++p;
    }
#else
    is_abs = (combined[0] == '/');
#endif

    pos = 0u;
#ifdef _WIN32
    if (drive_letter != '\0') {
        normalized[pos++] = drive_letter;
        normalized[pos++] = ':';
    } else if (is_unc) {
        normalized[pos++] = '/';
    }
#endif
    if (is_abs) { normalized[pos++] = '/'; }

    while (*p != '\0') {
        const char *start;
        size_t len;
        while (mb_is_path_sep(*p)) {
            ++p;
        }
        if (*p == '\0') {
            break;
        }
        start = p;
        while (*p != '\0' && !mb_is_path_sep(*p)) {
            ++p;
        }
        len = (size_t)(p - start);
        if (len == 1u && start[0] == '.') {
            continue;
        }
        if (len == 2u && start[0] == '.' && start[1] == '.') {
            if (seg_count > min_seg_depth) {
                pos = seg_offsets[--seg_count];
                if (seg_count < non_dir_depth) { non_dir_depth = 0u; }
            }
            continue;
        }
        if (seg_count >= sizeof(seg_offsets) / sizeof(seg_offsets[0])) {
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "path nesting too deep");
            return false;
        }
        /* Each segment and separator consumes at most its spelling in combined. */
        seg_offsets[seg_count] = pos;
        if (seg_count > 0u) { normalized[pos++] = '/'; }
        ++seg_count;
        memcpy(normalized + pos, start, len);
        pos += len;
        normalized[pos] = '\0';
        /* Inspect parents before ".." can erase them. A missing path or
         * regular file has no children to inspect until we pop it. */
        if (*p != '\0' && seg_count > min_seg_depth && non_dir_depth == 0u) {
            MbPathKind kind = mb_required_kind(normalized, err);
            if (kind == MB_PATH_ERROR) { return false; }
            if (kind == MB_PATH_MISSING || kind == MB_PATH_FILE) { non_dir_depth = seg_count; }
        }
    }
    if (pos == 0u) { normalized[pos++] = '.'; }
    if (pos >= out_cap) {
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "output path buffer too small");
        return false;
    }
    memcpy(out, normalized, pos);
    out[pos] = '\0';
    return true;
}

/* lstat only inspects the final component. Check each new component
 * below the known common directory before probing a nested module or dep. */
static MbPathKind mb_candidate_kind(const char *base, const char *path, MbWsError *err) {
    MbPathKind kind = mb_parent_kind(base, path, err);
    if (kind == MB_PATH_FILE) { return MB_PATH_MISSING; }
    if (kind != MB_PATH_DIR) { return kind; }
    return mb_path_kind(path, err);
}

static bool mb_join_and_normalize(
    const char *base_dir,
    const char *rel,
    char *out,
    size_t out_cap,
    MbWsError *err
) {
    char joined[4096];
    int n;
    if (!rel || rel[0] == '\0') {
        return mb_normalize_path(base_dir, out, out_cap, err);
    }
    bool absolute = mb_is_abs_path(rel);
#ifdef _WIN32
    absolute = absolute || mb_has_drive_prefix(rel);
#endif
    if (!absolute) {
        n = snprintf(joined, sizeof(joined), "%s/%s", base_dir, rel);
        if (n < 0 || (size_t)n >= sizeof(joined)) {
            mb_ws_set_err(err, MB_WS_ERR_IO, rel, 0u, "joined path too long");
            return false;
        }
    }
    if (!mb_normalize_path(absolute ? rel : joined, out, out_cap, err)) { return false; }
    MbPathKind kind = mb_candidate_kind(base_dir, out, err);
    if (kind == MB_PATH_LINK) {
        mb_ws_set_err(err, MB_WS_ERR_IO, out, 0u, "symlink or reparse point in workspace path '%s'", out);
        return false;
    }
    return kind != MB_PATH_ERROR;
}

static const char *mb_last_path_sep(const char *path) {
    const char *last = NULL;
    const char *p = path;
    if (!p) {
        return NULL;
    }
    while (*p != '\0') {
        if (mb_is_path_sep(*p)) {
            last = p;
        }
        ++p;
    }
    return last;
}

static void mb_dirname_copy(const char *path, char *out, size_t out_cap) {
    const char *slash = mb_last_path_sep(path);
    size_t len;
    if (!slash) {
        (void)snprintf(out, out_cap, ".");
        return;
    }
    if (slash == path) {
        (void)snprintf(out, out_cap, "/");
        return;
    }
#ifdef _WIN32
    if (mb_has_drive_prefix(path) && slash == path + 2) {
        (void)snprintf(out, out_cap, "%c:/", path[0]);
        return;
    }
#endif
    len = (size_t)(slash - path);
    if (len >= out_cap) {
        len = out_cap - 1u;
    }
    memcpy(out, path, len);
    out[len] = '\0';
}

static const char *mb_basename_ptr(const char *path) {
    const char *slash = mb_last_path_sep(path);
    return slash ? (slash + 1) : path;
}

/* =========================================================================
 * Section 1: Target Config & Full #[cfg(...)] Boolean Evaluator
 * ========================================================================= */

MbTargetCfg mb_target_cfg_host(void) {
    MbTargetCfg cfg;
    memset(&cfg, 0, sizeof(cfg));

    cfg.target_vendor = "unknown";
#if defined(__APPLE__)
    cfg.target_vendor = "apple";
    cfg.target_os = "macos";
    cfg.target_family = "unix";
    cfg.target_env = "";
#elif defined(__linux__)
    cfg.target_os = "linux";
    cfg.target_family = "unix";
    cfg.target_env = "gnu";
#elif defined(_WIN32)
    cfg.target_vendor = "pc";
    cfg.target_os = "windows";
    cfg.target_family = "windows";
    cfg.target_env = "msvc";
#elif defined(__FreeBSD__)
    cfg.target_os = "freebsd";
    cfg.target_family = "unix";
    cfg.target_env = "";
#else
    cfg.target_os = "unknown";
    cfg.target_family = "unix";
    cfg.target_env = "";
#endif

#if defined(__aarch64__) || defined(_M_ARM64)
    cfg.target_arch = "aarch64";
#elif defined(__x86_64__) || defined(_M_X64)
    cfg.target_arch = "x86_64";
#elif defined(__riscv) && (__riscv_xlen == 64)
    cfg.target_arch = "riscv64";
#elif defined(__i386__) || defined(_M_IX86)
    cfg.target_arch = "x86";
#else
    cfg.target_arch = "unknown";
#endif

    cfg.target_pointer_width = (sizeof(void *) == 8u) ? "64" : "32";

    {
        uint16_t probe = 0x0102u;
        const unsigned char *bytes = (const unsigned char *)&probe;
        cfg.target_endian = (bytes[0] == 0x02u) ? "little" : "big";
    }

    cfg.cfg_test = false;
    cfg.debug_assertions = false;
    cfg.blaze_check = false;
    cfg.blaze = false;
    return cfg;
}

bool mb_target_has_atomic(const MbTargetCfg *cfg, const char *width, size_t len) {
    /* mblaze_atomics.h supplies these operations even when they use a lock.
     * Do not infer 128-bit CAS from a host's integer or SIMD support. */
    const char *arch = cfg != NULL ? cfg->target_arch : NULL;
    if (arch == NULL || width == NULL ||
        (strcmp(arch, "aarch64") != 0 && strcmp(arch, "x86_64") != 0 &&
         strcmp(arch, "riscv64") != 0 && strcmp(arch, "x86") != 0)) {
        return false;
    }
    return (len == 1u && width[0] == '8') ||
           (len == 2u && (memcmp(width, "16", 2u) == 0 || memcmp(width, "32", 2u) == 0 ||
                          memcmp(width, "64", 2u) == 0)) ||
           (len == 3u && memcmp(width, "ptr", 3u) == 0);
}

typedef struct MbCfgParser {
    const char *src;
    size_t pos;
    const MbTargetCfg *cfg;
    const MbGraphNode *node;
    MbWsError *err;
    unsigned depth;
} MbCfgParser;

static void mb_cfg_skip_ws(MbCfgParser *p) {
    while (p->src[p->pos] != '\0' && isspace((unsigned char)p->src[p->pos])) {
        ++p->pos;
    }
}

static bool mb_cfg_is_ident_start(char c) {
    unsigned char uc = (unsigned char)c;
    return isalpha(uc) != 0 || c == '_';
}

static bool mb_cfg_is_ident_cont(char c) {
    unsigned char uc = (unsigned char)c;
    return isalnum(uc) != 0 || c == '_';
}

static bool mb_cfg_read_ident(MbCfgParser *p, char *buf, size_t cap) {
    size_t start;
    size_t len;
    mb_cfg_skip_ws(p);
    if (!mb_cfg_is_ident_start(p->src[p->pos])) {
        mb_ws_set_err(
            p->err,
            MB_WS_ERR_CFG_SYNTAX,
            NULL,
            0u,
            "expected cfg identifier at offset %zu in '%s'",
            p->pos,
            p->src
        );
        return false;
    }
    start = p->pos;
    while (mb_cfg_is_ident_cont(p->src[p->pos])) {
        ++p->pos;
    }
    len = p->pos - start;
    if (len >= cap) {
        mb_ws_set_err(p->err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "cfg identifier too long");
        return false;
    }
    memcpy(buf, p->src + start, len);
    buf[len] = '\0';
    return true;
}

static bool mb_cfg_read_string(MbCfgParser *p, char *buf, size_t cap) {
    size_t out_len = 0u;
    mb_cfg_skip_ws(p);
    if (p->src[p->pos] != '"') {
        mb_ws_set_err(
            p->err,
            MB_WS_ERR_CFG_SYNTAX,
            NULL,
            0u,
            "expected quoted string value at offset %zu in '%s'",
            p->pos,
            p->src
        );
        return false;
    }
    ++p->pos;
    while (p->src[p->pos] != '\0' && p->src[p->pos] != '"') {
        char c = p->src[p->pos++];
        if (c == '\\') {
            char esc = p->src[p->pos];
            if (esc == '\0') {
                mb_ws_set_err(p->err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "unterminated escape in cfg string");
                return false;
            }
            ++p->pos;
            switch (esc) {
                case '"': c = '"'; break;
                case '\\': c = '\\'; break;
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                default: c = esc; break;
            }
        }
        if (out_len + 1u >= cap) {
            mb_ws_set_err(p->err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "cfg string literal too long");
            return false;
        }
        buf[out_len++] = c;
    }
    if (p->src[p->pos] != '"') {
        mb_ws_set_err(p->err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "unterminated string literal in cfg");
        return false;
    }
    ++p->pos;
    buf[out_len] = '\0';
    return true;
}

static bool mb_cfg_eval_bare(const MbTargetCfg *cfg, const char *ident) {
    size_t i;
    if (strcmp(ident, "true") == 0) {
        return true;
    }
    if (strcmp(ident, "false") == 0) {
        return false;
    }
    if (strcmp(ident, "test") == 0) {
        return cfg->cfg_test;
    }
    if (strcmp(ident, "debug_assertions") == 0) {
        return cfg->debug_assertions;
    }
    if (strcmp(ident, "blaze_check") == 0) {
        return cfg->blaze_check;
    }
    if (strcmp(ident, "blaze") == 0) {
        return cfg->blaze;
    }
    if (strcmp(ident, "unix") == 0) {
        return cfg->target_family != NULL && strcmp(cfg->target_family, "unix") == 0;
    }
    if (strcmp(ident, "windows") == 0) {
        return cfg->target_family != NULL && strcmp(cfg->target_family, "windows") == 0;
    }
    for (i = 0u; i < cfg->extra_flag_count; ++i) {
        if (cfg->extra_flags[i] != NULL && strcmp(cfg->extra_flags[i], ident) == 0) {
            return true;
        }
    }
    return false;
}

static bool mb_cfg_eval_kv(const MbCfgParser *p, const char *key, const char *val) {
    const MbTargetCfg *cfg = p->cfg;
    size_t i;
    if (strcmp(key, "target_os") == 0) {
        return cfg->target_os != NULL && strcmp(cfg->target_os, val) == 0;
    }
    if (strcmp(key, "target_arch") == 0) {
        return cfg->target_arch != NULL && strcmp(cfg->target_arch, val) == 0;
    }
    if (strcmp(key, "target_vendor") == 0) {
        return cfg->target_vendor != NULL && strcmp(cfg->target_vendor, val) == 0;
    }
    if (strcmp(key, "target_family") == 0) {
        return cfg->target_family != NULL && strcmp(cfg->target_family, val) == 0;
    }
    if (strcmp(key, "target_pointer_width") == 0) {
        return cfg->target_pointer_width != NULL && strcmp(cfg->target_pointer_width, val) == 0;
    }
    if (strcmp(key, "target_has_atomic") == 0) {
        return mb_target_has_atomic(cfg, val, strlen(val));
    }
    if (strcmp(key, "target_endian") == 0) {
        return cfg->target_endian != NULL && strcmp(cfg->target_endian, val) == 0;
    }
    if (strcmp(key, "target_env") == 0) {
        return cfg->target_env != NULL && strcmp(cfg->target_env, val) == 0;
    }
    if (strcmp(key, "feature") == 0) {
        /* Graph storage has char * elements, unlike the public cfg's const char *. */
        if (p->node) {
            return mb_strlist_contains(p->node->active_features, p->node->active_feature_count, val);
        }
        for (i = 0u; i < cfg->feature_count; ++i) {
            if (cfg->features[i] != NULL && strcmp(cfg->features[i], val) == 0) {
                return true;
            }
        }
        return false;
    }
    return false;
}

static bool mb_cfg_parse_pred(MbCfgParser *p, bool *out_val) {
    char ident[128];

    if (p->depth >= 64u) {
        mb_ws_set_err(p->err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "cfg expression nesting too deep");
        return false;
    }
    if (!mb_cfg_read_ident(p, ident, sizeof(ident))) {
        return false;
    }
    mb_cfg_skip_ws(p);

    if (p->src[p->pos] == '(') {
        bool is_not = (strcmp(ident, "not") == 0);
        bool is_all = (strcmp(ident, "all") == 0);
        bool is_any = (strcmp(ident, "any") == 0);

        if (!is_not && !is_all && !is_any) {
            mb_ws_set_err(
                p->err,
                MB_WS_ERR_CFG_SYNTAX,
                NULL,
                0u,
                "unknown cfg combinator '%s' in '%s'",
                ident,
                p->src
            );
            return false;
        }
        ++p->pos;
        ++p->depth;

        if (is_not) {
            bool inner = false;
            mb_cfg_skip_ws(p);
            if (p->src[p->pos] == ')') {
                mb_ws_set_err(p->err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "not() requires 1 predicate");
                return false;
            }
            if (!mb_cfg_parse_pred(p, &inner)) {
                return false;
            }
            mb_cfg_skip_ws(p);
            if (p->src[p->pos] == ',') {
                ++p->pos;
                mb_cfg_skip_ws(p);
            }
            if (p->src[p->pos] != ')') {
                mb_ws_set_err(
                    p->err,
                    MB_WS_ERR_CFG_SYNTAX,
                    NULL,
                    0u,
                    "expected ')' after not(...) predicate at offset %zu",
                    p->pos
                );
                return false;
            }
            ++p->pos;
            --p->depth;
            *out_val = !inner;
            return true;
        }

        /* all(...) or any(...) */
        {
            bool acc = is_all ? true : false;
            mb_cfg_skip_ws(p);
            while (p->src[p->pos] != '\0' && p->src[p->pos] != ')') {
                bool item = false;
                if (!mb_cfg_parse_pred(p, &item)) {
                    return false;
                }
                if (is_all) {
                    acc = acc && item;
                } else {
                    acc = acc || item;
                }
                mb_cfg_skip_ws(p);
                if (p->src[p->pos] == ',') {
                    ++p->pos;
                    mb_cfg_skip_ws(p);
                    continue;
                }
                if (p->src[p->pos] == ')') {
                    break;
                }
                mb_ws_set_err(
                    p->err,
                    MB_WS_ERR_CFG_SYNTAX,
                    NULL,
                    0u,
                    "expected ',' or ')' in %s(...) at offset %zu",
                    ident,
                    p->pos
                );
                return false;
            }
            if (p->src[p->pos] != ')') {
                mb_ws_set_err(
                    p->err,
                    MB_WS_ERR_CFG_SYNTAX,
                    NULL,
                    0u,
                    "unclosed '%s(' in cfg expression",
                    ident
                );
                return false;
            }
            ++p->pos;
            --p->depth;
            *out_val = acc;
            return true;
        }
    }

    if (p->src[p->pos] == '=') {
        char val[256];
        ++p->pos;
        if (!mb_cfg_read_string(p, val, sizeof(val))) {
            return false;
        }
        *out_val = mb_cfg_eval_kv(p, ident, val);
        return true;
    }

    *out_val = mb_cfg_eval_bare(p->cfg, ident);
    return true;
}

static bool mb_cfg_eval_for_node(const char *expr, const MbTargetCfg *cfg, const MbGraphNode *node,
                                 bool *out_result, MbWsError *err) {
    MbCfgParser p;
    bool wrapped_attr = false;
    bool wrapped_cfg = false;
    bool res = false;

    mb_ws_error_clear(err);
    if (!expr || !cfg || !out_result || (!node && cfg->feature_count && !cfg->features) ||
        (node && node->active_feature_count && !node->active_features) ||
        (cfg->extra_flag_count && !cfg->extra_flags)) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "NULL argument to mb_cfg_eval");
        return false;
    }

    p.src = expr;
    p.pos = 0u;
    p.cfg = cfg;
    p.node = node;
    p.err = err;
    p.depth = 0u;

    mb_cfg_skip_ws(&p);
    /* Support optional outer #[cfg(...)] / #![cfg(...)] wrapper. */
    if (p.src[p.pos] == '#') {
        ++p.pos;
        if (p.src[p.pos] == '!') {
            ++p.pos;
        }
        mb_cfg_skip_ws(&p);
        if (p.src[p.pos] != '[') {
            mb_ws_set_err(err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "expected '[' after '#' in cfg attribute");
            return false;
        }
        ++p.pos;
        wrapped_attr = true;
        mb_cfg_skip_ws(&p);
    }

    /* Support optional outer cfg(...) wrapper (e.g. from [target.'cfg(...)'.dependencies]). */
    if (strncmp(p.src + p.pos, "cfg", 3u) == 0) {
        size_t save = p.pos + 3u;
        while (p.src[save] != '\0' && isspace((unsigned char)p.src[save])) {
            ++save;
        }
        if (p.src[save] == '(') {
            p.pos = save + 1u;
            wrapped_cfg = true;
        }
    }

    if (wrapped_attr && !wrapped_cfg) {
        mb_ws_set_err(err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "expected 'cfg(...)' inside #[...]");
        return false;
    }

    if (!mb_cfg_parse_pred(&p, &res)) {
        return false;
    }

    mb_cfg_skip_ws(&p);
    if (wrapped_cfg) {
        if (p.src[p.pos] != ')') {
            mb_ws_set_err(err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "expected closing ')' for cfg(...)");
            return false;
        }
        ++p.pos;
        mb_cfg_skip_ws(&p);
    }
    if (wrapped_attr) {
        if (p.src[p.pos] != ']') {
            mb_ws_set_err(err, MB_WS_ERR_CFG_SYNTAX, NULL, 0u, "expected closing ']' for #[cfg(...)]");
            return false;
        }
        ++p.pos;
        mb_cfg_skip_ws(&p);
    }

    if (p.src[p.pos] != '\0') {
        mb_ws_set_err(
            err,
            MB_WS_ERR_CFG_SYNTAX,
            NULL,
            0u,
            "unexpected trailing token at offset %zu in '%s'",
            p.pos,
            expr
        );
        return false;
    }

    *out_result = res;
    return true;
}

bool mb_cfg_eval(const char *expr, const MbTargetCfg *cfg, bool *out_result, MbWsError *err) {
    return mb_cfg_eval_for_node(expr, cfg, NULL, out_result, err);
}

/* =========================================================================
 * Section 2: .rs + .bl Module Tree & Crate Root Discovery
 * ========================================================================= */

static bool mb_pick_bl_or_rs(
    const char *base,
    const char *bl_path,
    const char *rs_path,
    char *out_path,
    size_t out_cap,
    bool *out_found,
    MbWsError *err
) {
    MbPathKind bl = mb_candidate_kind(base, bl_path, err);
    if (bl == MB_PATH_ERROR) { return false; }
    MbPathKind rs = mb_candidate_kind(base, rs_path, err);
    if (rs == MB_PATH_ERROR) { return false; }
    /* Bootstrap hashes link spelling and resolved regular-file bytes.
     * Module discovery still excludes links, including linked parents. */
    if (bl == MB_PATH_LINK) {
        (void)fprintf(stderr, "warning[workspace]: not following symlink or reparse point in '%s'\n", bl_path);
    }
    if (rs == MB_PATH_LINK) {
        (void)fprintf(stderr, "warning[workspace]: not following symlink or reparse point in '%s'\n", rs_path);
    }
    bool has_bl = bl == MB_PATH_FILE;
    bool has_rs = rs == MB_PATH_FILE;

    if (has_bl && has_rs) {
        mb_ws_set_err(
            err,
            MB_WS_ERR_AMBIGUOUS_EXT,
            bl_path,
            0u,
            "ambiguous module files: both '%s' and '%s' exist",
            bl_path,
            rs_path
        );
        return false;
    }
    if (has_bl) {
        if (out_found) {
            *out_found = true;
        }
        return mb_normalize_path(bl_path, out_path, out_cap, err);
    }
    if (has_rs) {
        if (out_found) {
            *out_found = true;
        }
        return mb_normalize_path(rs_path, out_path, out_cap, err);
    }
    if (out_found) {
        *out_found = false;
    }
    return true;
}

bool mb_ws_discover_crate_root(
    const char *crate_dir,
    MbCrateRootKind kind,
    char *out_path,
    size_t out_cap,
    MbWsError *err
) {
    char norm_dir[4096];
    char bl_path[4096];
    char rs_path[4096];
    const char *stem;
    bool found = false;
    int n1;
    int n2;

    mb_ws_error_clear(err);
    if (!crate_dir || !out_path || out_cap == 0u) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, crate_dir, 0u, "invalid arguments to discover_crate_root");
        return false;
    }
    if (!mb_normalize_path(crate_dir, norm_dir, sizeof(norm_dir), err)) {
        return false;
    }

    stem = (kind == MB_ROOT_LIB) ? "src/lib" : "src/main";
    n1 = snprintf(bl_path, sizeof(bl_path), "%s/%s.bl", norm_dir, stem);
    n2 = snprintf(rs_path, sizeof(rs_path), "%s/%s.rs", norm_dir, stem);
    if (n1 < 0 || (size_t)n1 >= sizeof(bl_path) || n2 < 0 || (size_t)n2 >= sizeof(rs_path)) {
        mb_ws_set_err(err, MB_WS_ERR_IO, crate_dir, 0u, "crate root path too long");
        return false;
    }

    if (!mb_pick_bl_or_rs(norm_dir, bl_path, rs_path, out_path, out_cap, &found, err)) {
        return false;
    }
    if (!found) {
        mb_ws_set_err(
            err,
            MB_WS_ERR_NOT_FOUND,
            norm_dir,
            0u,
            "crate root not found: checked '%s' and '%s'",
            bl_path,
            rs_path
        );
        return false;
    }
    return true;
}

static bool mb_is_root_or_mod_filename(const char *base) {
    return strcmp(base, "lib.rs") == 0 ||
           strcmp(base, "lib.bl") == 0 ||
           strcmp(base, "main.rs") == 0 ||
           strcmp(base, "main.bl") == 0 ||
           strcmp(base, "mod.rs") == 0 ||
           strcmp(base, "mod.bl") == 0;
}

bool mb_ws_resolve_mod_path(
    const char *parent_file,
    const char *mod_name,
    const char *explicit_path_attr,
    char *out_path,
    size_t out_cap,
    MbWsError *err
) {
    char norm_parent[4096];
    char parent_dir[4096];
    char search_dir[4096];
    char flat_bl[4096];
    char flat_rs[4096];
    char dir_bl[4096];
    char dir_rs[4096];
    char flat_pick[4096];
    char dir_pick[4096];
    bool has_flat = false;
    bool has_dir = false;
    int n;

    mb_ws_error_clear(err);
    if (!parent_file || !mod_name || mod_name[0] == '\0' || !out_path || out_cap == 0u) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, parent_file, 0u, "invalid arguments to resolve_mod_path");
        return false;
    }

    if (!mb_normalize_path(parent_file, norm_parent, sizeof(norm_parent), err)) {
        return false;
    }

    MbPathKind parent_kind = mb_required_kind(norm_parent, err);
    if (parent_kind == MB_PATH_ERROR) { return false; }
    if (parent_kind == MB_PATH_DIR) {
        (void)snprintf(parent_dir, sizeof(parent_dir), "%s", norm_parent);
    } else {
        mb_dirname_copy(norm_parent, parent_dir, sizeof(parent_dir));
    }

    /* Handle explicit #[path = "..."] override. */
    if (explicit_path_attr != NULL && explicit_path_attr[0] != '\0') {
        char candidate[4096];
        if (!mb_join_and_normalize(parent_dir, explicit_path_attr, candidate, sizeof(candidate), err)) {
            return false;
        }
        MbPathKind kind = mb_required_kind(candidate, err);
        if (kind == MB_PATH_ERROR) { return false; }
        if (kind != MB_PATH_FILE) {
            mb_ws_set_err(
                err,
                MB_WS_ERR_NOT_FOUND,
                candidate,
                0u,
                "module '%s' with #[path = \"%s\"] not found at '%s'",
                mod_name,
                explicit_path_attr,
                candidate
            );
            return false;
        }
        if (strlen(candidate) >= out_cap) {
            mb_ws_set_err(err, MB_WS_ERR_IO, candidate, 0u, "output path buffer too small");
            return false;
        }
        (void)snprintf(out_path, out_cap, "%s", candidate);
        return true;
    }

    /* Determine search directory based on whether parent is a root/mod file or a leaf module file. */
    if (parent_kind == MB_PATH_DIR) {
        (void)snprintf(search_dir, sizeof(search_dir), "%s", norm_parent);
    } else {
        const char *base = mb_basename_ptr(norm_parent);
        if (mb_is_root_or_mod_filename(base)) {
            (void)snprintf(search_dir, sizeof(search_dir), "%s", parent_dir);
        } else {
            const char *dot = strrchr(base, '.');
            size_t stem_len = dot ? (size_t)(dot - base) : strlen(base);
            char stem[256];
            if (stem_len >= sizeof(stem)) {
                mb_ws_set_err(err, MB_WS_ERR_IO, norm_parent, 0u, "parent module filename too long");
                return false;
            }
            memcpy(stem, base, stem_len);
            stem[stem_len] = '\0';
            n = snprintf(search_dir, sizeof(search_dir), "%s/%s", parent_dir, stem);
            if (n < 0 || (size_t)n >= sizeof(search_dir)) {
                mb_ws_set_err(err, MB_WS_ERR_IO, norm_parent, 0u, "module search path too long");
                return false;
            }
        }
    }

    if ((n = snprintf(flat_bl, sizeof(flat_bl), "%s/%s.bl", search_dir, mod_name)) < 0 || (size_t)n >= sizeof(flat_bl) ||
        (n = snprintf(flat_rs, sizeof(flat_rs), "%s/%s.rs", search_dir, mod_name)) < 0 || (size_t)n >= sizeof(flat_rs) ||
        (n = snprintf(dir_bl, sizeof(dir_bl), "%s/%s/mod.bl", search_dir, mod_name)) < 0 || (size_t)n >= sizeof(dir_bl) ||
        (n = snprintf(dir_rs, sizeof(dir_rs), "%s/%s/mod.rs", search_dir, mod_name)) < 0 || (size_t)n >= sizeof(dir_rs)) {
        mb_ws_set_err(err, MB_WS_ERR_IO, search_dir, 0u, "candidate module path too long");
        return false;
    }

    if (!mb_pick_bl_or_rs(parent_dir, flat_bl, flat_rs, flat_pick, sizeof(flat_pick), &has_flat, err)) {
        return false;
    }
    if (!mb_pick_bl_or_rs(parent_dir, dir_bl, dir_rs, dir_pick, sizeof(dir_pick), &has_dir, err)) {
        return false;
    }

    if (has_flat && has_dir) {
        mb_ws_set_err(
            err,
            MB_WS_ERR_AMBIGUOUS_MOD,
            flat_pick,
            0u,
            "ambiguous module '%s': both '%s' and '%s' exist",
            mod_name,
            flat_pick,
            dir_pick
        );
        return false;
    }
    if (has_flat) {
        if (strlen(flat_pick) >= out_cap) {
            mb_ws_set_err(err, MB_WS_ERR_IO, flat_pick, 0u, "output path buffer too small");
            return false;
        }
        (void)snprintf(out_path, out_cap, "%s", flat_pick);
        return true;
    }
    if (has_dir) {
        if (strlen(dir_pick) >= out_cap) {
            mb_ws_set_err(err, MB_WS_ERR_IO, dir_pick, 0u, "output path buffer too small");
            return false;
        }
        (void)snprintf(out_path, out_cap, "%s", dir_pick);
        return true;
    }

    mb_ws_set_err(
        err,
        MB_WS_ERR_NOT_FOUND,
        search_dir,
        0u,
        "module '%s' not found (probed .bl, .rs, /mod.bl, /mod.rs in '%s')",
        mod_name,
        search_dir
    );
    return false;
}

/* =========================================================================
 * Section 3: Minimal Strict Cargo.toml Parser
 * ========================================================================= */

static void mb_dep_free(MbDepSpec *d) {
    free(d->dep_key);
    free(d->package);
    free(d->path);
    free(d->cfg_expr);
    mb_strlist_free(d->features, d->feature_count);
    memset(d, 0, sizeof(*d));
}

void mb_ws_crate_free(MbCrateManifest *m) {
    size_t i;
    if (!m) {
        return;
    }
    free(m->manifest_path);
    free(m->crate_dir);
    free(m->name);
    free(m->edition);
    free(m->lib_name);
    free(m->lib_path);
    for (i = 0u; m->bins && i < m->bin_count; ++i) {
        free(m->bins[i].name);
        free(m->bins[i].path);
        mb_strlist_free(m->bins[i].required_features, m->bins[i].required_feature_count);
    }
    free(m->bins);
    for (i = 0u; m->features && i < m->feature_count; ++i) {
        free(m->features[i].name);
        mb_strlist_free(m->features[i].items, m->features[i].item_count);
    }
    free(m->features);
    for (i = 0u; m->deps && i < m->dep_count; ++i) {
        mb_dep_free(&m->deps[i]);
    }
    free(m->deps);
    memset(m, 0, sizeof(*m));
}

void mb_ws_root_free(MbWorkspaceRoot *ws) {
    size_t i;
    if (!ws) {
        return;
    }
    free(ws->root_dir);
    free(ws->manifest_path);
    free(ws->pkg_edition);
    for (i = 0u; ws->ws_deps && i < ws->ws_dep_count; ++i) {
        mb_dep_free(&ws->ws_deps[i]);
    }
    free(ws->ws_deps);
    memset(ws, 0, sizeof(*ws));
}

typedef enum MbTomlValKind {
    MB_TOML_STRING = 0,
    MB_TOML_BOOL,
    MB_TOML_SCALAR,
    MB_TOML_ARRAY,
    MB_TOML_TABLE
} MbTomlValKind;

typedef struct MbTomlVal MbTomlVal;

typedef struct MbTomlEntry {
    char *key;
    MbTomlVal *val;
} MbTomlEntry;

struct MbTomlVal {
    MbTomlValKind kind;
    char *str;
    bool boolean;
    MbTomlVal **items;
    size_t item_count;
    MbTomlEntry *entries;
    size_t entry_count;
};

static void mb_toml_val_free(MbTomlVal *v) {
    size_t i;
    if (!v) {
        return;
    }
    free(v->str);
    for (i = 0u; i < v->item_count; ++i) {
        mb_toml_val_free(v->items[i]);
    }
    free(v->items);
    for (i = 0u; i < v->entry_count; ++i) {
        free(v->entries[i].key);
        mb_toml_val_free(v->entries[i].val);
    }
    free(v->entries);
    free(v);
}

typedef struct MbTomlParser {
    const char *src;
    size_t len;
    size_t pos;
    uint32_t line;
    const char *path;
    MbWsError *err;
    unsigned depth;
} MbTomlParser;

static void mb_toml_advance(MbTomlParser *p) {
    if (p->pos < p->len) {
        if (p->src[p->pos] == '\n') {
            ++p->line;
        }
        ++p->pos;
    }
}

static void mb_toml_skip_hspace(MbTomlParser *p) {
    while (p->pos < p->len && (p->src[p->pos] == ' ' || p->src[p->pos] == '\t')) {
        ++p->pos;
    }
}

static void mb_toml_skip_ws_and_comments(MbTomlParser *p) {
    for (;;) {
        while (p->pos < p->len) {
            char c = p->src[p->pos];
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                mb_toml_advance(p);
            } else {
                break;
            }
        }
        if (p->pos < p->len && p->src[p->pos] == '#') {
            while (p->pos < p->len && p->src[p->pos] != '\n') {
                ++p->pos;
            }
            continue;
        }
        break;
    }
}

static bool mb_toml_expect_line_end(MbTomlParser *p) {
    mb_toml_skip_hspace(p);
    if (p->pos < p->len && p->src[p->pos] == '#') {
        while (p->pos < p->len && p->src[p->pos] != '\n') {
            ++p->pos;
        }
    }
    if (p->pos < p->len && p->src[p->pos] == '\r') {
        ++p->pos;
    }
    if (p->pos < p->len) {
        if (p->src[p->pos] != '\n') {
            mb_ws_set_err(
                p->err,
                MB_WS_ERR_TOML_SYNTAX,
                p->path,
                p->line,
                "unexpected trailing token '%c' on TOML line",
                p->src[p->pos]
            );
            return false;
        }
        mb_toml_advance(p);
    }
    return true;
}

static bool mb_toml_is_bare_key_char(char c) {
    unsigned char uc = (unsigned char)c;
    return isalnum(uc) != 0 || c == '_' || c == '-';
}

static bool mb_toml_parse_string(MbTomlParser *p, char **out_str) {
    MbBuf buf;
    char quote;
    bool multiline = false;

    *out_str = NULL;
    if (p->pos >= p->len || (p->src[p->pos] != '"' && p->src[p->pos] != '\'')) {
        mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "expected TOML string");
        return false;
    }
    quote = p->src[p->pos];
    if (p->len - p->pos > 2u && p->src[p->pos + 1u] == quote && p->src[p->pos + 2u] == quote) {
        multiline = true;
        p->pos += 3u;
        if (p->pos < p->len && p->src[p->pos] == '\r') {
            ++p->pos;
        }
        if (p->pos < p->len && p->src[p->pos] == '\n') {
            mb_toml_advance(p);
        }
    } else {
        ++p->pos;
    }

    mb_buf_init(&buf);
    while (p->pos < p->len) {
        char c = p->src[p->pos];
        if (multiline) {
            if (c == quote && p->len - p->pos > 2u &&
                p->src[p->pos + 1u] == quote && p->src[p->pos + 2u] == quote) {
                p->pos += 3u;
                *out_str = buf.data ? buf.data : mb_ws_strdup("");
                if (!*out_str) {
                    mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
                    return false;
                }
                return true;
            }
        } else {
            if (c == quote) {
                ++p->pos;
                *out_str = buf.data ? buf.data : mb_ws_strdup("");
                if (!*out_str) {
                    mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
                    return false;
                }
                return true;
            }
            if (c == '\n') {
                mb_buf_free(&buf);
                mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "unterminated TOML string");
                return false;
            }
        }

        if (quote == '"' && c == '\\') {
            char esc;
            ++p->pos;
            if (p->pos >= p->len) {
                mb_buf_free(&buf);
                mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "unterminated escape");
                return false;
            }
            esc = p->src[p->pos];
            if (multiline && (esc == '\n' || esc == '\r' || esc == ' ' || esc == '\t')) {
                while (p->pos < p->len &&
                       (p->src[p->pos] == ' ' || p->src[p->pos] == '\t' ||
                        p->src[p->pos] == '\r' || p->src[p->pos] == '\n')) {
                    mb_toml_advance(p);
                }
                continue;
            }
            mb_toml_advance(p);
            switch (esc) {
                case '"': c = '"'; break;
                case '\\': c = '\\'; break;
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                case 'b': c = '\b'; break;
                case 'f': c = '\f'; break;
                default: c = esc; break;
            }
            if (!mb_buf_push_char(&buf, c)) {
                mb_buf_free(&buf);
                mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
                return false;
            }
            continue;
        }

        mb_toml_advance(p);
        if (!mb_buf_push_char(&buf, c)) {
            mb_buf_free(&buf);
            mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
            return false;
        }
    }

    mb_buf_free(&buf);
    mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "unterminated TOML string at EOF");
    return false;
}

static bool mb_toml_parse_key_segment(MbTomlParser *p, char **out_seg) {
    mb_toml_skip_hspace(p);
    if (p->pos >= p->len) {
        mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "unexpected EOF reading key");
        return false;
    }
    if (p->src[p->pos] == '"' || p->src[p->pos] == '\'') {
        return mb_toml_parse_string(p, out_seg);
    }
    {
        size_t start = p->pos;
        while (p->pos < p->len && mb_toml_is_bare_key_char(p->src[p->pos])) {
            ++p->pos;
        }
        if (p->pos == start) {
            mb_ws_set_err(
                p->err,
                MB_WS_ERR_TOML_SYNTAX,
                p->path,
                p->line,
                "expected TOML key at '%c'",
                p->src[p->pos]
            );
            return false;
        }
        *out_seg = mb_ws_strndup(p->src + start, p->pos - start);
        if (!*out_seg) {
            mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
            return false;
        }
        return true;
    }
}

typedef struct MbTomlKeyPath {
    char *segs[16];
    size_t count;
} MbTomlKeyPath;

static void mb_toml_keypath_free(MbTomlKeyPath *kp) {
    size_t i;
    for (i = 0u; i < kp->count; ++i) {
        free(kp->segs[i]);
    }
    kp->count = 0u;
}

static bool mb_toml_parse_keypath(MbTomlParser *p, MbTomlKeyPath *kp) {
    kp->count = 0u;
    for (;;) {
        char *seg = NULL;
        if (kp->count >= sizeof(kp->segs) / sizeof(kp->segs[0])) {
            mb_toml_keypath_free(kp);
            mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "dotted key too deep");
            return false;
        }
        if (!mb_toml_parse_key_segment(p, &seg)) {
            mb_toml_keypath_free(kp);
            return false;
        }
        kp->segs[kp->count++] = seg;
        mb_toml_skip_hspace(p);
        if (p->pos < p->len && p->src[p->pos] == '.') {
            ++p->pos;
            continue;
        }
        break;
    }
    return true;
}

static MbTomlVal *mb_toml_parse_value(MbTomlParser *p);

static MbTomlVal *mb_toml_parse_array(MbTomlParser *p) {
    MbTomlVal *arr = (MbTomlVal *)calloc(1u, sizeof(MbTomlVal));
    if (!arr) {
        mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
        return NULL;
    }
    arr->kind = MB_TOML_ARRAY;
    ++p->pos; /* consume '[' */
    ++p->depth;

    for (;;) {
        MbTomlVal *item;
        MbTomlVal **next;
        mb_toml_skip_ws_and_comments(p);
        if (p->pos >= p->len) {
            mb_toml_val_free(arr);
            mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "unclosed TOML array");
            return NULL;
        }
        if (p->src[p->pos] == ']') {
            ++p->pos;
            --p->depth;
            return arr;
        }
        item = mb_toml_parse_value(p);
        if (!item) {
            mb_toml_val_free(arr);
            return NULL;
        }
        next = (MbTomlVal **)mb_ws_append_slot(arr->items, arr->item_count, sizeof(MbTomlVal *));
        if (!next) {
            mb_toml_val_free(item);
            mb_toml_val_free(arr);
            mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
            return NULL;
        }
        next[arr->item_count++] = item;
        arr->items = next;

        mb_toml_skip_ws_and_comments(p);
        if (p->pos < p->len && p->src[p->pos] == ',') {
            ++p->pos;
            continue;
        }
        if (p->pos < p->len && p->src[p->pos] == ']') {
            ++p->pos;
            --p->depth;
            return arr;
        }
        mb_toml_val_free(arr);
        mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "expected ',' or ']' in array");
        return NULL;
    }
}

static MbTomlVal *mb_toml_parse_inline_table(MbTomlParser *p) {
    MbTomlVal *tbl = (MbTomlVal *)calloc(1u, sizeof(MbTomlVal));
    if (!tbl) {
        mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
        return NULL;
    }
    tbl->kind = MB_TOML_TABLE;
    ++p->pos; /* consume '{' */
    ++p->depth;

    for (;;) {
        MbTomlKeyPath kp;
        MbTomlVal *val;
        MbTomlEntry *next;
        MbBuf joined_key;
        size_t i;

        mb_toml_skip_ws_and_comments(p);
        if (p->pos >= p->len) {
            mb_toml_val_free(tbl);
            mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "unclosed inline table");
            return NULL;
        }
        if (p->src[p->pos] == '}') {
            ++p->pos;
            --p->depth;
            return tbl;
        }
        if (!mb_toml_parse_keypath(p, &kp)) {
            mb_toml_val_free(tbl);
            return NULL;
        }
        mb_toml_skip_hspace(p);
        if (p->pos >= p->len || p->src[p->pos] != '=') {
            mb_toml_keypath_free(&kp);
            mb_toml_val_free(tbl);
            mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "expected '=' in inline table");
            return NULL;
        }
        ++p->pos;
        mb_toml_skip_hspace(p);
        val = mb_toml_parse_value(p);
        if (!val) {
            mb_toml_keypath_free(&kp);
            mb_toml_val_free(tbl);
            return NULL;
        }

        mb_buf_init(&joined_key);
        for (i = 0u; i < kp.count; ++i) {
            if (i > 0u && !mb_buf_push_char(&joined_key, '.')) {
                mb_buf_free(&joined_key);
                mb_toml_keypath_free(&kp);
                mb_toml_val_free(val);
                mb_toml_val_free(tbl);
                mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
                return NULL;
            }
            if (!mb_buf_push_cstr(&joined_key, kp.segs[i])) {
                mb_buf_free(&joined_key);
                mb_toml_keypath_free(&kp);
                mb_toml_val_free(val);
                mb_toml_val_free(tbl);
                mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
                return NULL;
            }
        }
        mb_toml_keypath_free(&kp);

        next = (MbTomlEntry *)mb_ws_append_slot(tbl->entries, tbl->entry_count, sizeof(MbTomlEntry));
        if (!next) {
            mb_buf_free(&joined_key);
            mb_toml_val_free(val);
            mb_toml_val_free(tbl);
            mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
            return NULL;
        }
        next[tbl->entry_count].key = joined_key.data;
        next[tbl->entry_count].val = val;
        tbl->entries = next;
        tbl->entry_count += 1u;

        mb_toml_skip_ws_and_comments(p);
        if (p->pos < p->len && p->src[p->pos] == ',') {
            ++p->pos;
            continue;
        }
        if (p->pos < p->len && p->src[p->pos] == '}') {
            ++p->pos;
            --p->depth;
            return tbl;
        }
        mb_toml_val_free(tbl);
        mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "expected ',' or '}' in inline table");
        return NULL;
    }
}

static MbTomlVal *mb_toml_parse_value(MbTomlParser *p) {
    char c;
    MbTomlVal *v;

    if (p->depth >= 64u) {
        mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "TOML value nesting too deep");
        return NULL;
    }
    mb_toml_skip_hspace(p);
    if (p->pos >= p->len) {
        mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "unexpected EOF expecting TOML value");
        return NULL;
    }
    c = p->src[p->pos];
    if (c == '"' || c == '\'') {
        char *s = NULL;
        if (!mb_toml_parse_string(p, &s)) {
            return NULL;
        }
        v = (MbTomlVal *)calloc(1u, sizeof(MbTomlVal));
        if (!v) {
            free(s);
            mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
            return NULL;
        }
        v->kind = MB_TOML_STRING;
        v->str = s;
        return v;
    }
    if (c == '[') {
        return mb_toml_parse_array(p);
    }
    if (c == '{') {
        return mb_toml_parse_inline_table(p);
    }

    /* Boolean or bare scalar (numbers/dates). */
    {
        size_t start = p->pos;
        size_t len;
        while (p->pos < p->len) {
            char ch = p->src[p->pos];
            if (ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n' ||
                ch == ',' || ch == ']' || ch == '}' || ch == '#') {
                break;
            }
            ++p->pos;
        }
        len = p->pos - start;
        if (len == 0u) {
            mb_ws_set_err(p->err, MB_WS_ERR_TOML_SYNTAX, p->path, p->line, "empty TOML value");
            return NULL;
        }
        v = (MbTomlVal *)calloc(1u, sizeof(MbTomlVal));
        if (!v) {
            mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
            return NULL;
        }
        if (len == 4u && memcmp(p->src + start, "true", 4u) == 0) {
            v->kind = MB_TOML_BOOL;
            v->boolean = true;
        } else if (len == 5u && memcmp(p->src + start, "false", 5u) == 0) {
            v->kind = MB_TOML_BOOL;
            v->boolean = false;
        } else {
            v->kind = MB_TOML_SCALAR;
            v->str = mb_ws_strndup(p->src + start, len);
            if (!v->str) {
                free(v);
                mb_ws_set_err(p->err, MB_WS_ERR_OOM, p->path, p->line, "out of memory");
                return NULL;
            }
        }
        return v;
    }
}

/* Helpers to upsert dependencies and features into manifest/workspace tables. */

static MbDepSpec *mb_find_or_add_dep(
    MbDepSpec **deps,
    size_t *dep_count,
    const char *dep_key,
    const char *cfg_expr,
    MbWsError *err
) {
    size_t i;
    MbDepSpec *next;
    for (i = 0u; i < *dep_count; ++i) {
        if (strcmp((*deps)[i].dep_key, dep_key) == 0 &&
            mb_ws_strcmp((*deps)[i].cfg_expr, cfg_expr) == 0) {
            return &(*deps)[i];
        }
    }
    next = (MbDepSpec *)mb_ws_append_slot(*deps, *dep_count, sizeof(MbDepSpec));
    if (!next) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory allocating dep");
        return NULL;
    }
    *deps = next;
    memset(&next[*dep_count], 0, sizeof(MbDepSpec));
    next[*dep_count].dep_key = mb_ws_strdup(dep_key);
    if (!next[*dep_count].dep_key) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
        return NULL;
    }
    if (cfg_expr != NULL && cfg_expr[0] != '\0') {
        next[*dep_count].cfg_expr = mb_ws_strdup(cfg_expr);
        if (!next[*dep_count].cfg_expr) {
            free(next[*dep_count].dep_key);
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
            return NULL;
        }
    }
    next[*dep_count].default_features = true;
    next[*dep_count].default_features_set = false;
    *dep_count += 1u;
    return &next[*dep_count - 1u];
}

static bool mb_dep_apply_field(MbDepSpec *d, const char *field, const MbTomlVal *val, MbWsError *err) {
    if (strcmp(field, "path") == 0 && val->kind == MB_TOML_STRING) {
        free(d->path);
        d->path = mb_ws_strdup(val->str);
        if (!d->path) {
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
            return false;
        }
    } else if (strcmp(field, "package") == 0 && val->kind == MB_TOML_STRING) {
        free(d->package);
        d->package = mb_ws_strdup(val->str);
        if (!d->package) {
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
            return false;
        }
    } else if ((strcmp(field, "default-features") == 0 || strcmp(field, "default_features") == 0) &&
               val->kind == MB_TOML_BOOL) {
        d->default_features = val->boolean;
        d->default_features_set = true;
    } else if (strcmp(field, "optional") == 0 && val->kind == MB_TOML_BOOL) {
        d->optional = val->boolean;
    } else if (strcmp(field, "workspace") == 0 && val->kind == MB_TOML_BOOL) {
        d->workspace = val->boolean;
    } else if (strcmp(field, "features") == 0 && val->kind == MB_TOML_ARRAY) {
        size_t i;
        for (i = 0u; i < val->item_count; ++i) {
            if (val->items[i]->kind == MB_TOML_STRING) {
                if (!mb_strlist_push_unique(&d->features, &d->feature_count, val->items[i]->str, NULL)) {
                    mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                    return false;
                }
            }
        }
    }
    return true;
}

static bool mb_dep_apply_value(MbDepSpec *d, const MbTomlVal *val, MbWsError *err) {
    if (val->kind == MB_TOML_STRING) {
        /* Version string (e.g. `libc = "0.2"`): external dependency, no local path. */
        return true;
    }
    if (val->kind == MB_TOML_TABLE) {
        size_t i;
        for (i = 0u; i < val->entry_count; ++i) {
            if (!mb_dep_apply_field(d, val->entries[i].key, val->entries[i].val, err)) {
                return false;
            }
        }
    }
    return true;
}

static bool mb_manifest_add_feature(
    MbCrateManifest *m,
    const char *feat_name,
    const MbTomlVal *val,
    MbWsError *err
) {
    MbFeatureEntry *next;
    MbFeatureEntry *entry;
    size_t i;

    for (i = 0u; i < m->feature_count; ++i) {
        if (strcmp(m->features[i].name, feat_name) == 0) {
            entry = &m->features[i];
            goto populate;
        }
    }
    next = (MbFeatureEntry *)mb_ws_append_slot(m->features, m->feature_count, sizeof(MbFeatureEntry));
    if (!next) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, m->manifest_path, 0u, "out of memory");
        return false;
    }
    m->features = next;
    entry = &m->features[m->feature_count];
    memset(entry, 0, sizeof(*entry));
    entry->name = mb_ws_strdup(feat_name);
    if (!entry->name) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, m->manifest_path, 0u, "out of memory");
        return false;
    }
    m->feature_count += 1u;

populate:
    if (val->kind == MB_TOML_ARRAY) {
        for (i = 0u; i < val->item_count; ++i) {
            if (val->items[i]->kind == MB_TOML_STRING) {
                if (!mb_strlist_push_unique(&entry->items, &entry->item_count, val->items[i]->str, NULL)) {
                    mb_ws_set_err(err, MB_WS_ERR_OOM, m->manifest_path, 0u, "out of memory");
                    return false;
                }
            }
        }
    }
    return true;
}

typedef enum MbSecKind {
    MB_SEC_NONE = 0,
    MB_SEC_IGNORE,
    MB_SEC_PACKAGE,
    MB_SEC_LIB,
    MB_SEC_BIN,
    MB_SEC_FEATURES,
    MB_SEC_DEPS,
    MB_SEC_DEP_SUB,
    MB_SEC_TARGET_DEPS,
    MB_SEC_TARGET_DEP_SUB,
    MB_SEC_WS_ROOT,
    MB_SEC_WS_PACKAGE,
    MB_SEC_WS_DEPS,
    MB_SEC_WS_DEP_SUB
} MbSecKind;

static bool mb_parse_toml_document(
    const char *src,
    size_t len,
    const char *path,
    MbCrateManifest *manifest,     /* non-NULL when loading a crate */
    MbWorkspaceRoot *ws_out,       /* non-NULL when loading a workspace root */
    bool *out_has_workspace_sec,
    MbWsError *err
) {
    MbTomlParser p;
    MbSecKind sec = MB_SEC_NONE;
    char cur_sub_key[256];
    char cur_cfg_expr[512];
    MbBinTarget *cur_bin = NULL;

    if (len != 0u && memchr(src, 0, len)) {
        mb_ws_set_err(err, MB_WS_ERR_TOML_SYNTAX, path, 0u, "embedded NUL in manifest");
        return false;
    }
    p.src = src;
    p.len = len;
    p.pos = 0u;
    p.line = 1u;
    p.path = path;
    p.err = err;
    p.depth = 0u;

    cur_sub_key[0] = '\0';
    cur_cfg_expr[0] = '\0';
    if (out_has_workspace_sec) {
        *out_has_workspace_sec = false;
    }

    /* Skip optional UTF-8 BOM at start of file. */
    if (p.len >= 3u &&
        (unsigned char)p.src[0] == 0xEFu &&
        (unsigned char)p.src[1] == 0xBBu &&
        (unsigned char)p.src[2] == 0xBFu) {
        p.pos = 3u;
    }

    for (;;) {
        mb_toml_skip_ws_and_comments(&p);
        if (p.pos >= p.len) {
            break;
        }

        if (p.src[p.pos] == '[') {
            bool is_array_tbl = false;
            const char *sub_key = "", *cfg_expr = "";
            MbTomlKeyPath kp;

            ++p.pos;
            if (p.pos < p.len && p.src[p.pos] == '[') {
                is_array_tbl = true;
                ++p.pos;
            }
            if (!mb_toml_parse_keypath(&p, &kp)) {
                return false;
            }
            mb_toml_skip_hspace(&p);
            if (p.pos >= p.len || p.src[p.pos] != ']') {
                mb_toml_keypath_free(&kp);
                mb_ws_set_err(err, MB_WS_ERR_TOML_SYNTAX, path, p.line, "expected ']' closing section header");
                return false;
            }
            ++p.pos;
            if (is_array_tbl) {
                if (p.pos >= p.len || p.src[p.pos] != ']') {
                    mb_toml_keypath_free(&kp);
                    mb_ws_set_err(err, MB_WS_ERR_TOML_SYNTAX, path, p.line, "expected ']]' closing array table");
                    return false;
                }
                ++p.pos;
            }
            if (!mb_toml_expect_line_end(&p)) {
                mb_toml_keypath_free(&kp);
                return false;
            }

            sec = MB_SEC_IGNORE;
            cur_bin = NULL;

            if (!is_array_tbl && kp.count == 1u) {
                if (strcmp(kp.segs[0], "package") == 0) {
                    sec = MB_SEC_PACKAGE;
                } else if (strcmp(kp.segs[0], "lib") == 0) {
                    sec = MB_SEC_LIB;
                } else if (strcmp(kp.segs[0], "features") == 0) {
                    sec = MB_SEC_FEATURES;
                } else if (strcmp(kp.segs[0], "dependencies") == 0) {
                    sec = MB_SEC_DEPS;
                } else if (strcmp(kp.segs[0], "workspace") == 0) {
                    sec = MB_SEC_WS_ROOT;
                    if (out_has_workspace_sec) {
                        *out_has_workspace_sec = true;
                    }
                } else if (strcmp(kp.segs[0], "dev-dependencies") == 0 ||
                           strcmp(kp.segs[0], "build-dependencies") == 0) {
                    sec = MB_SEC_IGNORE;
                }
            } else if (is_array_tbl && kp.count == 1u && strcmp(kp.segs[0], "bin") == 0) {
                if (manifest) {
                    MbBinTarget *next = (MbBinTarget *)mb_ws_append_slot(
                        manifest->bins, manifest->bin_count, sizeof(MbBinTarget)
                    );
                    if (!next) {
                        mb_toml_keypath_free(&kp);
                        mb_ws_set_err(err, MB_WS_ERR_OOM, path, p.line, "out of memory");
                        return false;
                    }
                    manifest->bins = next;
                    cur_bin = &manifest->bins[manifest->bin_count];
                    memset(cur_bin, 0, sizeof(*cur_bin));
                    manifest->bin_count += 1u;
                    sec = MB_SEC_BIN;
                }
            } else if (!is_array_tbl && kp.count == 2u) {
                if (strcmp(kp.segs[0], "dependencies") == 0) {
                    sec = MB_SEC_DEP_SUB;
                    sub_key = kp.segs[1];
                } else if (strcmp(kp.segs[0], "workspace") == 0) {
                    if (out_has_workspace_sec) {
                        *out_has_workspace_sec = true;
                    }
                    if (strcmp(kp.segs[1], "package") == 0) {
                        sec = MB_SEC_WS_PACKAGE;
                    } else if (strcmp(kp.segs[1], "dependencies") == 0) {
                        sec = MB_SEC_WS_DEPS;
                    }
                }
            } else if (!is_array_tbl && kp.count == 3u) {
                if (strcmp(kp.segs[0], "target") == 0 && strcmp(kp.segs[2], "dependencies") == 0) {
                    sec = MB_SEC_TARGET_DEPS;
                    cfg_expr = kp.segs[1];
                } else if (strcmp(kp.segs[0], "workspace") == 0 &&
                           strcmp(kp.segs[1], "dependencies") == 0) {
                    if (out_has_workspace_sec) {
                        *out_has_workspace_sec = true;
                    }
                    sec = MB_SEC_WS_DEP_SUB;
                    sub_key = kp.segs[2];
                }
            } else if (!is_array_tbl && kp.count == 4u) {
                if (strcmp(kp.segs[0], "target") == 0 && strcmp(kp.segs[2], "dependencies") == 0) {
                    sec = MB_SEC_TARGET_DEP_SUB;
                    cfg_expr = kp.segs[1];
                    sub_key = kp.segs[3];
                }
            } else if (!is_array_tbl && kp.count >= 1u && strcmp(kp.segs[0], "workspace") == 0) {
                if (out_has_workspace_sec) {
                    *out_has_workspace_sec = true;
                }
            }

            if (strlen(sub_key) >= sizeof(cur_sub_key) || strlen(cfg_expr) >= sizeof(cur_cfg_expr)) {
                mb_toml_keypath_free(&kp);
                mb_ws_set_err(err, MB_WS_ERR_TOML_SYNTAX, path, p.line, "dependency key or target too long");
                return false;
            }
            memcpy(cur_sub_key, sub_key, strlen(sub_key) + 1u);
            memcpy(cur_cfg_expr, cfg_expr, strlen(cfg_expr) + 1u);
            mb_toml_keypath_free(&kp);
            continue;
        }

        /* Key = Value assignment */
        {
            MbTomlKeyPath kp;
            MbTomlVal *val;
            bool ok = true;

            if (!mb_toml_parse_keypath(&p, &kp)) {
                return false;
            }
            mb_toml_skip_hspace(&p);
            if (p.pos >= p.len || p.src[p.pos] != '=') {
                mb_toml_keypath_free(&kp);
                mb_ws_set_err(err, MB_WS_ERR_TOML_SYNTAX, path, p.line, "expected '=' after key");
                return false;
            }
            ++p.pos;
            val = mb_toml_parse_value(&p);
            if (!val) {
                mb_toml_keypath_free(&kp);
                return false;
            }
            if (!mb_toml_expect_line_end(&p)) {
                mb_toml_keypath_free(&kp);
                mb_toml_val_free(val);
                return false;
            }

            if (manifest != NULL) {
                if (sec == MB_SEC_PACKAGE) {
                    if (kp.count == 1u && strcmp(kp.segs[0], "name") == 0 && val->kind == MB_TOML_STRING) {
                        free(manifest->name);
                        manifest->name = mb_ws_strdup(val->str);
                        ok = (manifest->name != NULL);
                    } else if (kp.count == 1u && strcmp(kp.segs[0], "edition") == 0 &&
                               val->kind == MB_TOML_STRING) {
                        free(manifest->edition);
                        manifest->edition = mb_ws_strdup(val->str);
                        ok = (manifest->edition != NULL);
                    } else if (kp.count == 2u && strcmp(kp.segs[0], "edition") == 0 &&
                               strcmp(kp.segs[1], "workspace") == 0 && val->kind == MB_TOML_BOOL &&
                               val->boolean) {
                        manifest->edition_workspace = true;
                    } else if (kp.count == 1u && strcmp(kp.segs[0], "edition") == 0 &&
                               val->kind == MB_TOML_TABLE) {
                        size_t i;
                        for (i = 0u; i < val->entry_count; ++i) {
                            if (strcmp(val->entries[i].key, "workspace") == 0 &&
                                val->entries[i].val->kind == MB_TOML_BOOL &&
                                val->entries[i].val->boolean) {
                                manifest->edition_workspace = true;
                            }
                        }
                    }
                } else if (sec == MB_SEC_LIB) {
                    if (kp.count == 1u && strcmp(kp.segs[0], "name") == 0 && val->kind == MB_TOML_STRING) {
                        free(manifest->lib_name);
                        manifest->lib_name = mb_ws_strdup(val->str);
                        ok = (manifest->lib_name != NULL);
                    } else if (kp.count == 1u && strcmp(kp.segs[0], "path") == 0 &&
                               val->kind == MB_TOML_STRING) {
                        free(manifest->lib_path);
                        manifest->lib_path = mb_ws_strdup(val->str);
                        manifest->has_lib = true;
                        ok = (manifest->lib_path != NULL);
                    }
                } else if (sec == MB_SEC_BIN && cur_bin != NULL) {
                    if (kp.count == 1u && strcmp(kp.segs[0], "name") == 0 && val->kind == MB_TOML_STRING) {
                        free(cur_bin->name);
                        cur_bin->name = mb_ws_strdup(val->str);
                        ok = (cur_bin->name != NULL);
                    } else if (kp.count == 1u && strcmp(kp.segs[0], "path") == 0 &&
                               val->kind == MB_TOML_STRING) {
                        free(cur_bin->path);
                        cur_bin->path = mb_ws_strdup(val->str);
                        ok = (cur_bin->path != NULL);
                    } else if (kp.count == 1u && strcmp(kp.segs[0], "required-features") == 0 &&
                               val->kind == MB_TOML_ARRAY) {
                        size_t i;
                        for (i = 0u; i < val->item_count && ok; ++i) {
                            if (val->items[i]->kind == MB_TOML_STRING) {
                                ok = mb_strlist_push_unique(
                                    &cur_bin->required_features,
                                    &cur_bin->required_feature_count,
                                    val->items[i]->str,
                                    NULL
                                );
                            }
                        }
                    }
                } else if (sec == MB_SEC_FEATURES && kp.count == 1u) {
                    ok = mb_manifest_add_feature(manifest, kp.segs[0], val, err);
                } else if (sec == MB_SEC_DEPS || sec == MB_SEC_TARGET_DEPS) {
                    const char *cfg_arg = (sec == MB_SEC_TARGET_DEPS) ? cur_cfg_expr : NULL;
                    MbDepSpec *d = mb_find_or_add_dep(
                        &manifest->deps,
                        &manifest->dep_count,
                        kp.segs[0],
                        cfg_arg,
                        err
                    );
                    if (!d) {
                        ok = false;
                    } else if (kp.count == 1u) {
                        ok = mb_dep_apply_value(d, val, err);
                    } else {
                        ok = mb_dep_apply_field(d, kp.segs[1], val, err);
                    }
                } else if (sec == MB_SEC_DEP_SUB || sec == MB_SEC_TARGET_DEP_SUB) {
                    const char *cfg_arg = (sec == MB_SEC_TARGET_DEP_SUB) ? cur_cfg_expr : NULL;
                    MbDepSpec *d = mb_find_or_add_dep(
                        &manifest->deps,
                        &manifest->dep_count,
                        cur_sub_key,
                        cfg_arg,
                        err
                    );
                    if (!d) {
                        ok = false;
                    } else {
                        ok = mb_dep_apply_field(d, kp.segs[0], val, err);
                    }
                }
            }

            if (ok && ws_out != NULL) {
                if (sec == MB_SEC_WS_PACKAGE) {
                    if (kp.count == 1u && strcmp(kp.segs[0], "edition") == 0 &&
                        val->kind == MB_TOML_STRING) {
                        free(ws_out->pkg_edition);
                        ws_out->pkg_edition = mb_ws_strdup(val->str);
                        ok = (ws_out->pkg_edition != NULL);
                    }
                } else if (sec == MB_SEC_WS_DEPS) {
                    MbDepSpec *d = mb_find_or_add_dep(
                        &ws_out->ws_deps,
                        &ws_out->ws_dep_count,
                        kp.segs[0],
                        NULL,
                        err
                    );
                    if (!d) {
                        ok = false;
                    } else if (kp.count == 1u) {
                        ok = mb_dep_apply_value(d, val, err);
                    } else {
                        ok = mb_dep_apply_field(d, kp.segs[1], val, err);
                    }
                } else if (sec == MB_SEC_WS_DEP_SUB) {
                    MbDepSpec *d = mb_find_or_add_dep(
                        &ws_out->ws_deps,
                        &ws_out->ws_dep_count,
                        cur_sub_key,
                        NULL,
                        err
                    );
                    if (!d) {
                        ok = false;
                    } else {
                        ok = mb_dep_apply_field(d, kp.segs[0], val, err);
                    }
                }
            }

            mb_toml_keypath_free(&kp);
            mb_toml_val_free(val);
            if (!ok) {
                if (err && err->code == MB_WS_OK) {
                    mb_ws_set_err(err, MB_WS_ERR_OOM, path, p.line, "out of memory parsing manifest");
                }
                return false;
            }
        }
    }

    return true;
}

bool mb_ws_find_workspace_root(
    const char *start_dir,
    MbWorkspaceRoot *out_ws,
    bool *out_found,
    MbWsError *err
) {
    char cur_dir[4096];

    mb_ws_error_clear(err);
    if (out_ws) {
        memset(out_ws, 0, sizeof(*out_ws));
    }
    if (out_found) {
        *out_found = false;
    }
    if (!start_dir || !out_ws || !out_found) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, start_dir, 0u, "invalid args to find_workspace_root");
        return false;
    }

    if (!mb_normalize_path(start_dir, cur_dir, sizeof(cur_dir), err)) {
        return false;
    }
    MbPathKind start_kind = mb_required_kind(cur_dir, err);
    if (start_kind == MB_PATH_ERROR) { return false; }
    if (start_kind == MB_PATH_FILE) {
        char parent[4096];
        mb_dirname_copy(cur_dir, parent, sizeof(parent));
        memcpy(cur_dir, parent, strlen(parent) + 1u);
    }

    for (;;) {
        char cand[4096];
        const char *sep = cur_dir[strlen(cur_dir) - 1u] == '/' ? "" : "/";
        int n = snprintf(cand, sizeof(cand), "%s%sCargo.toml", cur_dir, sep);
        MbPathKind kind;
        if (n <= 0 || (size_t)n >= sizeof(cand)) {
            mb_ws_set_err(err, MB_WS_ERR_IO, cur_dir, 0u, "workspace manifest path too long");
            return false;
        }
        kind = mb_required_kind(cand, err);
        if (kind == MB_PATH_ERROR) { return false; }
        if (kind == MB_PATH_FILE) {
            char *src = NULL;
            size_t len = 0u;
            bool has_ws = false;
            MbWorkspaceRoot tmp;
            memset(&tmp, 0, sizeof(tmp));

            if (!mb_read_entire_file(cand, &src, &len, err)) {
                return false;
            }
            if (!mb_parse_toml_document(src, len, cand, NULL, &tmp, &has_ws, err)) {
                free(src);
                mb_ws_root_free(&tmp);
                return false;
            }
            free(src);
            if (has_ws) {
                tmp.root_dir = mb_ws_strdup(cur_dir);
                tmp.manifest_path = mb_ws_strdup(cand);
                if (!tmp.root_dir || !tmp.manifest_path) {
                    mb_ws_root_free(&tmp);
                    mb_ws_set_err(err, MB_WS_ERR_OOM, cand, 0u, "out of memory");
                    return false;
                }
                *out_ws = tmp;
                *out_found = true;
                return true;
            }
            mb_ws_root_free(&tmp);
        }

        if (mb_is_root_dir(cur_dir)) {
            break;
        }
        {
            char parent[4096];
            mb_dirname_copy(cur_dir, parent, sizeof(parent));
            if (strcmp(parent, cur_dir) == 0) {
                break;
            }
            memcpy(cur_dir, parent, strlen(parent) + 1u);
        }
    }

    return true;
}

static char *mb_default_lib_name(const char *pkg_name) {
    char *s = mb_ws_strdup(pkg_name);
    size_t i;
    if (!s) {
        return NULL;
    }
    for (i = 0u; s[i] != '\0'; ++i) {
        if (s[i] == '-') {
            s[i] = '_';
        }
    }
    return s;
}

/* The graph index and standalone loader must use exactly the same key. */
static bool mb_manifest_path(const char *input, char *path, size_t cap, MbWsError *err) {
    if (!mb_normalize_path(input, path, cap, err)) {
        return false;
    }
    MbPathKind kind = mb_required_kind(path, err);
    if (kind == MB_PATH_ERROR) { return false; }
    if (kind == MB_PATH_DIR) {
        size_t len = strlen(path);
        const char *suffix = path[len - 1u] == '/' ? "Cargo.toml" : "/Cargo.toml";
        size_t n = strlen(suffix);
        if (n >= cap - len) {
            mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "manifest path too long");
            return false;
        }
        memcpy(path + len, suffix, n + 1u);
    }
    return true;
}

static bool mb_load_manifest(
    const char *manifest_path,
    const MbWorkspaceRoot *ws_root,
    MbCrateManifest *out_manifest,
    MbWsError *err
) {
    char crate_dir[4096];
    char *src = NULL;
    size_t len = 0u;
    MbCrateManifest m;
    size_t i;

    mb_dirname_copy(manifest_path, crate_dir, sizeof(crate_dir));
    if (!mb_read_entire_file(manifest_path, &src, &len, err)) {
        return false;
    }

    memset(&m, 0, sizeof(m));
    m.manifest_path = mb_ws_strdup(manifest_path);
    m.crate_dir = mb_ws_strdup(crate_dir);
    if (!m.manifest_path || !m.crate_dir) {
        free(src);
        mb_ws_crate_free(&m);
        mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
        return false;
    }

    if (!mb_parse_toml_document(src, len, manifest_path, &m, NULL, NULL, err)) {
        free(src);
        mb_ws_crate_free(&m);
        return false;
    }
    free(src);

    if (!m.name || m.name[0] == '\0') {
        mb_ws_set_err(err, MB_WS_ERR_MISSING_FIELD, manifest_path, 0u, "missing [package] name");
        mb_ws_crate_free(&m);
        return false;
    }

    if (m.edition_workspace && ws_root && ws_root->pkg_edition) {
        free(m.edition);
        m.edition = mb_ws_strdup(ws_root->pkg_edition);
    } else if (!m.edition) {
        m.edition = mb_ws_strdup("2021");
    }
    if (!m.edition) {
        mb_ws_crate_free(&m);
        mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
        return false;
    }

    /* Resolve [lib] path or auto-discover src/lib.{bl,rs}. */
    if (m.lib_path != NULL) {
        char norm_lib[4096];
        if (!mb_join_and_normalize(m.crate_dir, m.lib_path, norm_lib, sizeof(norm_lib), err)) {
            mb_ws_crate_free(&m);
            return false;
        }
        free(m.lib_path);
        m.lib_path = mb_ws_strdup(norm_lib);
        if (!m.lib_path) {
            mb_ws_crate_free(&m);
            mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
            return false;
        }
        m.has_lib = true;
    } else {
        char disc_lib[4096];
        MbWsError disc_err;
        mb_ws_error_clear(&disc_err);
        if (mb_ws_discover_crate_root(m.crate_dir, MB_ROOT_LIB, disc_lib, sizeof(disc_lib), &disc_err)) {
            m.lib_path = mb_ws_strdup(disc_lib);
            if (!m.lib_path) {
                mb_ws_crate_free(&m);
                mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
                return false;
            }
            m.has_lib = true;
        } else if (disc_err.code != MB_WS_ERR_NOT_FOUND) {
            if (err) {
                *err = disc_err;
            }
            mb_ws_crate_free(&m);
            return false;
        }
    }

    if (m.has_lib && !m.lib_name) {
        m.lib_name = mb_default_lib_name(m.name);
        if (!m.lib_name) {
            mb_ws_crate_free(&m);
            mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
            return false;
        }
    }

    /* Resolve explicit [[bin]] paths and auto-discover default src/main.{bl,rs}. */
    for (i = 0u; i < m.bin_count; ++i) {
        if (m.bins[i].path != NULL) {
            char norm_bin[4096];
            if (!mb_join_and_normalize(m.crate_dir, m.bins[i].path, norm_bin, sizeof(norm_bin), err)) {
                mb_ws_crate_free(&m);
                return false;
            }
            free(m.bins[i].path);
            m.bins[i].path = mb_ws_strdup(norm_bin);
            if (!m.bins[i].path) {
                mb_ws_crate_free(&m);
                mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
                return false;
            }
        } else if (m.bins[i].name != NULL) {
            char bl1[4096], rs1[4096], pick[4096];
            bool found = false;
            int nbl = snprintf(bl1, sizeof(bl1), "%s/src/bin/%s.bl", m.crate_dir, m.bins[i].name);
            int nrs = snprintf(rs1, sizeof(rs1), "%s/src/bin/%s.rs", m.crate_dir, m.bins[i].name);
            if (nbl < 0 || (size_t)nbl >= sizeof(bl1) || nrs < 0 || (size_t)nrs >= sizeof(rs1)) {
                mb_ws_set_err(err, MB_WS_ERR_IO, manifest_path, 0u, "binary source path too long");
                mb_ws_crate_free(&m);
                return false;
            }
            if (!mb_pick_bl_or_rs(m.crate_dir, bl1, rs1, pick, sizeof(pick), &found, err)) {
                mb_ws_crate_free(&m);
                return false;
            }
            if (found) {
                m.bins[i].path = mb_ws_strdup(pick);
                if (!m.bins[i].path) {
                    mb_ws_crate_free(&m);
                    mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
                    return false;
                }
            }
        }
    }

    if (m.bin_count == 0u) {
        char disc_main[4096];
        MbWsError disc_err;
        mb_ws_error_clear(&disc_err);
        if (mb_ws_discover_crate_root(m.crate_dir, MB_ROOT_BIN, disc_main, sizeof(disc_main), &disc_err)) {
            MbBinTarget *next = (MbBinTarget *)calloc(1u, sizeof(MbBinTarget));
            if (!next) {
                mb_ws_crate_free(&m);
                mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
                return false;
            }
            next[0].name = mb_ws_strdup(m.name);
            next[0].path = mb_ws_strdup(disc_main);
            if (!next[0].name || !next[0].path) {
                free(next[0].name);
                free(next[0].path);
                free(next);
                mb_ws_crate_free(&m);
                mb_ws_set_err(err, MB_WS_ERR_OOM, manifest_path, 0u, "out of memory");
                return false;
            }
            m.bins = next;
            m.bin_count = 1u;
        } else if (disc_err.code != MB_WS_ERR_NOT_FOUND) {
            if (err) {
                *err = disc_err;
            }
            mb_ws_crate_free(&m);
            return false;
        }
    }

    *out_manifest = m;
    return true;
}

bool mb_ws_load_crate(
    const char *manifest_or_dir,
    const MbWorkspaceRoot *ws_root,
    MbCrateManifest *out_manifest,
    MbWsError *err
) {
    char path[4096];
    mb_ws_error_clear(err);
    if (out_manifest) {
        memset(out_manifest, 0, sizeof(*out_manifest));
    }
    if (!manifest_or_dir || !out_manifest) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, manifest_or_dir, 0u, "invalid args to load_crate");
        return false;
    }
    return mb_manifest_path(manifest_or_dir, path, sizeof(path), err) &&
           mb_load_manifest(path, ws_root, out_manifest, err);
}

/* =========================================================================
 * Section 4: Multi-Crate Dependency Graph & Deterministic Kahn Topo Sort
 * ========================================================================= */

void mb_ws_graph_free(MbWorkspaceGraph *g) {
    size_t i;
    if (!g) {
        return;
    }
    mb_ws_root_free(&g->workspace);
    for (i = 0u; g->nodes && i < g->node_count; ++i) {
        mb_ws_crate_free(&g->nodes[i].manifest);
        mb_strlist_free(g->nodes[i].active_features, g->nodes[i].active_feature_count);
        free(g->nodes[i].dep_indices);
    }
    free(g->nodes);
    free(g->topo_order);
    mb_strlist_free(g->external_deps, g->external_dep_count);
    memset(g, 0, sizeof(*g));
}

static const MbDepSpec *mb_ws_lookup_dep(const MbWorkspaceRoot *ws, const char *name) {
    size_t i;
    if (!ws || !name) {
        return NULL;
    }
    for (i = 0u; i < ws->ws_dep_count; ++i) {
        if (strcmp(ws->ws_deps[i].dep_key, name) == 0) {
            return &ws->ws_deps[i];
        }
    }
    return NULL;
}

static bool mb_crate_has_feature_def(const MbCrateManifest *m, const char *feat) {
    size_t i;
    for (i = 0u; i < m->feature_count; ++i) {
        if (strcmp(m->features[i].name, feat) == 0) {
            return true;
        }
    }
    return false;
}

static bool mb_crate_has_explicit_dep_syntax(const MbCrateManifest *m, const char *dep_key) {
    size_t i;
    size_t j;
    size_t key_len = strlen(dep_key);
    for (i = 0u; i < m->feature_count; ++i) {
        for (j = 0u; j < m->features[i].item_count; ++j) {
            const char *item = m->features[i].items[j];
            if (strncmp(item, "dep:", 4u) == 0 && strcmp(item + 4u, dep_key) == 0 &&
                strlen(item + 4u) == key_len) {
                return true;
            }
        }
    }
    return false;
}

static bool mb_dep_is_activated(const MbGraphNode *node, const char *dep_key) {
    size_t i;
    size_t j;
    const MbCrateManifest *m = &node->manifest;

    /* 1. Check active features expanding to "dep:<dep_key>" or "<dep_key>/<subfeat>" */
    for (i = 0u; i < node->active_feature_count; ++i) {
        const char *af = node->active_features[i];
        size_t fidx;

        /* Implicit optional dep feature (when not suppressed by explicit dep: syntax). */
        if (strcmp(af, dep_key) == 0 && !mb_crate_has_explicit_dep_syntax(m, dep_key)) {
            return true;
        }

        for (fidx = 0u; fidx < m->feature_count; ++fidx) {
            if (strcmp(m->features[fidx].name, af) != 0) {
                continue;
            }
            for (j = 0u; j < m->features[fidx].item_count; ++j) {
                const char *item = m->features[fidx].items[j];
                if (strncmp(item, "dep:", 4u) == 0 && strcmp(item + 4u, dep_key) == 0) {
                    return true;
                }
                {
                    const char *slash = strchr(item, '/');
                    if (slash != NULL) {
                        size_t prefix_len = (size_t)(slash - item);
                        bool weak = (prefix_len > 0u && item[prefix_len - 1u] == '?');
                        if (!weak && prefix_len == strlen(dep_key) &&
                            memcmp(item, dep_key, prefix_len) == 0) {
                            return true;
                        }
                    } else if (strcmp(item, dep_key) == 0 &&
                               !mb_crate_has_feature_def(m, dep_key)) {
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

static bool mb_node_enable_feature_closure(MbGraphNode *node, const char *feat, bool *out_changed) {
    bool added = false;
    size_t scan_idx;

    if (!mb_strlist_push_unique(&node->active_features, &node->active_feature_count, feat, &added)) {
        return false;
    }
    if (!added) {
        return true;
    }
    if (out_changed) {
        *out_changed = true;
    }

    /* Transitive expansion inside this crate's [features] table. */
    for (scan_idx = 0u; scan_idx < node->active_feature_count; ++scan_idx) {
        const char *af = node->active_features[scan_idx];
        size_t fi;
        for (fi = 0u; fi < node->manifest.feature_count; ++fi) {
            size_t ji;
            if (strcmp(node->manifest.features[fi].name, af) != 0) {
                continue;
            }
            for (ji = 0u; ji < node->manifest.features[fi].item_count; ++ji) {
                const char *item = node->manifest.features[fi].items[ji];
                if (strncmp(item, "dep:", 4u) == 0 || strchr(item, '/') != NULL) {
                    continue;
                }
                if (mb_crate_has_feature_def(&node->manifest, item)) {
                    bool sub_added = false;
                    if (!mb_strlist_push_unique(
                            &node->active_features,
                            &node->active_feature_count,
                            item,
                            &sub_added
                        )) {
                        return false;
                    }
                    if (sub_added && out_changed) {
                        *out_changed = true;
                    }
                }
            }
        }
    }
    return true;
}

static bool mb_eval_target_spec(
    const char *spec,
    const MbTargetCfg *base_cfg,
    const MbGraphNode *node,
    bool *out_match,
    MbWsError *err
) {
    const char *p = spec;

    while (*p != '\0' && isspace((unsigned char)*p)) {
        ++p;
    }
    if (strncmp(p, "cfg", 3u) == 0) {
        const char *q = p + 3u;
        while (*q != '\0' && isspace((unsigned char)*q)) {
            ++q;
        }
        if (*q == '(') {
            return mb_cfg_eval_for_node(spec, base_cfg, node, out_match, err);
        }
    }

    /* Target triple fallback (e.g. aarch64-apple-darwin, x86_64-unknown-linux-gnu). */
    *out_match = false;
    if (base_cfg->target_arch != NULL && base_cfg->target_os != NULL) {
        bool arch_ok = (strstr(spec, base_cfg->target_arch) != NULL);
        bool os_ok = (strstr(spec, base_cfg->target_os) != NULL) ||
                     (strcmp(base_cfg->target_os, "macos") == 0 && strstr(spec, "darwin") != NULL);
        *out_match = (arch_ok && os_ok);
    }
    return true;
}

/* Only needed while constructing the graph. Store node indices plus one so
 * realloc never invalidates a key and zero marks an empty slot. */
typedef struct MbManifestIndex {
    size_t *slots;
    size_t node_cap;
} MbManifestIndex;

static uint64_t mb_fnv1a_bytes(const void *data, size_t len);

static size_t mb_manifest_slot(const MbWorkspaceGraph *g, const MbManifestIndex *index,
                               const char *path) {
    size_t mask = 2u * index->node_cap - 1u;
    size_t slot = (size_t)mb_fnv1a_bytes(path, strlen(path)) & mask;
    while (index->slots[slot] != 0u) {
        size_t id = index->slots[slot] - 1u;
        if (strcmp(g->nodes[id].manifest.manifest_path, path) == 0) {
            break;
        }
        slot = (slot + 1u) & mask;
    }
    return slot;
}

static bool mb_graph_grow(MbWorkspaceGraph *g, MbManifestIndex *index) {
    size_t cap, i;
    size_t *slots;
    MbGraphNode *nodes;
    if (index->node_cap > SIZE_MAX / 2u) {
        return false;
    }
    cap = index->node_cap ? index->node_cap * 2u : 16u;
    if (cap > SIZE_MAX / sizeof(*nodes) || cap > SIZE_MAX / sizeof(*slots) / 2u) {
        return false;
    }
    slots = (size_t *)calloc(2u * cap, sizeof(*slots));
    if (!slots) {
        return false;
    }
    nodes = (MbGraphNode *)realloc(g->nodes, cap * sizeof(*nodes));
    if (!nodes) {
        free(slots);
        return false;
    }
    g->nodes = nodes;
    free(index->slots);
    index->slots = slots;
    index->node_cap = cap;
    for (i = 0u; i < g->node_count; ++i) {
        size_t slot = mb_manifest_slot(g, index, nodes[i].manifest.manifest_path);
        slots[slot] = i + 1u;
    }
    return true;
}

static bool mb_graph_add_node(
    MbWorkspaceGraph *g,
    MbManifestIndex *index,
    const char *manifest_or_dir,
    size_t *out_idx,
    MbWsError *err
) {
    char path[4096];
    size_t slot = 0u;
    MbGraphNode *node;

    if (!mb_manifest_path(manifest_or_dir, path, sizeof(path), err)) {
        return false;
    }
    if (index->node_cap) {
        slot = mb_manifest_slot(g, index, path);
        if (index->slots[slot]) {
            *out_idx = index->slots[slot] - 1u;
            return true;
        }
    }
    if (g->node_count == index->node_cap) {
        if (!mb_graph_grow(g, index)) {
            mb_ws_set_err(err, MB_WS_ERR_OOM, path, 0u, "cannot grow workspace graph");
            return false;
        }
        slot = mb_manifest_slot(g, index, path);
    }
    node = &g->nodes[g->node_count];
    memset(node, 0, sizeof(*node));
    if (!mb_load_manifest(path, g->has_workspace ? &g->workspace : NULL, &node->manifest, err)) {
        return false;
    }
    *out_idx = g->node_count;
    g->node_count += 1u;
    index->slots[slot] = g->node_count;
    return true;
}

static bool mb_node_add_dep_edge(MbGraphNode *node, size_t dep_idx, bool *out_added) {
    size_t i;
    size_t *next;
    if (out_added) {
        *out_added = false;
    }
    for (i = 0u; i < node->dep_count; ++i) {
        if (node->dep_indices[i] == dep_idx) {
            return true;
        }
    }
    next = (size_t *)mb_ws_append_slot(node->dep_indices, node->dep_count, sizeof(*next));
    if (!next) {
        return false;
    }
    next[node->dep_count] = dep_idx;
    node->dep_indices = next;
    node->dep_count += 1u;
    if (out_added) {
        *out_added = true;
    }
    return true;
}

static int mb_node_lex_cmp(const MbWorkspaceGraph *g, size_t a, size_t b) {
    int c = strcmp(g->nodes[a].manifest.name, g->nodes[b].manifest.name);
    if (c != 0) {
        return c;
    }
    return strcmp(g->nodes[a].manifest.manifest_path, g->nodes[b].manifest.manifest_path);
}

/* Binary min-heap ordered by lexicographic (crate_name, manifest_path). */
typedef struct MbMinHeap {
    size_t *data;
    size_t len;
    size_t cap;
} MbMinHeap;

static void mb_heap_push(MbMinHeap *h, const MbWorkspaceGraph *g, size_t val) {
    size_t i = h->len++;
    h->data[i] = val;
    while (i > 0u) {
        size_t parent = (i - 1u) / 2u;
        if (mb_node_lex_cmp(g, h->data[i], h->data[parent]) < 0) {
            size_t tmp = h->data[i];
            h->data[i] = h->data[parent];
            h->data[parent] = tmp;
            i = parent;
        } else {
            break;
        }
    }
}

static size_t mb_heap_pop(MbMinHeap *h, const MbWorkspaceGraph *g) {
    size_t top = h->data[0];
    size_t i = 0u;
    h->len -= 1u;
    if (h->len == 0u) {
        return top;
    }
    h->data[0] = h->data[h->len];
    for (;;) {
        size_t left = 2u * i + 1u;
        size_t right = 2u * i + 2u;
        size_t smallest = i;
        if (left < h->len && mb_node_lex_cmp(g, h->data[left], h->data[smallest]) < 0) {
            smallest = left;
        }
        if (right < h->len && mb_node_lex_cmp(g, h->data[right], h->data[smallest]) < 0) {
            smallest = right;
        }
        if (smallest == i) {
            break;
        }
        {
            size_t tmp = h->data[i];
            h->data[i] = h->data[smallest];
            h->data[smallest] = tmp;
            i = smallest;
        }
    }
    return top;
}

static bool mb_kahn_topo_sort(MbWorkspaceGraph *g, MbWsError *err) {
    size_t n = g->node_count;
    size_t *in_deg = NULL;
    size_t **dependents = NULL;
    size_t *dep_counts = NULL;
    MbMinHeap heap;
    size_t i;
    size_t j;
    bool ok = false;

    memset(&heap, 0, sizeof(heap));
    if (n == 0u) {
        return true;
    }

    in_deg = (size_t *)calloc(n, sizeof(size_t));
    dependents = (size_t **)calloc(n, sizeof(size_t *));
    dep_counts = (size_t *)calloc(n, sizeof(size_t));
    heap.data = (size_t *)malloc(n * sizeof(size_t));
    g->topo_order = (size_t *)malloc(n * sizeof(size_t));
    if (!in_deg || !dependents || !dep_counts || !heap.data || !g->topo_order) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory in topological sort");
        goto cleanup;
    }
    heap.cap = n;
    g->topo_count = 0u;

    /* Edge direction for build order: dependency -> dependent. */
    for (i = 0u; i < n; ++i) {
        in_deg[i] = g->nodes[i].dep_count;
        for (j = 0u; j < g->nodes[i].dep_count; ++j) {
            size_t dep = g->nodes[i].dep_indices[j];
            size_t *next = (size_t *)mb_ws_append_slot(dependents[dep], dep_counts[dep], sizeof(*next));
            if (!next) {
                mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory building reverse edges");
                goto cleanup;
            }
            next[dep_counts[dep]++] = i;
            dependents[dep] = next;
        }
    }

    for (i = 0u; i < n; ++i) {
        if (in_deg[i] == 0u) {
            mb_heap_push(&heap, g, i);
        }
    }

    while (heap.len > 0u) {
        size_t u = mb_heap_pop(&heap, g);
        g->topo_order[g->topo_count++] = u;
        for (j = 0u; j < dep_counts[u]; ++j) {
            size_t v = dependents[u][j];
            in_deg[v] -= 1u;
            if (in_deg[v] == 0u) {
                mb_heap_push(&heap, g, v);
            }
        }
    }

    if (g->topo_count < n) {
        /* Every vertex left by Kahn has a remaining dependency. Follow
         * one per vertex until we revisit a vertex, reusing the empty
         * heap for the path and the reverse edge counts for positions. */
        size_t *stack = heap.data;
        size_t stack_len = 0u;
        size_t u = 0u;
        size_t cyc_start;
        MbBuf desc;
        bool complete = true;
        memset(dep_counts, 0, n * sizeof(*dep_counts));
        while (in_deg[u] == 0u) {
            ++u;
        }
        while (dep_counts[u] == 0u) {
            const MbGraphNode *node = &g->nodes[u];
            stack[stack_len++] = u;
            dep_counts[u] = stack_len;
            for (j = 0u; j < node->dep_count; ++j) {
                size_t dep = node->dep_indices[j];
                if (in_deg[dep] != 0u) {
                    u = dep;
                    break;
                }
            }
        }
        cyc_start = dep_counts[u] - 1u;
        mb_buf_init(&desc);
        for (i = cyc_start; complete && i < stack_len; ++i) {
            complete = mb_buf_push_cstr(&desc, g->nodes[stack[i]].manifest.name) &&
                       mb_buf_push_cstr(&desc, " -> ");
        }
        if (complete && mb_buf_push_cstr(&desc, g->nodes[u].manifest.name)) {
            mb_ws_set_err(err, MB_WS_ERR_CYCLE, g->nodes[u].manifest.manifest_path,
                          0u, "dependency cycle detected: %s", desc.data);
        } else {
            mb_ws_set_err(err, MB_WS_ERR_CYCLE, g->nodes[u].manifest.manifest_path,
                          0u, "dependency cycle detected (out of memory formatting cycle)");
        }
        mb_buf_free(&desc);
        goto cleanup;
    }

    ok = true;

cleanup:
    if (dependents) {
        for (i = 0u; i < n; ++i) {
            free(dependents[i]);
        }
    }
    free(dependents);
    free(dep_counts);
    free(in_deg);
    free(heap.data);
    return ok;
}

bool mb_ws_resolve_graph(
    const char *root_manifest_or_dir,
    const MbResolveOpts *opts,
    MbWorkspaceGraph *out_graph,
    MbWsError *err
) {
    MbTargetCfg host_cfg;
    const MbTargetCfg *target_cfg;
    MbWorkspaceGraph g;
    MbManifestIndex manifests = {0};
    size_t root_idx = 0u;
    size_t i;
    bool changed;
    unsigned iter_guard = 0u;

    mb_ws_error_clear(err);
    if (out_graph) {
        memset(out_graph, 0, sizeof(*out_graph));
    }
    if (!root_manifest_or_dir || !out_graph || (opts && opts->root_feature_count && !opts->root_features)) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, root_manifest_or_dir, 0u, "invalid args to resolve_graph");
        return false;
    }

    memset(&g, 0, sizeof(g));
    host_cfg = mb_target_cfg_host();
    target_cfg = (opts && opts->target_cfg) ? opts->target_cfg : &host_cfg;

    /* Discover enclosing [workspace] root if present. */
    {
        const char *ws_start = (opts && opts->workspace_root_override)
                                   ? opts->workspace_root_override
                                   : root_manifest_or_dir;
        if (!mb_ws_find_workspace_root(ws_start, &g.workspace, &g.has_workspace, err)) {
            goto fail;
        }
    }

    /* Load root crate. */
    if (!mb_graph_add_node(&g, &manifests, root_manifest_or_dir, &root_idx, err)) {
        goto fail;
    }

    /* Seed root crate active features. */
    if (!(opts && opts->no_default_features) &&
        mb_crate_has_feature_def(&g.nodes[root_idx].manifest, "default")) {
        if (!mb_node_enable_feature_closure(&g.nodes[root_idx], "default", NULL)) {
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
            goto fail;
        }
    }
    if (opts) {
        for (i = 0u; i < opts->root_feature_count; ++i) {
            if (opts->root_features[i] != NULL) {
                if (!mb_node_enable_feature_closure(&g.nodes[root_idx], opts->root_features[i], NULL)) {
                    mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                    goto fail;
                }
            }
        }
    }

    /* Fixed-point resolution of transitive dependencies + feature unification. */
    do {
        size_t node_idx;
        changed = false;
        if (++iter_guard > 4096u) {
            mb_ws_set_err(err, MB_WS_ERR_CYCLE, NULL, 0u, "feature/dependency resolution did not converge");
            goto fail;
        }

        for (node_idx = 0u; node_idx < g.node_count; ++node_idx) {
            size_t di;
            size_t dep_total = g.nodes[node_idx].manifest.dep_count;
            for (di = 0u; di < dep_total; ++di) {
                /* Re-fetch pointers because g.nodes may realloc on mb_graph_add_node. */
                MbGraphNode *node = &g.nodes[node_idx];
                const MbDepSpec *dep = &node->manifest.deps[di];
                const MbDepSpec *ws_dep = NULL;
                const char *lookup_name = dep->package ? dep->package : dep->dep_key;
                char resolved_dep_dir[4096];
                bool has_local_path = false;
                bool use_default_feats = dep->default_features;
                size_t target_idx = 0u;
                bool edge_added = false;
                size_t fi;

                /* 1. Evaluate [target.'cfg(...)'.dependencies] guard if present. */
                if (dep->cfg_expr != NULL && dep->cfg_expr[0] != '\0') {
                    bool match = false;
                    if (!mb_eval_target_spec(dep->cfg_expr, target_cfg, node, &match, err)) {
                        goto fail;
                    }
                    if (!match) {
                        continue;
                    }
                }

                /* 2. Check optional dependency activation. */
                if (dep->optional && !mb_dep_is_activated(node, dep->dep_key)) {
                    continue;
                }

                /* 3. Resolve workspace inheritance / local path. */
                if (dep->workspace) {
                    if (!g.has_workspace) {
                        mb_ws_set_err(
                            err,
                            MB_WS_ERR_NOT_FOUND,
                            node->manifest.manifest_path,
                            0u,
                            "dependency '%s' sets workspace = true but no [workspace] root was found",
                            dep->dep_key
                        );
                        goto fail;
                    }
                    ws_dep = mb_ws_lookup_dep(&g.workspace, lookup_name);
                    if (!ws_dep && dep->package != NULL) {
                        ws_dep = mb_ws_lookup_dep(&g.workspace, dep->dep_key);
                    }
                    if (!ws_dep) {
                        mb_ws_set_err(
                            err,
                            MB_WS_ERR_NOT_FOUND,
                            node->manifest.manifest_path,
                            0u,
                            "workspace dependency '%s' not found in [workspace.dependencies]",
                            lookup_name
                        );
                        goto fail;
                    }
                    if (!dep->default_features_set) {
                        use_default_feats = ws_dep->default_features;
                    }
                    if (ws_dep->path != NULL) {
                        if (!mb_join_and_normalize(
                                g.workspace.root_dir,
                                ws_dep->path,
                                resolved_dep_dir,
                                sizeof(resolved_dep_dir),
                                err
                            )) {
                            goto fail;
                        }
                        has_local_path = true;
                    }
                } else if (dep->path != NULL) {
                    if (!mb_join_and_normalize(
                            node->manifest.crate_dir,
                            dep->path,
                            resolved_dep_dir,
                            sizeof(resolved_dep_dir),
                            err
                        )) {
                        goto fail;
                    }
                    has_local_path = true;
                }

                if (!has_local_path) {
                    bool allow_ext = (opts != NULL) ? opts->allow_external_deps : true;
                    if (!allow_ext) {
                        mb_ws_set_err(
                            err,
                            MB_WS_ERR_NOT_FOUND,
                            node->manifest.manifest_path,
                            0u,
                            "external non-path dependency '%s' disallowed in strict local mode",
                            lookup_name
                        );
                        goto fail;
                    }
                    if (!mb_strlist_push_unique(&g.external_deps, &g.external_dep_count, lookup_name, NULL)) {
                        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                        goto fail;
                    }
                    continue;
                }

                /* 4. Load target crate (deduplicated by canonical manifest path). */
                {
                    size_t prev_count = g.node_count;
                    if (!mb_graph_add_node(&g, &manifests, resolved_dep_dir, &target_idx, err)) {
                        goto fail;
                    }
                    if (g.node_count > prev_count) {
                        changed = true;
                    }
                }

                /* Re-fetch pointers after potential realloc in mb_graph_add_node. */
                node = &g.nodes[node_idx];
                dep = &node->manifest.deps[di];

                if (!mb_node_add_dep_edge(node, target_idx, &edge_added)) {
                    mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                    goto fail;
                }
                if (edge_added) {
                    changed = true;
                }

                /* 5. Propagate default + explicit + forwarded features to target crate. */
                if (use_default_feats &&
                    mb_crate_has_feature_def(&g.nodes[target_idx].manifest, "default")) {
                    bool fc = false;
                    if (!mb_node_enable_feature_closure(&g.nodes[target_idx], "default", &fc)) {
                        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                        goto fail;
                    }
                    if (fc) {
                        changed = true;
                    }
                }
                if (ws_dep != NULL) {
                    for (fi = 0u; fi < ws_dep->feature_count; ++fi) {
                        bool fc = false;
                        if (!mb_node_enable_feature_closure(
                                &g.nodes[target_idx], ws_dep->features[fi], &fc
                            )) {
                            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                            goto fail;
                        }
                        if (fc) {
                            changed = true;
                        }
                    }
                }
                for (fi = 0u; fi < dep->feature_count; ++fi) {
                    bool fc = false;
                    if (!mb_node_enable_feature_closure(&g.nodes[target_idx], dep->features[fi], &fc)) {
                        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                        goto fail;
                    }
                    if (fc) {
                        changed = true;
                    }
                }

                /* Forward `dep_key/sub_feat` and `dep_key?/sub_feat` from active features. */
                for (fi = 0u; fi < node->active_feature_count; ++fi) {
                    const char *af = node->active_features[fi];
                    size_t fdef;
                    for (fdef = 0u; fdef < node->manifest.feature_count; ++fdef) {
                        size_t ji;
                        if (strcmp(node->manifest.features[fdef].name, af) != 0) {
                            continue;
                        }
                        for (ji = 0u; ji < node->manifest.features[fdef].item_count; ++ji) {
                            const char *item = node->manifest.features[fdef].items[ji];
                            const char *slash = strchr(item, '/');
                            if (slash != NULL) {
                                size_t plen = (size_t)(slash - item);
                                if (plen > 0u && item[plen - 1u] == '?') {
                                    --plen;
                                }
                                if (plen == strlen(dep->dep_key) &&
                                    memcmp(item, dep->dep_key, plen) == 0) {
                                    bool fc = false;
                                    if (!mb_node_enable_feature_closure(
                                            &g.nodes[target_idx], slash + 1, &fc
                                        )) {
                                        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
                                        goto fail;
                                    }
                                    if (fc) {
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    } while (changed);

    /* Compute exact deterministic topological order (Kahn + lexicographic tie-breaking). */
    if (!mb_kahn_topo_sort(&g, err)) {
        goto fail;
    }

    free(manifests.slots);
    *out_graph = g;
    return true;

fail:
    free(manifests.slots);
    mb_ws_graph_free(&g);
    return false;
}

bool mb_ws_select_subgraph(
    const MbWorkspaceGraph *graph,
    const char *pkg_or_lib_name,
    size_t *out_root_idx,
    size_t *out_order,
    size_t out_cap,
    size_t *out_count,
    MbWsError *err
) {
    size_t root_idx;
    size_t i;
    size_t reachable_count = 0u;
    size_t order_count = 0u;
    bool *reachable;
    size_t *queue;
    const char *path = NULL;

    mb_ws_error_clear(err);
    if (graph != NULL) {
        path = graph->workspace.manifest_path;
        if (path == NULL && graph->node_count > 0u && graph->nodes != NULL) {
            path = graph->nodes[0].manifest.manifest_path;
        }
    }
    if (!graph || !pkg_or_lib_name || !pkg_or_lib_name[0] || !out_root_idx || !out_order
        || !out_count || out_cap < graph->topo_count
        || (graph->node_count != 0u && !graph->nodes)
        || (graph->topo_count != 0u && !graph->topo_order)) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "invalid subgraph selection arguments");
        return false;
    }

    /* Bootstrap feeds --print-graph's library names back to --workspace-pkg.
     * A package can share another node's library name, so retain library
     * precedence but never choose between two matches by discovery order. */
    root_idx = graph->node_count;
    for (unsigned pass = 0u; pass < 2u && root_idx == graph->node_count; ++pass) {
        for (i = 0u; i < graph->node_count; ++i) {
            const MbCrateManifest *manifest = &graph->nodes[i].manifest;
            const char *name = pass == 0u ? manifest->lib_name : manifest->name;
            if (!name || strcmp(name, pkg_or_lib_name) != 0) {
                continue;
            }
            if (root_idx != graph->node_count) {
                const char *first = graph->nodes[root_idx].manifest.manifest_path;
                mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, manifest->manifest_path, 0u,
                              "ambiguous crate '%s', also matched by '%s'",
                              pkg_or_lib_name, first ? first : "<unknown manifest>");
                return false;
            }
            root_idx = i;
        }
    }
    if (root_idx == graph->node_count) {
        mb_ws_set_err(err, MB_WS_ERR_NOT_FOUND, path, 0u, "crate '%s' not found in workspace graph", pkg_or_lib_name);
        return false;
    }

    reachable = (bool *)calloc(graph->node_count, sizeof(*reachable));
    queue = (size_t *)calloc(graph->node_count, sizeof(*queue));
    if (!reachable || !queue) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, path, 0u, "out of memory selecting crate '%s'", pkg_or_lib_name);
        free(queue);
        free(reachable);
        return false;
    }

    reachable[root_idx] = true;
    queue[reachable_count++] = root_idx;
    for (i = 0u; i < reachable_count; ++i) {
        const MbGraphNode *node = &graph->nodes[queue[i]];
        if (node->dep_count && !node->dep_indices) {
            mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "missing dependency indices");
            free(queue);
            free(reachable);
            return false;
        }
        size_t j;
        for (j = 0u; j < node->dep_count; ++j) {
            size_t dep_idx = node->dep_indices[j];
            if (dep_idx >= graph->node_count) {
                mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "dependency index out of range in workspace graph");
                free(queue);
                free(reachable);
                return false;
            }
            if (!reachable[dep_idx]) {
                reachable[dep_idx] = true;
                queue[reachable_count++] = dep_idx;
            }
        }
    }

    for (i = 0u; i < graph->topo_count; ++i) {
        size_t idx = graph->topo_order[i];
        if (idx >= graph->node_count) {
            mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "topological index out of range in workspace graph");
            free(queue);
            free(reachable);
            return false;
        }
        if (reachable[idx]) {
            out_order[order_count++] = idx;
            reachable[idx] = false;
        }
    }

    free(queue);
    free(reachable);
    if (order_count != reachable_count) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, path, 0u, "incomplete subgraph in topological order");
        return false;
    }
    *out_root_idx = root_idx;
    *out_count = order_count;
    return true;
}

/* =========================================================================
 * Section 5: Cross-Crate Public Interface Table (.mbi format, O(1) lookup)
 * ========================================================================= */

static uint64_t mb_fnv1a_update(uint64_t hash, const void *data, size_t len) {
    const unsigned char *p = (const unsigned char *)data;
    size_t i;
    for (i = 0u; i < len; ++i) {
        hash ^= (uint64_t)p[i];
        hash *= UINT64_C(1099511628211);
    }
    return hash;
}

static uint64_t mb_fnv1a_bytes(const void *data, size_t len) {
    return mb_fnv1a_update(UINT64_C(14695981039346656037), data, len);
}

static uint64_t mb_mbi_key_hash(const char *mod_path, const char *name) {
    uint64_t h = UINT64_C(14695981039346656037);
    const char sep = '\x1f';
    if (mod_path) {
        h = mb_fnv1a_update(h, mod_path, strlen(mod_path));
    }
    h = mb_fnv1a_update(h, &sep, 1u);
    if (name) {
        h = mb_fnv1a_update(h, name, strlen(name));
    }
    return h;
}

static void mb_export_sym_free(MbExportSym *s) {
    free(s->module_path);
    free(s->name);
    free(s->c_symbol);
    free(s->signature);
    free(s->reexport_target);
    free(s->generics);
    free(s->detail);
    memset(s, 0, sizeof(*s));
}

void mb_mbi_init(MbCrateIface *iface, const char *crate_name, const char *edition, uint64_t source_digest) {
    if (!iface) { return; }
    memset(iface, 0, sizeof(*iface));
    iface->crate_name = mb_ws_strdup(crate_name ? crate_name : "");
    iface->edition = mb_ws_strdup(edition ? edition : "2024");
    if (!iface->crate_name || !iface->edition) {
        mb_mbi_free(iface);
        return;
    }
    iface->source_digest = source_digest;
}

void mb_mbi_free(MbCrateIface *iface) {
    size_t i;
    if (!iface) {
        return;
    }
    free(iface->crate_name);
    free(iface->edition);
    for (i = 0u; iface->symbols && i < iface->symbol_count; ++i) {
        mb_export_sym_free(&iface->symbols[i]);
    }
    free(iface->symbols);
    free(iface->index_slots);
    memset(iface, 0, sizeof(*iface));
}

static bool mb_mbi_rehash(MbCrateIface *iface, size_t new_cap) {
    if (new_cap > SIZE_MAX / sizeof(size_t)) { return false; }
    size_t *slots = (size_t *)calloc(new_cap, sizeof(size_t));
    size_t i;
    size_t mask = new_cap - 1u;
    if (!slots) {
        return false;
    }
    for (i = 0u; i < iface->symbol_count; ++i) {
        uint64_t h = mb_mbi_key_hash(iface->symbols[i].module_path, iface->symbols[i].name);
        size_t pos = (size_t)(h & (uint64_t)mask);
        while (slots[pos] != 0u) {
            pos = (pos + 1u) & mask;
        }
        slots[pos] = i + 1u;
    }
    free(iface->index_slots);
    iface->index_slots = slots;
    iface->index_cap = new_cap;
    return true;
}

bool mb_mbi_add_symbol(MbCrateIface *iface, const MbExportSym *sym, MbWsError *err) {
    MbExportSym copy, source;
    mb_ws_error_clear(err);
    if (!iface || !sym || !sym->name || sym->name[0] == '\0') {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "invalid symbol passed to mb_mbi_add_symbol");
        return false;
    }

    if (!iface->crate_name || !iface->edition) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "uninitialized mbi metadata");
        return false;
    }
    if (iface->symbol_count == iface->symbol_cap) {
        if (iface->symbol_cap > SIZE_MAX / sizeof(MbExportSym) / 2u) {
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "too many mbi symbols");
            return false;
        }
        /* sym may point into the array being grown. */
        source = *sym;
        sym = &source;
        size_t new_cap = iface->symbol_cap == 0u ? 16u : iface->symbol_cap * 2u;
        MbExportSym *next = (MbExportSym *)realloc(iface->symbols, new_cap * sizeof(MbExportSym));
        if (!next) {
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory growing mbi symbols");
            return false;
        }
        iface->symbols = next;
        iface->symbol_cap = new_cap;
    }

    memset(&copy, 0, sizeof(copy));
    copy.kind = sym->kind;
    copy.module_path = mb_ws_strdup(sym->module_path ? sym->module_path : "");
    copy.name = mb_ws_strdup(sym->name);
    copy.c_symbol = mb_ws_strdup(sym->c_symbol ? sym->c_symbol : "");
    copy.signature = mb_ws_strdup(sym->signature ? sym->signature : "");
    copy.reexport_target = mb_ws_strdup(sym->reexport_target ? sym->reexport_target : "");
    copy.generics = mb_ws_strdup(sym->generics ? sym->generics : "");
    copy.detail = mb_ws_strdup(sym->detail ? sym->detail : "");
    copy.is_unsafe = sym->is_unsafe;
    copy.is_const = sym->is_const;

    if (!copy.module_path || !copy.name || !copy.c_symbol || !copy.signature ||
        !copy.reexport_target || !copy.generics || !copy.detail) {
        mb_export_sym_free(&copy);
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory copying mbi symbol");
        return false;
    }

    iface->symbols[iface->symbol_count] = copy;
    iface->symbol_count += 1u;

    /* Maintain load factor <= 0.5 for strict O(1) lookup. */
    if (iface->symbol_count >= iface->index_cap / 2u) {
        size_t target_cap = iface->index_cap ? iface->index_cap : 32u;
        while (iface->symbol_count >= target_cap / 2u && target_cap <= SIZE_MAX / 2u) {
            target_cap *= 2u;
        }
        if (iface->symbol_count >= target_cap / 2u || !mb_mbi_rehash(iface, target_cap)) {
            iface->symbol_count -= 1u;
            mb_export_sym_free(&iface->symbols[iface->symbol_count]);
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory building mbi index");
            return false;
        }
    } else {
        size_t mask = iface->index_cap - 1u;
        uint64_t h = mb_mbi_key_hash(copy.module_path, copy.name);
        size_t pos = (size_t)(h & (uint64_t)mask);
        while (iface->index_slots[pos] != 0u) {
            pos = (pos + 1u) & mask;
        }
        iface->index_slots[pos] = iface->symbol_count;
    }

    return true;
}

const MbExportSym *mb_mbi_lookup(const MbCrateIface *iface, const char *module_path, const char *name) {
    size_t mask;
    uint64_t h;
    size_t pos;

    if (!iface || !name || !iface->symbols || !iface->index_slots || iface->index_cap == 0u || iface->symbol_count == 0u) {
        return NULL;
    }
    if (!module_path) {
        module_path = "";
    }
    mask = iface->index_cap - 1u;
    h = mb_mbi_key_hash(module_path, name);
    pos = (size_t)(h & (uint64_t)mask);

    while (iface->index_slots[pos] != 0u) {
        size_t idx = iface->index_slots[pos] - 1u;
        if (idx >= iface->symbol_count) { return NULL; }
        const MbExportSym *sym = &iface->symbols[idx];
        if (strcmp(sym->module_path, module_path) == 0 && strcmp(sym->name, name) == 0) {
            return sym;
        }
        pos = (pos + 1u) & mask;
    }
    return NULL;
}

static const char *mb_sym_kind_to_str(MbSymKind k) {
    switch (k) {
        case MB_SYM_STRUCT: return "struct";
        case MB_SYM_ENUM: return "enum";
        case MB_SYM_FN: return "fn";
        case MB_SYM_CONST: return "const";
        case MB_SYM_STATIC: return "static";
        case MB_SYM_TRAIT: return "trait";
        case MB_SYM_TYPE_ALIAS: return "type";
        case MB_SYM_REEXPORT: return "reexport";
        case MB_SYM_MACRO: return "macro";
        case MB_SYM_UNION: return "union";
        case MB_SYM_MOD: return "mod";
        case MB_SYM_VARIANT: return "variant";
    }
    return "unknown";
}

static bool mb_sym_kind_from_str(const char *s, MbSymKind *out) {
    if (strcmp(s, "struct") == 0) { *out = MB_SYM_STRUCT; return true; }
    if (strcmp(s, "enum") == 0) { *out = MB_SYM_ENUM; return true; }
    if (strcmp(s, "fn") == 0) { *out = MB_SYM_FN; return true; }
    if (strcmp(s, "const") == 0) { *out = MB_SYM_CONST; return true; }
    if (strcmp(s, "static") == 0) { *out = MB_SYM_STATIC; return true; }
    if (strcmp(s, "trait") == 0) { *out = MB_SYM_TRAIT; return true; }
    if (strcmp(s, "type") == 0) { *out = MB_SYM_TYPE_ALIAS; return true; }
    if (strcmp(s, "reexport") == 0) { *out = MB_SYM_REEXPORT; return true; }
    if (strcmp(s, "macro") == 0) { *out = MB_SYM_MACRO; return true; }
    if (strcmp(s, "union") == 0) { *out = MB_SYM_UNION; return true; }
    if (strcmp(s, "mod") == 0) { *out = MB_SYM_MOD; return true; }
    if (strcmp(s, "variant") == 0) { *out = MB_SYM_VARIANT; return true; }
    return false;
}

static int mb_export_sym_cmp(const void *pa, const void *pb) {
    const MbExportSym *const *a = (const MbExportSym *const *)pa;
    const MbExportSym *const *b = (const MbExportSym *const *)pb;
    int c = mb_ws_strcmp((*a)->module_path, (*b)->module_path);
    if (c != 0) {
        return c;
    }
    c = strcmp((*a)->name, (*b)->name);
    if (c != 0) {
        return c;
    }
    if ((*a)->kind != (*b)->kind) {
        return ((*a)->kind < (*b)->kind) ? -1 : 1;
    }
    c = mb_ws_strcmp((*a)->c_symbol, (*b)->c_symbol);
    if (c != 0) {
        return c;
    }
    c = mb_ws_strcmp((*a)->signature, (*b)->signature);
    if (c != 0) { return c; }
    c = mb_ws_strcmp((*a)->reexport_target, (*b)->reexport_target);
    if (c != 0) { return c; }
    c = mb_ws_strcmp((*a)->generics, (*b)->generics);
    if (c != 0) { return c; }
    c = mb_ws_strcmp((*a)->detail, (*b)->detail);
    if (c != 0) { return c; }
    if ((*a)->is_unsafe != (*b)->is_unsafe) {
        return (*a)->is_unsafe ? 1 : -1;
    }
    return (int)(*a)->is_const - (int)(*b)->is_const;
}

static bool mb_mbi_push_lpstr(MbBuf *b, const char *s) {
    size_t n = s ? strlen(s) : 0u;
    if (!mb_buf_push_u64(b, (uint64_t)n)) {
        return false;
    }
    if (!mb_buf_push_char(b, ':')) {
        return false;
    }
    if (!mb_buf_push_mem(b, s, n)) {
        return false;
    }
    return mb_buf_push_char(b, ' ');
}

bool mb_mbi_serialize(const MbCrateIface *iface, char **out_buf, size_t *out_len, MbWsError *err) {
    MbBuf b;
    const MbExportSym **sorted = NULL;
    size_t i;
    uint64_t csum;

    mb_ws_error_clear(err);
    if (!iface || !out_buf) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "invalid args to mb_mbi_serialize");
        return false;
    }
    *out_buf = NULL;
    if (out_len) {
        *out_len = 0u;
    }

    mb_buf_init(&b);
    if (!iface->crate_name || !iface->edition || (iface->symbol_count && !iface->symbols) ||
        iface->symbol_count > SIZE_MAX / sizeof(*iface->symbols) ||
        iface->symbol_count > SIZE_MAX / sizeof(*sorted)) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "invalid mbi metadata or symbol table");
        return false;
    }
    if (iface->symbol_count > 0u) {
        sorted = (const MbExportSym **)malloc(iface->symbol_count * sizeof(const MbExportSym *));
        if (!sorted) {
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory sorting mbi symbols");
            return false;
        }
        for (i = 0u; i < iface->symbol_count; ++i) {
            const MbExportSym *s = &iface->symbols[i];
            if (!s->name || !s->name[0]) {
                free(sorted);
                mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "invalid mbi symbol at index %zu", i);
                return false;
            }
            sorted[i] = s;
        }
        if (iface->symbol_count > 1u) {
            qsort(sorted, iface->symbol_count, sizeof(const MbExportSym *), mb_export_sym_cmp);
        }
    }

    if (!mb_buf_push_cstr(&b, "MBI1\ncrate ") ||
        !mb_mbi_push_lpstr(&b, iface->crate_name) ||
        !mb_mbi_push_lpstr(&b, iface->edition) ||
        !mb_buf_push_hex64(&b, iface->source_digest) ||
        !mb_buf_push_char(&b, ' ') ||
        !mb_buf_push_u64(&b, (uint64_t)iface->symbol_count) ||
        !mb_buf_push_char(&b, '\n')) {
        free(sorted);
        mb_buf_free(&b);
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory serializing mbi header");
        return false;
    }

    for (i = 0u; i < iface->symbol_count; ++i) {
        const MbExportSym *s = sorted[i];
        unsigned flags = (s->is_unsafe ? 1u : 0u) | (s->is_const ? 2u : 0u);
        if (!mb_buf_push_cstr(&b, "sym ") ||
            !mb_buf_push_cstr(&b, mb_sym_kind_to_str(s->kind)) ||
            !mb_buf_push_char(&b, ' ') ||
            !mb_buf_push_u64(&b, (uint64_t)flags) ||
            !mb_buf_push_char(&b, ' ') ||
            !mb_mbi_push_lpstr(&b, s->module_path) ||
            !mb_mbi_push_lpstr(&b, s->name) ||
            !mb_mbi_push_lpstr(&b, s->c_symbol) ||
            !mb_mbi_push_lpstr(&b, s->signature) ||
            !mb_mbi_push_lpstr(&b, s->reexport_target) ||
            !mb_mbi_push_lpstr(&b, s->generics) ||
            !mb_mbi_push_lpstr(&b, s->detail) ||
            !mb_buf_push_char(&b, '\n')) {
            free(sorted);
            mb_buf_free(&b);
            mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory serializing mbi symbol");
            return false;
        }
    }
    free(sorted);

    csum = mb_fnv1a_bytes(b.data, b.len);
    if (!mb_buf_push_cstr(&b, "checksum ") ||
        !mb_buf_push_hex64(&b, csum) ||
        !mb_buf_push_char(&b, '\n')) {
        mb_buf_free(&b);
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory serializing mbi checksum");
        return false;
    }

    *out_buf = b.data;
    if (out_len) {
        *out_len = b.len;
    }
    return true;
}

typedef struct MbMbiReader {
    const char *buf;
    size_t len;
    size_t pos;
    MbWsError *err;
} MbMbiReader;

static bool mb_mbi_expect_lit(MbMbiReader *r, const char *lit) {
    size_t n = strlen(lit);
    if (n > r->len - r->pos || memcmp(r->buf + r->pos, lit, n) != 0) {
        mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "expected '%s' in .mbi at offset %zu", lit, r->pos);
        return false;
    }
    r->pos += n;
    return true;
}

static bool mb_mbi_read_u64(MbMbiReader *r, uint64_t *out) {
    uint64_t acc = 0u;
    size_t start = r->pos;
    while (r->pos < r->len && isdigit((unsigned char)r->buf[r->pos])) {
        uint64_t d = (uint64_t)(r->buf[r->pos] - '0');
        if (acc > (UINT64_MAX - d) / 10u) {
            mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "u64 overflow in .mbi");
            return false;
        }
        acc = acc * 10u + d;
        ++r->pos;
    }
    if (r->pos == start) {
        mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "expected integer in .mbi at offset %zu", r->pos);
        return false;
    }
    *out = acc;
    return true;
}

static bool mb_mbi_read_hex64(MbMbiReader *r, uint64_t *out) {
    uint64_t acc = 0u;
    size_t i;
    if (16u > r->len - r->pos) {
        mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "truncated hex64 in .mbi");
        return false;
    }
    for (i = 0u; i < 16u; ++i) {
        char c = r->buf[r->pos + i];
        uint64_t nib;
        if (c >= '0' && c <= '9') {
            nib = (uint64_t)(c - '0');
        } else if (c >= 'a' && c <= 'f') {
            nib = (uint64_t)(c - 'a' + 10);
        } else if (c >= 'A' && c <= 'F') {
            nib = (uint64_t)(c - 'A' + 10);
        } else {
            mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "invalid hex digit in .mbi");
            return false;
        }
        acc = (acc << 4u) | nib;
    }
    r->pos += 16u;
    *out = acc;
    return true;
}

static bool mb_mbi_read_lpstr(MbMbiReader *r, char **out_str) {
    uint64_t n = 0u;
    *out_str = NULL;
    if (!mb_mbi_read_u64(r, &n)) {
        return false;
    }
    if (!mb_mbi_expect_lit(r, ":")) {
        return false;
    }
    if (n > (uint64_t)(r->len - r->pos)) {
        mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "truncated length-prefixed string in .mbi");
        return false;
    }
    if (n > 0u && memchr(r->buf + r->pos, '\0', (size_t)n) != NULL) {
        mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "embedded NUL byte in .mbi string");
        return false;
    }
    *out_str = mb_ws_strndup(r->buf + r->pos, (size_t)n);
    if (!*out_str) {
        mb_ws_set_err(r->err, MB_WS_ERR_OOM, NULL, 0u, "out of memory");
        return false;
    }
    r->pos += (size_t)n;
    if (!mb_mbi_expect_lit(r, " ")) {
        free(*out_str);
        *out_str = NULL;
        return false;
    }
    return true;
}

static bool mb_mbi_read_token(MbMbiReader *r, char *out, size_t cap) {
    size_t start = r->pos;
    size_t n;
    while (r->pos < r->len && r->buf[r->pos] != ' ' && r->buf[r->pos] != '\n') {
        ++r->pos;
    }
    n = r->pos - start;
    if (n == 0u || n >= cap || memchr(r->buf + start, '\0', n) != NULL) {
        mb_ws_set_err(r->err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "invalid token in .mbi");
        return false;
    }
    memcpy(out, r->buf + start, n);
    out[n] = '\0';
    return true;
}

bool mb_mbi_deserialize(const char *buf, size_t len, MbCrateIface *out_iface, MbWsError *err) {
    MbMbiReader r;
    char *crate_name = NULL;
    char *edition = NULL;
    uint64_t digest = 0u;
    uint64_t sym_count = 0u;
    uint64_t expected_csum = 0u;
    uint64_t actual_csum = 0u;
    size_t payload_end = 0u;
    uint64_t i;
    MbCrateIface tmp;

    mb_ws_error_clear(err);
    if (out_iface) {
        memset(out_iface, 0, sizeof(*out_iface));
    }
    if (!buf || !out_iface) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "invalid args to mb_mbi_deserialize");
        return false;
    }

    r.buf = buf;
    r.len = len;
    r.pos = 0u;
    r.err = err;
    memset(&tmp, 0, sizeof(tmp));

    if (!mb_mbi_expect_lit(&r, "MBI1\ncrate ") ||
        !mb_mbi_read_lpstr(&r, &crate_name) ||
        !mb_mbi_read_lpstr(&r, &edition) ||
        !mb_mbi_read_hex64(&r, &digest) ||
        !mb_mbi_expect_lit(&r, " ") ||
        !mb_mbi_read_u64(&r, &sym_count) ||
        !mb_mbi_expect_lit(&r, "\n")) {
        free(crate_name);
        free(edition);
        return false;
    }
    if (sym_count > UINT64_C(1000000)) {
        free(crate_name);
        free(edition);
        mb_ws_set_err(err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "unreasonable symbol count in .mbi");
        return false;
    }

    tmp.crate_name = crate_name;
    tmp.edition = edition;
    tmp.source_digest = digest;

    for (i = 0u; i < sym_count; ++i) {
        char kind_tok[32];
        MbSymKind kind;
        uint64_t flags = 0u;
        MbExportSym sym;
        memset(&sym, 0, sizeof(sym));

        if (!mb_mbi_expect_lit(&r, "sym ") ||
            !mb_mbi_read_token(&r, kind_tok, sizeof(kind_tok)) ||
            !mb_sym_kind_from_str(kind_tok, &kind) ||
            !mb_mbi_expect_lit(&r, " ") ||
            !mb_mbi_read_u64(&r, &flags) ||
            !mb_mbi_expect_lit(&r, " ") ||
            !mb_mbi_read_lpstr(&r, &sym.module_path) ||
            !mb_mbi_read_lpstr(&r, &sym.name) ||
            !mb_mbi_read_lpstr(&r, &sym.c_symbol) ||
            !mb_mbi_read_lpstr(&r, &sym.signature) ||
            !mb_mbi_read_lpstr(&r, &sym.reexport_target) ||
            !mb_mbi_read_lpstr(&r, &sym.generics) ||
            !mb_mbi_read_lpstr(&r, &sym.detail) ||
            !mb_mbi_expect_lit(&r, "\n")) {
            if (err && err->code == MB_WS_OK) {
                mb_ws_set_err(err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "malformed symbol record in .mbi");
            }
            mb_export_sym_free(&sym);
            mb_mbi_free(&tmp);
            return false;
        }
        sym.kind = kind;
        sym.is_unsafe = ((flags & 1u) != 0u);
        sym.is_const = ((flags & 2u) != 0u);
        if (!mb_mbi_add_symbol(&tmp, &sym, err)) {
            mb_export_sym_free(&sym);
            mb_mbi_free(&tmp);
            return false;
        }
        mb_export_sym_free(&sym);
    }

    payload_end = r.pos;
    if (!mb_mbi_expect_lit(&r, "checksum ") ||
        !mb_mbi_read_hex64(&r, &expected_csum) ||
        !mb_mbi_expect_lit(&r, "\n")) {
        mb_mbi_free(&tmp);
        return false;
    }
    if (r.pos != r.len) {
        mb_ws_set_err(err, MB_WS_ERR_MBI_FORMAT, NULL, 0u, "trailing bytes after .mbi checksum");
        mb_mbi_free(&tmp);
        return false;
    }

    actual_csum = mb_fnv1a_bytes(buf, payload_end);
    if (actual_csum != expected_csum) {
        mb_ws_set_err(
            err,
            MB_WS_ERR_MBI_FORMAT,
            NULL,
            0u,
            ".mbi checksum mismatch (expected %016llx, got %016llx)",
            (unsigned long long)expected_csum,
            (unsigned long long)actual_csum
        );
        mb_mbi_free(&tmp);
        return false;
    }

    *out_iface = tmp;
    return true;
}

bool mb_mbi_write_file(const MbCrateIface *iface, const char *path, MbWsError *err) {
    char *buf = NULL;
    size_t len = 0u;
    FILE *fp;
    size_t nw;

    if (!mb_mbi_serialize(iface, &buf, &len, err)) {
        return false;
    }
    fp = mb_open_regular(path, NULL, err);
    if (!fp) {
        free(buf);
        return false;
    }
    nw = len > 0u ? fwrite(buf, 1u, len, fp) : 0u;
    free(buf);
    if (fclose(fp) != 0 || nw != len) {
        mb_ws_set_err(err, MB_WS_ERR_IO, path, 0u, "failed writing '%s'", path);
        return false;
    }
    return true;
}

bool mb_mbi_read_file(const char *path, MbCrateIface *out_iface, MbWsError *err) {
    char *buf = NULL;
    size_t len = 0u;
    bool ok;

    if (!mb_read_entire_file(path, &buf, &len, err)) {
        return false;
    }
    ok = mb_mbi_deserialize(buf, len, out_iface, err);
    free(buf);
    if (!ok && err && err->path[0] == '\0') {
        (void)snprintf(err->path, sizeof(err->path), "%s", path);
    }
    return ok;
}

/* =========================================================================
 * Section 6: Parallel Multi-Core cc/cl Object Compiler & Deterministic Linker
 * ========================================================================= */

static size_t mb_detect_cpu_jobs(void) {
#ifdef _WIN32
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    if (si.dwNumberOfProcessors > 0u) {
        DWORD n = si.dwNumberOfProcessors;
        if (n > (DWORD)MAXIMUM_WAIT_OBJECTS) {
            n = (DWORD)MAXIMUM_WAIT_OBJECTS;
        }
        return (size_t)n;
    }
    return 4u;
#else
#ifdef _SC_NPROCESSORS_ONLN
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n > 0) {
        if (n > 64L) {
            n = 64L;
        }
        return (size_t)n;
    }
#endif
    return 4u;
#endif
}

#ifdef _WIN32

static bool mb_win_is_msvc_cl(const char *cc_bin) {
    const char *base = mb_basename_ptr(cc_bin);
    if (!base) {
        return false;
    }
    if ((base[0] == 'c' || base[0] == 'C') &&
        (base[1] == 'l' || base[1] == 'L')) {
        if (base[2] == '\0') {
            return true;
        }
        if (base[2] == '.' &&
            (base[3] == 'e' || base[3] == 'E') &&
            (base[4] == 'x' || base[4] == 'X') &&
            (base[5] == 'e' || base[5] == 'E') &&
            base[6] == '\0') {
            return true;
        }
    }
    return false;
}

static bool mb_win_has_exe_suffix(const char *path) {
    size_t len = strlen(path);
    if (len < 4u) {
        return false;
    }
    return path[len - 4u] == '.' &&
           (path[len - 3u] == 'e' || path[len - 3u] == 'E') &&
           (path[len - 2u] == 'x' || path[len - 2u] == 'X') &&
           (path[len - 1u] == 'e' || path[len - 1u] == 'E');
}

static bool mb_win_append_quoted_arg(MbBuf *b, const char *arg) {
    bool needs_quote = false;
    const char *p;
    size_t backslashes = 0u;

    if (!arg || arg[0] == '\0') {
        return mb_buf_push_cstr(b, "\"\"");
    }
    for (p = arg; *p != '\0'; ++p) {
        if (*p == ' ' || *p == '\t' || *p == '"' || *p == '\n' || *p == '\v') {
            needs_quote = true;
            break;
        }
    }
    if (!needs_quote) {
        return mb_buf_push_cstr(b, arg);
    }
    if (!mb_buf_push_char(b, '"')) {
        return false;
    }
    for (p = arg; *p != '\0'; ++p) {
        if (*p == '\\') {
            if (backslashes == SIZE_MAX / 2u) {
                return false;
            }
            ++backslashes;
        } else if (*p == '"') {
            size_t k;
            for (k = 0u; k < backslashes * 2u + 1u; ++k) {
                if (!mb_buf_push_char(b, '\\')) {
                    return false;
                }
            }
            backslashes = 0u;
            if (!mb_buf_push_char(b, '"')) {
                return false;
            }
        } else {
            size_t k;
            for (k = 0u; k < backslashes; ++k) {
                if (!mb_buf_push_char(b, '\\')) {
                    return false;
                }
            }
            backslashes = 0u;
            if (!mb_buf_push_char(b, *p)) {
                return false;
            }
        }
    }
    {
        size_t k;
        for (k = 0u; k < backslashes * 2u; ++k) {
            if (!mb_buf_push_char(b, '\\')) {
                return false;
            }
        }
    }
    return mb_buf_push_char(b, '"');
}

static bool mb_win_spawn_cc(
    const char *const *argv,
    bool suppress_output,
    HANDLE *out_proc,
    DWORD *out_win_err
) {
    MbBuf cmd;
    size_t i;
    STARTUPINFOA si;
    PROCESS_INFORMATION pi;
    HANDLE nul_handle = INVALID_HANDLE_VALUE;
    BOOL inherit = FALSE;
    BOOL ok;
    DWORD saved_err = ERROR_SUCCESS;

    *out_proc = NULL;
    if (out_win_err) {
        *out_win_err = ERROR_SUCCESS;
    }
    mb_buf_init(&cmd);
    for (i = 0u; argv[i] != NULL; ++i) {
        if (i > 0u && !mb_buf_push_char(&cmd, ' ')) {
            mb_buf_free(&cmd);
            if (out_win_err) {
                *out_win_err = ERROR_OUTOFMEMORY;
            }
            return false;
        }
        if (!mb_win_append_quoted_arg(&cmd, argv[i])) {
            mb_buf_free(&cmd);
            if (out_win_err) {
                *out_win_err = ERROR_OUTOFMEMORY;
            }
            return false;
        }
    }
    if (!cmd.data) {
        mb_buf_free(&cmd);
        if (out_win_err) {
            *out_win_err = ERROR_INVALID_PARAMETER;
        }
        return false;
    }

    memset(&si, 0, sizeof(si));
    si.cb = (DWORD)sizeof(si);
    memset(&pi, 0, sizeof(pi));

    if (suppress_output) {
        SECURITY_ATTRIBUTES sa;
        memset(&sa, 0, sizeof(sa));
        sa.nLength = (DWORD)sizeof(sa);
        sa.bInheritHandle = TRUE;
        nul_handle = CreateFileA(
            "NUL",
            GENERIC_WRITE,
            FILE_SHARE_READ | FILE_SHARE_WRITE,
            &sa,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL,
            NULL
        );
        if (nul_handle != INVALID_HANDLE_VALUE) {
            si.dwFlags |= STARTF_USESTDHANDLES;
            si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
            si.hStdOutput = nul_handle;
            si.hStdError = nul_handle;
            inherit = TRUE;
        }
    }

    ok = CreateProcessA(
        NULL,
        cmd.data,
        NULL,
        NULL,
        inherit,
        0u,
        NULL,
        NULL,
        &si,
        &pi
    );
    if (!ok) {
        saved_err = GetLastError();
    }
    mb_buf_free(&cmd);
    if (nul_handle != INVALID_HANDLE_VALUE) {
        CloseHandle(nul_handle);
    }
    if (!ok) {
        if (out_win_err) {
            *out_win_err = saved_err;
        }
        return false;
    }
    CloseHandle(pi.hThread);
    *out_proc = pi.hProcess;
    return true;
}

typedef struct MbWorkerSlot {
    HANDLE proc;
    size_t unit_index;
} MbWorkerSlot;

#else

static int mb_wait_status_to_code(int status) {
    if (WIFEXITED(status)) {
        return WEXITSTATUS(status);
    }
    if (WIFSIGNALED(status)) {
        return 128 + WTERMSIG(status);
    }
    return 1;
}

static pid_t mb_spawn_cc(char *const *argv, bool suppress_output) {
    pid_t pid = fork();
    if (pid == 0) {
        if (suppress_output) {
            int devnull = open("/dev/null", O_WRONLY);
            if (devnull < 0 || dup2(devnull, STDOUT_FILENO) < 0 ||
                dup2(devnull, STDERR_FILENO) < 0) {
                _exit(127);
            }
            if (devnull != STDOUT_FILENO && devnull != STDERR_FILENO) {
                close(devnull);
            }
        }
        execvp(argv[0], argv);
        _exit(127);
    }
    return pid;
}

typedef struct MbWorkerSlot {
    pid_t pid;
    size_t unit_index;
} MbWorkerSlot;

#endif

bool mb_ws_compile_objects_parallel(
    const MbCompileUnit *units,
    size_t unit_count,
    const char *out_exe,
    const MbCompileOpts *opts,
    MbCompileResult *out_result,
    MbWsError *err
) {
    const char *cc_bin = (opts && opts->cc_bin && opts->cc_bin[0] != '\0') ? opts->cc_bin : "cc";
    size_t max_jobs = (opts && opts->jobs > 0u) ? opts->jobs : mb_detect_cpu_jobs();
    bool suppress = (opts != NULL) ? opts->suppress_output : false;
    size_t extra_cflags = (opts != NULL) ? opts->extra_cflag_count : 0u;
    size_t extra_ldflags = (opts != NULL) ? opts->extra_ldflag_count : 0u;
    MbWorkerSlot *slots = NULL;
    size_t active = 0u;
    size_t next_unit = 0u;
    bool had_compile_fail = false;
    size_t lowest_fail_idx = SIZE_MAX;
    int lowest_fail_code = 0;
    size_t compiled_ok = 0u;
    MbCompileResult res;

    mb_ws_error_clear(err);
    memset(&res, 0, sizeof(res));
    res.failed_index = SIZE_MAX;
    if (out_result) {
        *out_result = res;
    }

    if (unit_count == 0u || !units) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "unit_count must be > 0");
        return false;
    }
    /* Include fixed arguments and the NULL terminator for both platforms. */
    if (unit_count > SIZE_MAX / sizeof(*units) ||
        extra_cflags > SIZE_MAX / sizeof(char *) - 10u ||
        unit_count > SIZE_MAX / sizeof(char *) - 6u ||
        extra_ldflags > SIZE_MAX / sizeof(char *) - 6u - unit_count) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "too many compile units or flags");
        return false;
    }
    {
        size_t u;
        for (u = 0u; u < extra_cflags; ++u) {
            if (!opts->extra_cflags || !opts->extra_cflags[u]) {
                mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "missing compile flag %zu", u);
                return false;
            }
        }
        for (u = 0u; u < extra_ldflags; ++u) {
            if (!opts->extra_ldflags || !opts->extra_ldflags[u]) {
                mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "missing link flag %zu", u);
                return false;
            }
        }
        for (u = 0u; u < unit_count; ++u) {
            if (!units[u].c_path || units[u].c_path[0] == '\0' ||
                !units[u].o_path || units[u].o_path[0] == '\0') {
                mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "unit %zu has empty c_path or o_path", u);
                return false;
            }
            if (!mb_validate_file_path(units[u].o_path, false, err)) {
                res.exit_status = 1;
                res.failed_index = u;
                (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", units[u].o_path);
                if (out_result) { *out_result = res; }
                return false;
            }
        }
    }
    if (max_jobs > unit_count) {
        max_jobs = unit_count;
    }
#ifdef _WIN32
    if (max_jobs > (size_t)MAXIMUM_WAIT_OBJECTS) {
        max_jobs = (size_t)MAXIMUM_WAIT_OBJECTS;
    }
#endif
    if (max_jobs == 0u) {
        max_jobs = 1u;
    }

    if (max_jobs > SIZE_MAX / sizeof(*slots)) {
        mb_ws_set_err(err, MB_WS_ERR_INVALID_ARG, NULL, 0u, "too many workers");
        return false;
    }
    slots = (MbWorkerSlot *)calloc(max_jobs, sizeof(MbWorkerSlot));
    if (!slots) {
        mb_ws_set_err(err, MB_WS_ERR_OOM, NULL, 0u, "out of memory allocating worker pool");
        return false;
    }

    /* Parallel compile phase: bounded worker pool (CreateProcessA on Win32, fork/execvp on POSIX). */
#ifdef _WIN32
    {
        bool is_msvc = mb_win_is_msvc_cl(cc_bin);
        while ((!had_compile_fail && next_unit < unit_count) || active > 0u) {
            while (!had_compile_fail && next_unit < unit_count && active < max_jobs) {
                size_t argv_cap = 10u + extra_cflags;
                const char **argv = (const char **)malloc(argv_cap * sizeof(const char *));
                char fo_arg[4096];
                size_t ac = 0u;
                size_t k;
                HANDLE proc = NULL;

                if (!argv) {
                    had_compile_fail = true;
                    lowest_fail_idx = next_unit;
                    lowest_fail_code = 1;
                    mb_ws_set_err(err, MB_WS_ERR_OOM, units[next_unit].c_path, 0u, "out of memory");
                    break;
                }

                argv[ac++] = cc_bin;
                if (is_msvc) {
                    int n = snprintf(fo_arg, sizeof(fo_arg), "/Fo%s", units[next_unit].o_path);
                    if (n < 0 || (size_t)n >= sizeof(fo_arg)) {
                        free(argv);
                        had_compile_fail = true;
                        lowest_fail_idx = next_unit;
                        lowest_fail_code = 1;
                        mb_ws_set_err(err, MB_WS_ERR_IO, units[next_unit].o_path, 0u, "object path too long");
                        break;
                    }
                    argv[ac++] = "/nologo";
                    argv[ac++] = "/TC";
                    argv[ac++] = "/O2";
                    for (k = 0u; k < extra_cflags; ++k) {
                        argv[ac++] = opts->extra_cflags[k];
                    }
                    argv[ac++] = "/c";
                    argv[ac++] = units[next_unit].c_path;
                    argv[ac++] = fo_arg;
                } else {
                    argv[ac++] = "-std=c99";
                    argv[ac++] = "-O2";
                    for (k = 0u; k < extra_cflags; ++k) {
                        argv[ac++] = opts->extra_cflags[k];
                    }
                    argv[ac++] = "-c";
                    argv[ac++] = units[next_unit].c_path;
                    argv[ac++] = "-o";
                    argv[ac++] = units[next_unit].o_path;
                }
                argv[ac] = NULL;

                DWORD win_err = ERROR_SUCCESS;
                if (!mb_win_spawn_cc(argv, suppress, &proc, &win_err)) {
                    free(argv);
                    had_compile_fail = true;
                    lowest_fail_idx = next_unit;
                    lowest_fail_code = 1;
                    mb_ws_set_err(
                        err,
                        MB_WS_ERR_COMPILE_FAILED,
                        units[next_unit].c_path,
                        0u,
                        "CreateProcessA() failed for '%s': win32 error %lu",
                        units[next_unit].c_path,
                        (unsigned long)win_err
                    );
                    break;
                }
                free(argv);

                slots[active].proc = proc;
                slots[active].unit_index = next_unit;
                ++active;
                ++next_unit;
            }

            if (active > 0u) {
                HANDLE handles[MAXIMUM_WAIT_OBJECTS];
                DWORD wr;
                size_t s;
                for (s = 0u; s < active; ++s) {
                    handles[s] = slots[s].proc;
                }
                wr = WaitForMultipleObjects((DWORD)active, handles, FALSE, INFINITE);
                if ((wr - WAIT_OBJECT_0) >= (DWORD)active) {
                    had_compile_fail = true;
                    if (lowest_fail_idx == SIZE_MAX) {
                        lowest_fail_idx = slots[0].unit_index;
                        lowest_fail_code = 1;
                    }
                    for (s = 0u; s < active; ++s) {
                        (void)WaitForSingleObject(slots[s].proc, INFINITE);
                        CloseHandle(slots[s].proc);
                    }
                    active = 0u;
                    break;
                }
                {
                    size_t slot_idx = (size_t)(wr - WAIT_OBJECT_0);
                    size_t uidx = slots[slot_idx].unit_index;
                    DWORD exit_code = 1u;
                    if (!GetExitCodeProcess(slots[slot_idx].proc, &exit_code)) {
                        exit_code = 1u;
                    }
                    CloseHandle(slots[slot_idx].proc);
                    if (exit_code == 0u) {
                        ++compiled_ok;
                    } else {
                        had_compile_fail = true;
                        if (uidx < lowest_fail_idx) {
                            lowest_fail_idx = uidx;
                            lowest_fail_code = (int)exit_code;
                        }
                    }
                    slots[slot_idx] = slots[active - 1u];
                    --active;
                }
            }
        }
    }
#else
    while ((!had_compile_fail && next_unit < unit_count) || active > 0u) {
        while (!had_compile_fail && next_unit < unit_count && active < max_jobs) {
            size_t argv_cap = 8u + extra_cflags;
            char **argv = (char **)malloc(argv_cap * sizeof(char *));
            size_t ac = 0u;
            size_t k;
            pid_t pid;

            if (!argv) {
                had_compile_fail = true;
                lowest_fail_idx = next_unit;
                lowest_fail_code = 1;
                mb_ws_set_err(err, MB_WS_ERR_OOM, units[next_unit].c_path, 0u, "out of memory");
                break;
            }

            /* Cast away const for POSIX execvp signature (execvp does not mutate strings). */
            argv[ac++] = (char *)cc_bin;
            argv[ac++] = (char *)"-std=c99";
            argv[ac++] = (char *)"-O2";
            for (k = 0u; k < extra_cflags; ++k) {
                argv[ac++] = (char *)opts->extra_cflags[k];
            }
            argv[ac++] = (char *)"-c";
            argv[ac++] = (char *)units[next_unit].c_path;
            argv[ac++] = (char *)"-o";
            argv[ac++] = (char *)units[next_unit].o_path;
            argv[ac] = NULL;

            pid = mb_spawn_cc(argv, suppress);
            if (pid < 0) {
                int saved_errno = errno;
                free(argv);
                had_compile_fail = true;
                lowest_fail_idx = next_unit;
                lowest_fail_code = 1;
                mb_ws_set_err(
                    err,
                    MB_WS_ERR_COMPILE_FAILED,
                    units[next_unit].c_path,
                    0u,
                    "fork() failed for '%s': %s",
                    units[next_unit].c_path,
                    strerror(saved_errno)
                );
                break;
            }
            free(argv);

            slots[active].pid = pid;
            slots[active].unit_index = next_unit;
            ++active;
            ++next_unit;
        }

        if (active > 0u) {
            int status = 0;
            pid_t done;
            size_t slot_idx;
            do {
                done = waitpid(-1, &status, 0);
            } while (done < 0 && errno == EINTR);

            if (done < 0) {
                had_compile_fail = true;
                if (lowest_fail_idx == SIZE_MAX) {
                    lowest_fail_idx = slots[0].unit_index;
                    lowest_fail_code = 1;
                }
                break;
            }

            slot_idx = active;
            for (size_t s = 0u; s < active; ++s) {
                if (slots[s].pid == done) {
                    slot_idx = s;
                    break;
                }
            }
            if (slot_idx < active) {
                size_t uidx = slots[slot_idx].unit_index;
                int code = mb_wait_status_to_code(status);
                if (code == 0) {
                    ++compiled_ok;
                } else {
                    had_compile_fail = true;
                    if (uidx < lowest_fail_idx) {
                        lowest_fail_idx = uidx;
                        lowest_fail_code = code;
                    }
                }
                slots[slot_idx] = slots[active - 1u];
                --active;
            }
        }
    }
#endif

    free(slots);

    res.compiled_count = compiled_ok;
    if (had_compile_fail) {
        res.ok = false;
        res.exit_status = lowest_fail_code != 0 ? lowest_fail_code : 1;
        res.failed_index = lowest_fail_idx;
        res.failed_in_link = false;
        if (lowest_fail_idx < unit_count && units[lowest_fail_idx].c_path) {
            (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", units[lowest_fail_idx].c_path);
        }
        if (out_result) {
            *out_result = res;
        }
        if (err && err->code == MB_WS_OK) {
            mb_ws_set_err(
                err,
                MB_WS_ERR_COMPILE_FAILED,
                res.failed_path,
                0u,
                "cc failed (exit %d) compiling '%s'",
                res.exit_status,
                res.failed_path
            );
        }
        return false;
    }

    /* Deterministic link phase: exact units[0..unit_count-1] order regardless of compile finish order. */
    if (out_exe != NULL && out_exe[0] != '\0') {
#ifdef _WIN32
        bool is_msvc = mb_win_is_msvc_cl(cc_bin);
        char exe_buf[4096];
        char fe_arg[4096];
        const char *target_exe = out_exe;
        size_t argv_cap = 6u + unit_count + extra_ldflags;
        const char **argv = (const char **)malloc(argv_cap * sizeof(const char *));
        size_t ac = 0u;
        size_t k;
        HANDLE link_proc = NULL;
        DWORD exit_code = 1u;

        if (!mb_win_has_exe_suffix(out_exe)) {
            int n = snprintf(exe_buf, sizeof(exe_buf), "%s.exe", out_exe);
            if (n < 0 || (size_t)n >= sizeof(exe_buf)) {
                free(argv);
                mb_ws_set_err(err, MB_WS_ERR_IO, out_exe, 0u, "output executable path too long");
                res.ok = false;
                res.exit_status = 1;
                res.failed_in_link = true;
                (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", out_exe);
                if (out_result) {
                    *out_result = res;
                }
                return false;
            }
            target_exe = exe_buf;
        }

        if (!argv || !mb_validate_file_path(target_exe, false, err)) {
            if (!argv) {
                mb_ws_set_err(err, MB_WS_ERR_OOM, target_exe, 0u, "out of memory building link argv");
            }
            free(argv);
            res.ok = false;
            res.exit_status = 1;
            res.failed_in_link = true;
            (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", target_exe);
            if (out_result) {
                *out_result = res;
            }
            return false;
        }

        argv[ac++] = cc_bin;
        if (is_msvc) {
            int n = snprintf(fe_arg, sizeof(fe_arg), "/Fe%s", target_exe);
            if (n < 0 || (size_t)n >= sizeof(fe_arg)) {
                free(argv);
                mb_ws_set_err(err, MB_WS_ERR_IO, target_exe, 0u, "output executable path too long");
                res.ok = false;
                res.exit_status = 1;
                res.failed_in_link = true;
                (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", target_exe);
                if (out_result) {
                    *out_result = res;
                }
                return false;
            }
            argv[ac++] = "/nologo";
            for (k = 0u; k < unit_count; ++k) {
                argv[ac++] = units[k].o_path;
            }
            argv[ac++] = fe_arg;
            for (k = 0u; k < extra_ldflags; ++k) {
                argv[ac++] = opts->extra_ldflags[k];
            }
        } else {
            for (k = 0u; k < unit_count; ++k) {
                argv[ac++] = units[k].o_path;
            }
            for (k = 0u; k < extra_ldflags; ++k) {
                argv[ac++] = opts->extra_ldflags[k];
            }
            argv[ac++] = "-o";
            argv[ac++] = target_exe;
        }
        argv[ac] = NULL;

        DWORD link_win_err = ERROR_SUCCESS;
        if (!mb_win_spawn_cc(argv, suppress, &link_proc, &link_win_err)) {
            free(argv);
            mb_ws_set_err(
                err,
                MB_WS_ERR_LINK_FAILED,
                target_exe,
                0u,
                "CreateProcessA() failed for linker: win32 error %lu",
                (unsigned long)link_win_err
            );
            res.ok = false;
            res.exit_status = 1;
            res.failed_in_link = true;
            (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", target_exe);
            if (out_result) {
                *out_result = res;
            }
            return false;
        }
        free(argv);

        if (WaitForSingleObject(link_proc, INFINITE) != WAIT_OBJECT_0 ||
            !GetExitCodeProcess(link_proc, &exit_code)) {
            exit_code = 1u;
        }
        CloseHandle(link_proc);

        if (exit_code != 0u) {
            res.ok = false;
            res.exit_status = (int)exit_code;
            res.failed_in_link = true;
            res.failed_index = SIZE_MAX;
            (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", target_exe);
            if (out_result) {
                *out_result = res;
            }
            mb_ws_set_err(
                err,
                MB_WS_ERR_LINK_FAILED,
                target_exe,
                0u,
                "cc link failed (exit %d) producing '%s'",
                res.exit_status,
                target_exe
            );
            return false;
        }
#else
        size_t argv_cap = 4u + unit_count + extra_ldflags;
        char **argv = (char **)malloc(argv_cap * sizeof(char *));
        size_t ac = 0u;
        size_t k;
        pid_t pid;
        int status = 0;
        pid_t done;
        int code;

        if (!argv || !mb_validate_file_path(out_exe, false, err)) {
            if (!argv) {
                mb_ws_set_err(err, MB_WS_ERR_OOM, out_exe, 0u, "out of memory building link argv");
            }
            free(argv);
            res.ok = false;
            res.exit_status = 1;
            res.failed_in_link = true;
            (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", out_exe);
            if (out_result) {
                *out_result = res;
            }
            return false;
        }

        argv[ac++] = (char *)cc_bin;
        for (k = 0u; k < unit_count; ++k) {
            argv[ac++] = (char *)units[k].o_path;
        }
        for (k = 0u; k < extra_ldflags; ++k) {
            argv[ac++] = (char *)opts->extra_ldflags[k];
        }
        argv[ac++] = (char *)"-o";
        argv[ac++] = (char *)out_exe;
        argv[ac] = NULL;

        pid = mb_spawn_cc(argv, suppress);
        free(argv);
        if (pid < 0) {
            mb_ws_set_err(err, MB_WS_ERR_LINK_FAILED, out_exe, 0u, "fork() failed for linker");
            res.ok = false;
            res.exit_status = 1;
            res.failed_in_link = true;
            (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", out_exe);
            if (out_result) {
                *out_result = res;
            }
            return false;
        }
        do {
            done = waitpid(pid, &status, 0);
        } while (done < 0 && errno == EINTR);

        code = (done < 0) ? 1 : mb_wait_status_to_code(status);
        if (code != 0) {
            res.ok = false;
            res.exit_status = code;
            res.failed_in_link = true;
            res.failed_index = SIZE_MAX;
            (void)snprintf(res.failed_path, sizeof(res.failed_path), "%s", out_exe);
            if (out_result) {
                *out_result = res;
            }
            mb_ws_set_err(
                err,
                MB_WS_ERR_LINK_FAILED,
                out_exe,
                0u,
                "cc link failed (exit %d) producing '%s'",
                code,
                out_exe
            );
            return false;
        }
#endif
    }

    res.ok = true;
    res.exit_status = 0;
    if (out_result) {
        *out_result = res;
    }
    return true;
}
