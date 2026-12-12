#ifndef MBLAZE_HOST_H
#define MBLAZE_HOST_H

/* Included after the generated prelude's types and enum constructors. Owned
 * strings and file buffers use malloc/realloc so generated code can grow and
 * free them. Borrowed paths and iterator backing arrays use host storage. */
#include "mblaze_sys_state.h"
#include "mblaze_std_shim.h"

typedef __mb_host__path__Path MbHostPath;
typedef __mb_host__io__Error MbHostError;

/* Borrowed paths and iterator backing arrays live for the CLI invocation.
 * Keep their addresses stable even as later system calls allocate. */
typedef struct MbHostBlock {
    struct MbHostBlock *next;
    void *data;
} MbHostBlock;
#ifdef MBLAZE_SHARDED
extern MbHostBlock *mb_host_blocks;
#define MBLAZE_DEFINE_HOST_STATE MbHostBlock *mb_host_blocks;
#else
static MbHostBlock *mb_host_blocks;
#endif
static inline void mb_host_release(void) {
    while (mb_host_blocks != NULL) {
        MbHostBlock *block = mb_host_blocks;
        mb_host_blocks = block->next;
        free(block->data);
        free(block);
    }
}

static inline void *mb_host_storage(size_t count, size_t size) {
    MbHostBlock *block;
    if (count == 0u) { return NULL; }
    if (size == 0u || count > (size_t)PTRDIFF_MAX / size) {
        mblaze_panic("host storage size overflow");
    }
    if (mb_host_blocks == NULL && atexit(mb_host_release) != 0) {
        mblaze_panic("cannot register host storage cleanup");
    }
    block = (MbHostBlock *)malloc(sizeof(*block));
    if (block == NULL || (block->data = calloc(count, size)) == NULL) {
        free(block);
        mblaze_panic("host storage allocation failed");
    }
    block->next = mb_host_blocks;
    mb_host_blocks = block;
    return block->data;
}

static inline MbStrSlice mb_host_copy(const char *text, size_t len) {
    char *out;
    if (len == SIZE_MAX) { mblaze_panic("host path length overflow"); }
    out = (char *)mb_host_storage(len + 1u, 1u);
    if (len != 0u) { memcpy(out, text, len); }
    return (MbStrSlice){out, len};
}

static inline char *mb_host_cstr(MbStrSlice text) {
    char *out;
    if (text.len >= (size_t)PTRDIFF_MAX ||
        (text.len != 0u && (text.ptr == NULL || memchr(text.ptr, 0, text.len) != NULL))) {
        return NULL;
    }
    out = (char *)malloc(text.len + 1u);
    if (out == NULL) { mblaze_panic("host path allocation failed"); }
    if (text.len != 0u) { memcpy(out, text.ptr, text.len); }
    out[text.len] = 0;
    return out;
}

static inline MbStrSlice mb_host_error(uint32_t code) {
    const char *s = mb_os_err_str((MbOsErr)code);
    return (MbStrSlice){s, strlen(s)};
}

static inline uint32_t mb_host_write_stream(bool err, MbSliceConst_u8 bytes) {
    bool ok = err ? mb_std_stderr_write(bytes.ptr, bytes.len) : mb_std_stdout_write(bytes.ptr, bytes.len);
    return ok ? MB_OS_OK : MB_OS_ERR_IO;
}

static inline CopiedIter__MbString mb_host_args(void) {
    size_t n = mb_std_arg_count();
    for (size_t i = 0u; i < n; ++i) {
        const char *arg = mb_std_arg_get(i);
        if (arg == NULL) { mblaze_panic("missing host argument"); }
        if (!mb_utf8_is_valid((const uint8_t *)arg, strlen(arg))) { mblaze_panic("non-UTF-8 argument"); }
    }
    MbString *values = (MbString *)mb_host_storage(n, sizeof(*values));
    for (size_t i = 0u; i < n; ++i) {
        const char *arg = mb_std_arg_get(i);
        if (arg == NULL || !mb_string_from_utf8((const uint8_t *)arg, strlen(arg), &values[i])) {
            while (i != 0u) { mb_string_free(&values[--i]); }
            mblaze_panic("host argument allocation failed");
        }
    }
    return (CopiedIter__MbString){values, n};
}

static inline Result__MbString____mb_host__env__VarError mb_host_var(MbStrSlice name) {
    char *key = mb_host_cstr(name);
    const char *value = key != NULL ? mb_os_getenv(key) : NULL;
    free(key);
    if (value == NULL || !mb_utf8_is_valid((const uint8_t *)value, strlen(value))) {
        return Result__MbString____mb_host__env__VarError__make_Err((__mb_host__env__VarError){0});
    }
    return Result__MbString____mb_host__env__VarError__make_Ok(
        MbString__from_str((MbStrSlice){value, strlen(value)}));
}

static inline Result____mb_host__path__PathBuf____mb_host__io__Error mb_host_cwd(void) {
    size_t cap = 256u, len = 0u;
    MbOsErr err;
    for (;;) {
        char *buf = (char *)malloc(cap);
        if (buf == NULL) { err = MB_OS_ERR_NO_MEM; break; }
        if (mb_os_getcwd(buf, cap, &len, &err)) {
            __mb_host__path__PathBuf path = {{mb_host_copy(buf, len)}};
            free(buf);
            return Result____mb_host__path__PathBuf____mb_host__io__Error__make_Ok(path);
        }
        free(buf);
        if (err != MB_OS_ERR_RANGE || cap > SIZE_MAX / 2u) { break; }
        cap *= 2u;
    }
    return Result____mb_host__path__PathBuf____mb_host__io__Error__make_Err((MbHostError){(uint32_t)err});
}

static inline const MbHostPath *mb_host_path(MbStrSlice text) {
    MbHostPath *path = (MbHostPath *)mb_host_storage(1u, sizeof(*path));
    path->text = text;
    return path;
}

#if MBLAZE_OS_WINDOWS
static inline bool mb_host_drive(MbStrSlice path) {
    return path.len >= 2u && path.ptr[1] == ':' &&
        ((path.ptr[0] >= 'a' && path.ptr[0] <= 'z') ||
         (path.ptr[0] >= 'A' && path.ptr[0] <= 'Z'));
}
#endif

static inline bool mb_host_absolute(MbStrSlice path) {
#if MBLAZE_OS_WINDOWS
    return (path.len >= 3u && mb_host_drive(path) && mb_std_path_is_sep(path.ptr[2])) ||
        (path.len >= 2u && mb_std_path_is_sep(path.ptr[0]) && mb_std_path_is_sep(path.ptr[1]));
#else
    return path.len != 0u && path.ptr[0] == '/';
#endif
}

#if MBLAZE_OS_WINDOWS
static inline bool mb_host_literal_path(MbStrSlice path) {
    return path.len >= 4u && path.ptr[0] == '\\' && path.ptr[1] == '\\' &&
        (path.ptr[2] == '?' || path.ptr[2] == '.') && path.ptr[3] == '\\';
}

static inline int mb_host_path_cmp(MbStrSlice left, MbStrSlice right) {
    bool left_literal = mb_host_literal_path(left);
    bool right_literal = mb_host_literal_path(right);
    size_t len = left.len < right.len ? left.len : right.len;
    for (size_t i = 0u; i < len; ++i) {
        unsigned char a = (unsigned char)left.ptr[i];
        unsigned char b = (unsigned char)right.ptr[i];
        if (!left_literal && a == '\\') { a = '/'; }
        if (!right_literal && b == '\\') { b = '/'; }
        if (a != b) { return a < b ? -1 : 1; }
    }
    return (left.len > right.len) - (left.len < right.len);
}
#endif

static inline MbStrSlice mb_host_join(MbStrSlice base, MbStrSlice part) {
    if (base.len == 0u || mb_host_absolute(part)) { return mb_host_copy(part.ptr, part.len); }
#if MBLAZE_OS_WINDOWS
    bool sep;
    if (mb_host_drive(part)) { return mb_host_copy(part.ptr, part.len); }
    if (part.len > 0u && mb_std_path_is_sep(part.ptr[0])) {
        /* A rooted component keeps the drive or UNC share, dropping the rest. */
        if (mb_host_drive(base)) {
            base.len = 2u;
        } else if (mb_host_absolute(base)) {
            size_t i = 2u;
            /* Extended UNC paths start the server name after \\?\UNC\. */
            if (base.len >= 8u && base.ptr[2] == '?' && mb_std_path_is_sep(base.ptr[3]) &&
                (base.ptr[4] == 'U' || base.ptr[4] == 'u') &&
                (base.ptr[5] == 'N' || base.ptr[5] == 'n') &&
                (base.ptr[6] == 'C' || base.ptr[6] == 'c') &&
                mb_std_path_is_sep(base.ptr[7])) {
                i = 8u;
            }
            while (i < base.len && !mb_std_path_is_sep(base.ptr[i])) { ++i; }
            if (i < base.len) { ++i; }
            while (i < base.len && !mb_std_path_is_sep(base.ptr[i])) { ++i; }
            base.len = i;
        } else {
            return mb_host_copy(part.ptr, part.len);
        }
        sep = false;
    } else {
        sep = !mb_std_path_is_sep(base.ptr[base.len - 1u]) &&
            !(base.len == 2u && mb_host_drive(base));
    }
#else
    bool sep = base.ptr[base.len - 1u] != '/';
#endif
    if (base.len > SIZE_MAX - 2u || part.len > SIZE_MAX - 2u - base.len) {
        mblaze_panic("host path length overflow");
    }
    size_t len = base.len + (sep ? 1u : 0u) + part.len;
    char *text = (char *)mb_host_storage(len + 1u, 1u);
    memcpy(text, base.ptr, base.len);
    if (sep) { text[base.len] = MBLAZE_OS_WINDOWS ? '\\' : '/'; }
    if (part.len != 0u) { memcpy(text + len - part.len, part.ptr, part.len); }
#if MBLAZE_OS_WINDOWS
    /* Win32 skips slash conversion for verbatim paths. */
    if (base.len >= 4u && memcmp(base.ptr, "\\\\?\\", 4u) == 0) {
        for (size_t i = len - part.len; i < len; ++i) {
            if (text[i] == '/') { text[i] = '\\'; }
        }
    }
#endif
    return (MbStrSlice){text, len};
}

static inline Option__ref___mb_host__path__Path mb_host_parent(MbStrSlice path) {
    char *s = mb_host_cstr(path);
    MbString parent = mb_string_new();
    bool ok = s != NULL && mb_std_path_parent(s, &parent);
    free(s);
    if (!ok) {
        mb_string_free(&parent);
        return Option__ref___mb_host__path__Path__make_None();
    }
    MbStrSlice text = mb_host_copy(parent.ptr, parent.len);
    mb_string_free(&parent);
    return Option__ref___mb_host__path__Path__make_Some(mb_host_path(text));
}

static inline Result__Vec__u8__MbGlobal____mb_host__io__Error mb_host_read(MbStrSlice path) {
    Vec__u8__MbGlobal vec = {0};
    char *name = mb_host_cstr(path);
    bool ok = mb_std_fs_read_to_vec(name, &vec.ptr, &vec.len);
    free(name);
    if (!ok) {
        return Result__Vec__u8__MbGlobal____mb_host__io__Error__make_Err(
            (MbHostError){(uint32_t)mb_std_last_os_err()});
    }
    vec.cap = vec.len;
    return Result__Vec__u8__MbGlobal____mb_host__io__Error__make_Ok(vec);
}

static inline Result__MbString____mb_host__io__Error mb_host_read_text(MbStrSlice path) {
    Result__Vec__u8__MbGlobal____mb_host__io__Error bytes = mb_host_read(path);
    if (bytes.tag == Result__Vec__u8__MbGlobal____mb_host__io__Error__TAG_Err) {
        return Result__MbString____mb_host__io__Error__make_Err(bytes.data.Err._0);
    }
    Vec__u8__MbGlobal vec = bytes.data.Ok._0;
    if (!mb_utf8_is_valid(vec.ptr, vec.len)) {
        mb_std_fs_free_buf(vec.ptr);
        return Result__MbString____mb_host__io__Error__make_Err((MbHostError){MB_OS_ERR_INVALID});
    }
    return Result__MbString____mb_host__io__Error__make_Ok((MbString){(char *)vec.ptr, vec.len, vec.cap});
}

static inline Result____mb_host__fs__Metadata____mb_host__io__Error mb_host_metadata(MbStrSlice path) {
    MbOsStat st;
    MbOsErr err = MB_OS_ERR_INVALID;
    char *name = mb_host_cstr(path);
    bool ok = name != NULL && mb_os_stat(name, &st, &err);
    free(name);
    if (!ok) {
        return Result____mb_host__fs__Metadata____mb_host__io__Error__make_Err((MbHostError){(uint32_t)err});
    }
    return Result____mb_host__fs__Metadata____mb_host__io__Error__make_Ok((__mb_host__fs__Metadata){st.size, st.mode});
}

static inline uint32_t mb_host_permissions(MbStrSlice path, uint32_t mode) {
#if MBLAZE_OS_POSIX
    char *name = mb_host_cstr(path);
    if (name == NULL) { return MB_OS_ERR_INVALID; }
    int rc;
    do {
        rc = chmod(name, (mode_t)(mode & 07777u));
    } while (rc < 0 && errno == EINTR);
    MbOsErr err = rc == 0 ? MB_OS_OK : mb_os_errno_to_err(errno);
    free(name);
    return (uint32_t)err;
#else
    (void)path;
    (void)mode;
    return MB_OS_ERR_UNSUPPORTED;
#endif
}

static inline uint32_t mb_host_mkdir(MbStrSlice path) {
    char *name = mb_host_cstr(path);
    if (name == NULL) { return MB_OS_ERR_INVALID; }
    bool ok = mb_std_fs_create_dir_all(name);
    free(name);
    return ok ? MB_OS_OK : (uint32_t)mb_std_last_os_err();
}

static inline uint32_t mb_host_remove_file(MbStrSlice path) {
    char *name = mb_host_cstr(path);
    if (name == NULL) { return MB_OS_ERR_INVALID; }
    bool ok = mb_std_fs_remove_file(name);
    free(name);
    return ok ? MB_OS_OK : (uint32_t)mb_std_last_os_err();
}

static inline uint32_t mb_host_write(MbStrSlice path, MbSliceConst_u8 bytes) {
    char *name = mb_host_cstr(path);
    if (name == NULL) { return MB_OS_ERR_INVALID; }
    bool ok = mb_std_fs_write_all(name, bytes.ptr, bytes.len);
    free(name);
    return ok ? MB_OS_OK : (uint32_t)mb_std_last_os_err();
}

static inline Result____mb_host__fs__ReadDir____mb_host__io__Error mb_host_read_dir(MbStrSlice path) {
    MbDirEntries entries;
    char *name = mb_host_cstr(path);
    bool ok = mb_std_fs_read_dir(name, &entries);
    free(name);
    if (!ok) {
        return Result____mb_host__fs__ReadDir____mb_host__io__Error__make_Err(
            (MbHostError){(uint32_t)mb_std_last_os_err()});
    }
    __mb_host__fs__ReadDir result;
    result.entries.len = entries.len;
    result.entries.ptr = (__mb_host__fs__DirEntry *)mb_host_storage(entries.len, sizeof(*result.entries.ptr));
    for (size_t i = 0u; i < entries.len; ++i) {
        const MbDirEntry *entry = &entries.entries[i];
        result.entries.ptr[i].name = mb_host_copy(entry->name, strlen(entry->name));
        result.entries.ptr[i].dir = entry->is_dir;
    }
    mb_std_dir_entries_free(&entries);
    return Result____mb_host__fs__ReadDir____mb_host__io__Error__make_Ok(result);
}

#endif
