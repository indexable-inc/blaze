// Loaded into each script. The sandbox refuses the attributes of the directories above the script's own ones, which
// `realpath` asks for. Those calls get the same answer on every machine here, so nothing real is learned: a directory,
// 0755, of user 0, all else 0. What the system answers, and every other refusal, stays.
// And a file that starts with "#!/bin/sh", or with bash, runs in our own shell, which lies beside this library: the sandbox refuses the
// one of the system.
#include <dlfcn.h>
#include <errno.h>
#include <spawn.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/attr.h>
#include <sys/fcntl.h>
#include <sys/stat.h>
#include <sys/vnode.h>
#include <unistd.h>

#ifndef BLAZE_MACRO_PARENTS
enum { OWN = 3 };
static char *own[OWN];
static void find_shells(void *here);
#define REFUSED(path) ((void)0)

// Before `main`, so that no script can name other directories. A script does not see the variable either, and the
// programs that it starts do not load this file.
__attribute__((constructor)) static void start(void) {
    const char *names[] = {"CARGO_MANIFEST_DIR", "OUT_DIR", "HOME"};
    for (int i = 0; i < 2; i++) {
        const char *path = getenv(names[i]);
        if (!path || !(own[i] = strdup(path))) _exit(68);
    }
    const char *home = getenv(names[2]);
    if (home && home[0] == '/' && !(own[2] = strdup(home))) _exit(68);
    unsetenv("DYLD_INSERT_LIBRARIES");
    find_shells((void *)start);
}

#define SYSTEM(call) call
#include "shells.h"
#endif

static int parent(const char *path) {
    if (errno != EPERM || !path || path[0] != '/') return 0;
    const size_t n = strlen(path);
    for (int i = 0; i < OWN; i++)
        if (own[i] && !strncmp(own[i], path, n) && own[i][n] == '/') return 1;
    return 0;
}

static int fixed(int result, const char *path, struct stat *to) {
    if (result == 0) return result;
    if (!parent(path)) {
        REFUSED(path);
        return result;
    }
    memset(to, 0, sizeof(*to));
    to->st_mode = S_IFDIR | 0755;
    return 0;
}

static int own_stat(const char *path, struct stat *to) { return fixed(stat(path, to), path, to); }
static int own_lstat(const char *path, struct stat *to) { return fixed(lstat(path, to), path, to); }
static int own_fstatat(int dir, const char *path, struct stat *to, int flags) { return fixed(fstatat(dir, path, to, flags), path, to); }

// Only the question of `realpath`. The name is the one that the caller gave.
static int own_getattrlist(const char *path, void *list, void *to, size_t size, unsigned options) {
    const int result = getattrlist(path, list, to, size, options);
    const struct attrlist *asked = list;
    if (result == 0 || !parent(path) || asked->commonattr != (ATTR_CMN_NAME | ATTR_CMN_DEVID | ATTR_CMN_OBJTYPE | ATTR_CMN_OBJID) ||
        asked->volattr || asked->dirattr || asked->fileattr || asked->forkattr) return result;
    struct __attribute__((packed, aligned(4))) {
        uint32_t length;
        attrreference_t name;
        dev_t device;
        fsobj_type_t type;
        fsobj_id_t object;
        char text[256];
    } answer;
    memset(&answer, 0, sizeof(answer));
    const char *name = strrchr(path, '/') + 1;
    const size_t n = strlen(name) + 1;
    if (n > sizeof(answer.text)) return result;
    memcpy(answer.text, name, n);
    answer.length = (uint32_t)(offsetof(__typeof__(answer), text) + ((n + 3) & ~3ul));
    answer.name.attr_dataoffset = offsetof(__typeof__(answer), text) - offsetof(__typeof__(answer), name);
    answer.name.attr_length = (uint32_t)n;
    answer.type = VDIR;
    if (size < answer.length) return result;
    memcpy(to, &answer, answer.length);
    return 0;
}

__attribute__((used, section("__DATA,__interpose"))) static const struct { const void *ours, *system; } calls[] = {
    {own_stat, stat}, {own_lstat, lstat}, {own_fstatat, fstatat}, {own_getattrlist, getattrlist},
#ifndef BLAZE_MACRO_PARENTS
    {own_spawn, posix_spawn}, {own_spawnp, posix_spawnp}, {own_execvp, execvp},
#endif
};
