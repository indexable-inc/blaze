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
enum { OWN = 2 };
static char *own[OWN];
static char shell[2][4096];
extern char **environ;
#define REFUSED(path) ((void)0)

// Before `main`, so that no script can name other directories. A script does not see the variable either, and the
// programs that it starts do not load this file.
__attribute__((constructor)) static void start(void) {
    const char *names[] = {"CARGO_MANIFEST_DIR", "OUT_DIR"};
    for (int i = 0; i < 2; i++) {
        const char *path = getenv(names[i]);
        if (!path || !(own[i] = strdup(path))) _exit(68);
    }
    unsetenv("DYLD_INSERT_LIBRARIES");
    Dl_info self;
    if (!dladdr((void *)start, &self) || !self.dli_fname) _exit(68);
    const char *end = strrchr(self.dli_fname, '/');
    for (int i = 0; i < 2; i++)
        if (!end || snprintf(shell[i], sizeof(shell[i]), "%.*s/%s", (int)(end - self.dli_fname), self.dli_fname, i ? "bash" : "sh") >= (int)sizeof(shell[i])) _exit(68);
}

enum { WORDS = 4096 };
// Which of `shell` runs it, and its `words`, when `path` is a script of the shell that the system refused. Else null.
static const char *scripted(int failed, const char *path, char *const args[], const char **words) {
    if ((failed != EPERM && failed != EACCES) || !strchr(path, '/') || access(path, X_OK)) return NULL;
    char line[128];
    const int f = open(path, O_RDONLY | O_CLOEXEC);
    if (f < 0) return NULL;
    const ssize_t n = read(f, line, sizeof(line) - 1);
    close(f);
    if (n < 2) return NULL;
    line[n] = 0;
    line[strcspn(line, "\n")] = 0;
    if (strncmp(line, "#!", 2)) return NULL;
    const char *with = line + 2 + strspn(line + 2, " ");
    const int bash = !strcmp(with, "/bin/bash") || !strcmp(with, "/usr/bin/env bash");
    if (!bash && strcmp(with, "/bin/sh") && strcmp(with, "/usr/bin/env sh")) return NULL;
    int count = 0;
    words[count++] = bash ? "bash" : "sh";
    words[count++] = path;
    for (int i = 1; args[0] && args[i]; i++) {
        if (count == WORDS - 1) return NULL;
        words[count++] = args[i];
    }
    words[count] = NULL;
    return shell[bash];
}

static int own_spawn(pid_t *pid, const char *path, const posix_spawn_file_actions_t *files, const posix_spawnattr_t *attr, char *const args[], char *const env[]) {
    const char *words[WORDS];
    const int failed = posix_spawn(pid, path, files, attr, args, env);
    const char *with = scripted(failed, path, args, words);
    return with ? posix_spawn(pid, with, files, attr, (char *const *)words, env) : failed;
}

static int own_spawnp(pid_t *pid, const char *path, const posix_spawn_file_actions_t *files, const posix_spawnattr_t *attr, char *const args[], char *const env[]) {
    const char *words[WORDS];
    const int failed = posix_spawnp(pid, path, files, attr, args, env);
    const char *with = scripted(failed, path, args, words);
    return with ? posix_spawn(pid, with, files, attr, (char *const *)words, env) : failed;
}

static int own_execvp(const char *path, char *const args[]) {
    const char *words[WORDS];
    execvp(path, args);
    const int failed = errno;
    const char *with = scripted(failed, path, args, words);
    if (with) execve(with, (char *const *)words, environ);
    else errno = failed;
    return -1;
}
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
