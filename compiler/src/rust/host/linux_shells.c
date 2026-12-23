// Loaded into each script on Linux. What else parents.c does on macOS, the supervisor does here: see linux_answers.zig.
#define _GNU_SOURCE
#include <stdlib.h>
#define SYSTEM(call) ((__typeof__(&call))next(#call))
static void *next(const char *name);
#include "shells.h"

static void *next(const char *name) {
    void *call = dlsym(RTLD_NEXT, name);
    if (!call) _exit(68);
    return call;
}

// Before `main`, so a script does not see the variable, and the programs that it starts do not load this file.
__attribute__((constructor)) static void start(void) {
    unsetenv("LD_PRELOAD");
    find_shells((void *)start);
}

int posix_spawn(pid_t *pid, const char *path, const posix_spawn_file_actions_t *files, const posix_spawnattr_t *attr, char *const args[], char *const env[]) {
    return own_spawn(pid, path, files, attr, args, env);
}

int posix_spawnp(pid_t *pid, const char *path, const posix_spawn_file_actions_t *files, const posix_spawnattr_t *attr, char *const args[], char *const env[]) {
    return own_spawnp(pid, path, files, attr, args, env);
}

int execvp(const char *path, char *const args[]) { return own_execvp(path, args); }
