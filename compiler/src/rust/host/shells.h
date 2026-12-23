// A file that starts with "#!/bin/sh", or with bash, runs in our own shell, because the sandbox refuses that of the system. Part of
// the library that is loaded into each script: parents.c on macOS, linux_shells.c on Linux. SYSTEM names the call that ours replaces.
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <spawn.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

extern char **environ;
static char shell[2][4096];

// They lie beside the library that has `here`.
static void find_shells(void *here) {
    Dl_info self;
    if (!dladdr(here, &self) || !self.dli_fname) _exit(68);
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
    const int failed = SYSTEM(posix_spawn)(pid, path, files, attr, args, env);
    const char *with = scripted(failed, path, args, words);
    return with ? SYSTEM(posix_spawn)(pid, with, files, attr, (char *const *)words, env) : failed;
}

static int own_spawnp(pid_t *pid, const char *path, const posix_spawn_file_actions_t *files, const posix_spawnattr_t *attr, char *const args[], char *const env[]) {
    const char *words[WORDS];
    const int failed = SYSTEM(posix_spawnp)(pid, path, files, attr, args, env);
    const char *with = scripted(failed, path, args, words);
    return with ? SYSTEM(posix_spawn)(pid, with, files, attr, (char *const *)words, env) : failed;
}

static int own_execvp(const char *path, char *const args[]) {
    const char *words[WORDS];
    SYSTEM(execvp)(path, args);
    const int failed = errno;
    const char *with = scripted(failed, path, args, words);
    if (with) execve(with, (char *const *)words, environ);
    else errno = failed;
    return -1;
}
