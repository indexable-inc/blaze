// parents.c for macros, in the library that their programs open. The loader honours these calls only in a library that is
// there from the start, so with BLAZE_MACRO_AGAIN (the run's own output directory) the program starts itself once more.
// It stays in its sandbox: this grants nothing, and names what was refused.
#define BLAZE_MACRO_PARENTS
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

enum { OWN = 3 };
static char *own[OWN];
static char refused[1024];
static pthread_mutex_t refusing = PTHREAD_MUTEX_INITIALIZER;

static void refuse(const char *path) {
    if (errno != EPERM || !path) return;
    pthread_mutex_lock(&refusing);
    snprintf(refused, sizeof(refused), "%s", path);
    pthread_mutex_unlock(&refusing);
    errno = EPERM;
}
#define REFUSED(path) refuse(path)
#include "parents.c"

// Copies the last refused path, if any, and forgets it.
static size_t last_refused(char *to, size_t size) {
    pthread_mutex_lock(&refusing);
    size_t n = strlen(refused);
    if (n > size) n = size;
    memcpy(to, refused, n);
    refused[0] = 0;
    pthread_mutex_unlock(&refusing);
    return n;
}

int blaze_macro_answer(const void *entries, size_t count, const void *packet, size_t len, size_t (*last)(char *, size_t));

// What macro_program.rs calls. No other thread runs yet.
int blaze_macro_run(const void *entries, size_t count) {
    char path[4096];
    struct stat stat;
    const char *out = getenv("OUT_DIR"), *caller = getenv("BLAZE_MACRO_OUT");
    if (!out || (size_t)snprintf(path, sizeof(path), "%s/requests", out) >= sizeof(path)) return 71;
    const int file = open(path, O_RDONLY | O_CLOEXEC);
    char *packet = NULL;
    if (file < 0 || fstat(file, &stat) || !(packet = malloc((size_t)stat.st_size + 1))) {
        perror(path);
        return 71;
    }
    size_t len = 0;
    for (ssize_t n; len < (size_t)stat.st_size; len += (size_t)n) {
        n = read(file, packet + len, (size_t)stat.st_size - len);
        if (n <= 0) {
            fprintf(stderr, "%s: cut short\n", path);
            return 71;
        }
    }
    close(file);
    // OUT_DIR held the packet. A macro shall see that of the crate that calls it, if any, and nothing of ours.
    if ((caller ? setenv("OUT_DIR", caller, 1) : unsetenv("OUT_DIR")) || unsetenv("BLAZE_MACRO_OUT") || unsetenv("BLAZE_MACRO_HOST")) return 71;
    return blaze_macro_answer(entries, count, packet, len, last_refused);
}

static int own_open(const char *path, int flags, ...) {
    va_list rest;
    va_start(rest, flags);
    const int mode = flags & O_CREAT ? va_arg(rest, int) : 0;
    va_end(rest);
    const int result = open(path, flags, mode);
    if (result < 0) refuse(path);
    return result;
}
__attribute__((used, section("__DATA,__interpose"))) static const struct { const void *ours, *system; } opens[] = {{own_open, open}};

static void again(const char *out) {
    char image[4096];
    uint32_t size = sizeof(image);
    Dl_info here;
    const char *caller = getenv("OUT_DIR");
    if (_NSGetExecutablePath(image, &size) || !dladdr(own, &here) ||
        (caller && setenv("BLAZE_MACRO_OUT", caller, 1)) || setenv("OUT_DIR", out, 1) || unsetenv("BLAZE_MACRO_AGAIN") ||
        setenv("BLAZE_MACRO_HOST", here.dli_fname, 1) || setenv("DYLD_INSERT_LIBRARIES", here.dli_fname, 1)) _exit(68);
    char *args[] = {image, NULL};
    execv(image, args);
    perror(image);
    _exit(69);
}

__attribute__((constructor)) static void start(void) {
    if (!getenv("DYLD_INSERT_LIBRARIES")) {
        const char *out = getenv("BLAZE_MACRO_AGAIN");
        if (out) again(out);
        return;
    }
    const char *names[OWN] = {"CARGO_MANIFEST_DIR", "OUT_DIR", "BLAZE_MACRO_OUT"};
    for (int i = 0; i < OWN; i++) {
        const char *path = getenv(names[i]);
        if (path && !(own[i] = strdup(path))) _exit(68);
    }
    unsetenv("DYLD_INSERT_LIBRARIES");
}
