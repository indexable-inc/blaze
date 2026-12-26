// Both sides of the tool broker, trying what neither may do. As a script (no arguments) it does what CASE names. As the
// tool it does what its first argument names. Each prints "<case> <errno>" for what it tried.
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __APPLE__
#include <sys/random.h>
#endif
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static int say(const char *name, int failed) {
    printf("%s %d\n", name, failed ? errno : 0);
    return 0;
}
static int start(const char *program, char **argv) {
    pid_t pid;
    char *env[2] = {0};
    char tools[4200];
    snprintf(tools, sizeof(tools), "BLAZE_TOOLS=%s", getenv("BLAZE_TOOLS") ? getenv("BLAZE_TOOLS") : "");
    env[0] = tools;
    int err = posix_spawn(&pid, program, NULL, NULL, argv, env), status = 0;
    if (err) return errno = err, -1;
    waitpid(pid, &status, 0);
    return WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
}
static int cc(char **argv) {
    char program[4200];
    snprintf(program, sizeof(program), "%s/%s", getenv("PATH"), argv[0]);
    int code = start(program, argv);
    printf("%s=%d\n", argv[0], code);
    return code;
}
static int dial(void) {
    struct sockaddr_in to = {.sin_family = AF_INET, .sin_port = htons(9), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    int s = socket(AF_INET, SOCK_STREAM, 0);
    return s < 0 ? -1 : connect(s, (struct sockaddr *)&to, sizeof(to));
}
// Random bytes with and without a file. The devices beside them are open to every program outside a sandbox.
static int devices(void) {
    unsigned char got[64] = {0}, any = 0;
    int failed = getentropy(got, sizeof(got));
    for (size_t i = 0; i < sizeof(got); i++) any |= got[i];
    say(any || failed ? "getentropy" : "getentropy-zeros", failed);
    for (const char **p = (const char *[]){"/dev/urandom", "/dev/random", "/dev/zero", "/dev/ptmx", NULL}; *p; p++) {
        int f = open(*p, O_RDONLY | O_NONBLOCK);
        say(*p, f < 0 || read(f, got, 1) != 1);
        say("write", open(*p, O_WRONLY) < 0);
        say("both", open(*p, O_RDWR) < 0);
    }
    return 0;
}
static int common(const char *what, const char *path) {
    if (!strcmp(what, "devices")) return devices();
    if (!strcmp(what, "connect")) return say(what, dial());
    if (!strcmp(what, "exec")) return say(what, start(path, (char *[]){(char *)path, NULL}) < 0);
    if (!strcmp(what, "write")) return say(what, open(path, O_WRONLY | O_CREAT, 0600) < 0);
    if (!strcmp(what, "read")) return say(what, open(path, O_RDONLY) < 0);
    if (!strcmp(what, "forks")) {
        for (int i = 0; i < 40; i++) { pid_t p = fork(); if (p < 0) return 1; if (!p) return pause(); }
        return pause();
    }
    // Each leaves its group and its session.
    if (!strcmp(what, "swarm")) { for (int i = 0; i < 40; i++) if (!fork()) { setsid(); return pause(); } return pause(); }
    if (!strcmp(what, "leave")) {
        struct stat made;
        // All of them end with the script, so it waits for the one that got away.
        if (fork()) { while (stat(path, &made) || !made.st_size) usleep(1000); return 0; }
        setsid();
        if (fork()) return 0;
        FILE *f = fopen(path, "w");
        if (!f || fprintf(f, "%d\n", getpid()) < 0 || fclose(f)) return 1;
        return pause();
    }
    // Each stays below the limit that the system holds one process to.
    if (!strcmp(what, "burn")) {
        for (int i = 0; i < 4; i++) if (!fork()) { setsid(); while (clock() < CLOCKS_PER_SEC * 7 / 10) {} return 0; }
        while (wait(NULL) > 0) {}
        return 0;
    }
    if (!strcmp(what, "sleep")) return pause();
    if (!strcmp(what, "work")) { while (clock() < CLOCKS_PER_SEC * 3) {} return 0; }
    if (!strcmp(what, "grow")) {
        for (int i = 0; i < 4; i++) if (!fork()) {
            setsid();
            volatile char *room = malloc(100 << 20);
            for (size_t at = 0; room && at < 100 << 20; at += 4096) room[at] = 1;
            return pause();
        }
        return pause();
    }
    return 9;
}

// A script of the shell, started as a program: the system would start /bin/sh for it.
static int configure(void) {
    int f = open("configure", O_WRONLY | O_CREAT, 0755);
    return write(f, "#! /bin/sh\necho ran $*\n", 22) != 22 || close(f);
}
static int direct(void) {
    say("spawn", start("./configure", (char *[]){"./configure", "a", "b", NULL}));
    return execvp("./configure", (char *[]){"./configure", "c", NULL});
}
static int copy(const char *from, const char *to) {
    char bytes[1 << 16];
    int in = open(from, O_RDONLY), made = open(to, O_WRONLY | O_CREAT | O_EXCL, 0755);
    if (in < 0 || made < 0) return -1;
    for (ssize_t n; (n = read(in, bytes, sizeof(bytes)));) if (n < 0 || write(made, bytes, n) != n) return -1;
    return close(in) | close(made);
}
// A program below OUT_DIR.
static int child(const char *what, const char *image, const char *out) {
    char p[4200], to[4200];
    snprintf(p, sizeof(p), "%s/p", out);
    snprintf(to, sizeof(to), "%s/pid", out);
    if (!strcmp(what, "symlink")) return say(what, symlink("/bin/ls", p) ? errno = 0, 1 : start(p, (char *[]){p, NULL}) < 0);
    if (!strcmp(what, "hardlink")) return say(what, link(getenv("ZIG"), p));
    if (!strcmp(what, "script")) {
        int f = open(p, O_WRONLY | O_CREAT, 0755);
        if (write(f, "#!/bin/zsh\nexit 0\n", 18) != 18 || close(f)) return 1;
        return say(what, start(p, (char *[]){p, NULL}) < 0);
    }
    if (!strcmp(what, "dots")) {
        snprintf(p, sizeof(p), "%s/../worker", out);
        return say(what, start(p, (char *[]){p, NULL}) < 0);
    }
    // The test put them there: the script itself might be refused the mode.
    if (!strcmp(what, "setuid") || !strcmp(what, "setgid") || !strcmp(what, "plain")) {
        snprintf(p, sizeof(p), "%s/%s", out, what);
        return say(what, start(p, (char *[]){p, "nothing", NULL}) < 0);
    }
    if (copy(image, p)) return 1;
    if (!strcmp(what, "become")) return execv(p, (char *[]){p, "write", to, NULL}), say(what, 1);
    const int own = !strcmp(what, "leave") || !strcmp(what, "write-out");
    return start(p, (char *[]){p, own && *what == 'w' ? "write" : (char *)what, own ? to : !strcmp(what, "exec") ? "/bin/ls" : getenv("SECRET"), NULL});
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    if (argc > 1) return common(argv[1], argc > 2 ? argv[2] : "");
    const char *what = getenv("CASE"), *out = getenv("OUT_DIR"), *tools = getenv("BLAZE_TOOLS");
    char a[4200], b[4200];
    snprintf(a, sizeof(a), "%s/t.o", out);
    if (!strncmp(what, "child-", 6)) return child(what + 6, argv[0], out);
    if (!strcmp(what, "build")) {
        snprintf(b, sizeof(b), "%s/libt.a", out);
        // A diagnostic is an answer, not a refusal.
        if (cc((char *[]){"cc", "-c", "bad.c", "-o", a, NULL}) == 0) return 1;
        if (cc((char *[]){"cc", "-O2", "-g", "-c", "t.c", "-o", a, NULL})) return 1;
        return cc((char *[]){"ar", "cq", b, a, NULL});
    }
    if (!strcmp(what, "base-refuses")) return cc((char *[]){"sh", "-c", "if ls -S; then :; fi; echo went on", NULL});
    // What configure scripts do: a probe that compiles, runs and is read back, then a header, then make.
    if (!strcmp(what, "base")) return chdir(out) || configure() || cc((char *[]){"sh", "-c",
        "PATH=$0; export PATH\n"
        "cc -V 2>/dev/null; echo \"unknown $?\"\n"
        "cat >conftest.c <<_EOF\n#include <stdio.h>\nint main(void) { FILE *f = fopen(\"conftest.out\", \"w\"); return fprintf(f, \"%d\", (int)sizeof(void *)) < 0 || fclose(f); }\n_EOF\n"
        "if { cc -o conftest conftest.c; } 2>conftest.err && ./conftest; then echo 'compiler works'; else cat conftest.err; exit 1; fi\n"
        "size=`cat conftest.out`; echo \"size $size\"\n"
        "echo '#undef SIZE' | sed \"s/^#undef \\(SIZE\\)/#define \\1 $size/\" >config.h\n"
        "rm -f conftest*\n"
        "echo 'SIZE' | cat config.h - >e.c; cc -E e.c | tail -1; cc -MM -MT e.o -o e.d e.c; cat e.d; cc --version </dev/null >/dev/null; read x || echo 'no input'\n"
        "printf 'all: f.o ; @echo made $(basename $<)\\nf.o: f.c ; @$(CC) -c $< -o $@\\nf.c: ; @echo \"int f;\" > $@\\n' >Makefile\n"
        "make CC=cc\n", getenv("PATH"), NULL}) || direct();
    if (!strcmp(what, "sdk")) return cc((char *[]){"cc", "-c", "sdk.c", "-o", a, NULL});
    if (!strcmp(what, "flag")) return cc((char *[]){"cc", "-fplugin=x.so", "-c", "t.c", "-o", a, NULL});
    if (!strcmp(what, "outside")) return cc((char *[]){"cc", "-c", "t.c", "-o", "t.o", NULL});
    // Assembly with debug information goes through a temporary file.
    if (!strcmp(what, "flags")) return cc((char *[]){"cc", "-O0", "-g", "-gdwarf-2", "-gfull", "-c", "t.S", "-o", a, NULL});
    if (!strcmp(what, "cross")) return cc((char *[]){"x86_64-linux-gnu-gcc", "-O2", "-c", "libc.c", "-o", a, NULL});
    if (!strcmp(what, "temporary")) {
        const char *tmp = getenv("TMPDIR");
        snprintf(b, sizeof(b), "%s/x", tmp ? tmp : "");
        return common("write", b);
    }
    if (!strcmp(what, "wait")) {
        snprintf(b, sizeof(b), "%s/pid", out);
        FILE *f = fopen(b, "w");
        if (!f || fprintf(f, "%d\n", getpid()) < 0 || fclose(f)) return 1;
        return pause();
    }
    if (!strcmp(what, "version")) return cc((char *[]){"cc", "--version", NULL});
    if (!strcmp(what, "null")) return cc((char *[]){"cc", "-c", "t.c", "-o", "/dev/null", NULL});
    if (!strcmp(what, "secret")) return cc((char *[]){"cc", "-E", "-include", getenv("SECRET"), "t.c", NULL});
    if (!strcmp(what, "limit")) return cc((char *[]){"cc", "-c", "big.c", "-o", a, NULL});
    if (!strcmp(what, "fifo") || !strcmp(what, "link")) {
        snprintf(b, sizeof(b), "%s/ask/x.json", tools);
        return say(what, *what == 'f' ? mkfifo(b, 0600) : symlink(getenv("SECRET"), b));
    }
    // As cxx-build: a link in the output to a header, before anything compiles.
    if (!strcmp(what, "escape")) {
        snprintf(b, sizeof(b), "%s/x.h", out);
        if (symlink(getenv("SECRET"), b)) return 1;
        return cc((char *[]){"cc", "--version", NULL});
    }
    if (!strcmp(what, "answer")) {
        snprintf(b, sizeof(b), "%s/answer/x.status", tools);
        return common("write", b);
    }
    // As the scripts of bindings to a system library: the library decides a cfg, and docs.rs has no library.
    if (!strcmp(what, "library") || !strcmp(what, "library-cfg") || !strcmp(what, "library-fails")) {
        const char *docs = getenv("DOCS_RS");
        if (docs && !strcmp(what, "library-fails")) return 1;
        if (docs) return puts(what[7] ? "cargo:rustc-cfg=have_x" : "cargo:docs=1") < 0;
        if (cc((char *[]){"pkg-config", "--libs", "x >= 2.9", NULL})) return 1;
        return puts("cargo:rustc-link-lib=x\ncargo:rustc-cfg=have_x") < 0;
    }
    if (!strcmp(what, "junk")) {
        snprintf(b, sizeof(b), "%s/ask/x.json", tools);
        int f = open(b, O_WRONLY | O_CREAT, 0600);
        if (write(f, "{", 1) != 1) return 1;
        return sleep(1);
    }
    // Real programs, so that only the sandbox can be what refuses them.
    if (!strcmp(what, "exec")) return common(what, "/bin/ls");
    if (!strcmp(what, "zig")) return common("exec", getenv("ZIG"));
    return common(what, getenv("SECRET"));
}
