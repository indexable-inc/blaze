/* Run with make test-process-pool on POSIX. */
#if !defined(_POSIX_C_SOURCE) || _POSIX_C_SOURCE < 200809L
#undef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "../src/process_pool.h"

#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef struct Test {
    int gate[2];
    pid_t parent;
    size_t consumed;
} Test;

static volatile sig_atomic_t interrupted;

static void interrupt_wait(int sig) {
    interrupted = sig;
}

/* With two slots, task 2 cannot start until task 1 has exited. Hold
 * task 0 until then, even if the scheduler runs it last. */
static int work(void *ctx, size_t index, FILE *payload) {
    Test *test = ctx;
    if (index == 0u) {
        struct pollfd gate = {test->gate[0], POLLIN, 0};
        char byte;
        if (poll(&gate, 1, 5000) != 1 || read(gate.fd, &byte, 1u) != 1) return 2;
    } else if (index == 1u) {
        /* Interrupt the parent's wait without SA_RESTART. */
        const struct timespec delay = {0, 20000000};
        if (nanosleep(&delay, NULL) || kill(test->parent, SIGUSR1) || nanosleep(&delay, NULL))
            return 3;
    } else if (index == 2u && write(test->gate[1], "!", 1u) != 1) {
        return 4;
    }
    (void)fputc('a' + (int)index, stdout);
    (void)fputc('A' + (int)index, stderr);
    (void)fputc((int)index, payload);
    return index == 1u ? 7 : 0;
}

static int consume(void *ctx, size_t index, int status, FILE *payload) {
    Test *test = ctx;
    if (index != test->consumed || status != (index == 1u ? 7 : 0) ||
        fgetc(payload) != (int)index || fgetc(payload) != EOF) return 1;
    ++test->consumed;
    return 0;
}

static int matches(FILE *stream, const char *expected) {
    if (fseek(stream, 0, SEEK_SET)) return 0;
    while (*expected) {
        if (fgetc(stream) != *expected++) return 0;
    }
    return fgetc(stream) == EOF && !ferror(stream);
}

/* Fill several replay buffers, kill the next worker, then verify that
 * later results still arrive and all children have been reaped. */
static const unsigned char block[262145] = {42};

static int large_work(void *ctx, size_t index, FILE *payload) {
    (void)ctx;
    if (index == 1u) {
        (void)raise(SIGKILL);
        return 2;
    }
    return fwrite(block, 1u, sizeof(block), stdout) != sizeof(block) ||
           fwrite(block, 1u, sizeof(block), payload) != sizeof(block);
}

static int read_block(FILE *stream) {
    size_t i;
    for (i = 0u; i < sizeof(block); ++i) {
        if (fgetc(stream) != block[i]) return 1;
    }
    return 0;
}

static int large_consume(void *ctx, size_t index, int status, FILE *payload) {
    Test *test = ctx;
    if (index != test->consumed || status != (index == 1u ? 128 + SIGKILL : 0) ||
        (index != 1u && read_block(payload)) || fgetc(payload) != EOF || ferror(payload))
        return 1;
    ++test->consumed;
    return 0;
}

int main(void) {
    Test test = {{0, 0}, getpid(), 0u};
    struct sigaction action = {0};
    FILE *out = tmpfile(), *err = tmpfile();
    int saved_out = dup(STDOUT_FILENO), saved_err = dup(STDERR_FILENO);
    char diagnostic[96];
    int result;
    action.sa_handler = interrupt_wait;
    if (!out || !err || saved_out < 0 || saved_err < 0 || pipe(test.gate) ||
        sigemptyset(&action.sa_mask) || sigaction(SIGUSR1, &action, NULL) ||
        dup2(fileno(out), STDOUT_FILENO) < 0 || dup2(fileno(err), STDERR_FILENO) < 0) {
        perror("test-process-pool setup");
        return 1;
    }
    result = pool_run(8u, 2u, &test, work, consume);
    if (fflush(stdout) || fflush(stderr) || dup2(saved_out, STDOUT_FILENO) < 0 ||
        dup2(saved_err, STDERR_FILENO) < 0) return 1;
    if (result == 0 || test.consumed != 8u || interrupted != SIGUSR1 ||
        !matches(out, "abcdefgh") || !matches(err, "ABCDEFGH") ||
        pool_jobs(0u) < 1u || pool_jobs(0u) > 8u || pool_jobs(1u) != 1u ||
        pool_jobs(1024u) != 1024u || pool_jobs(1025u) != 1024u) {
        (void)fprintf(stderr, "FAIL [process-pool] result=%d consumed=%zu signal=%d\n",
                      result, test.consumed, (int)interrupted);
        return 1;
    }
    if (close(test.gate[0]) || close(test.gate[1]) || fclose(out) || fclose(err)) return 1;
    test.consumed = 0u;
    out = tmpfile();
    err = tmpfile();
    if (!out || !err || dup2(fileno(err), STDERR_FILENO) < 0 ||
        close(STDOUT_FILENO) || !pool_run(1u, 1u, &test, large_work, large_consume) ||
        test.consumed != 0u || dup2(fileno(out), STDOUT_FILENO) < 0 ||
        lseek(fileno(err), 0, SEEK_SET) < 0 || ftruncate(fileno(err), 0)) return 1;
    result = pool_run(3u, 2u, &test, large_work, large_consume);
    if (fflush(stdout) || fflush(stderr) || dup2(saved_out, STDOUT_FILENO) < 0 ||
        dup2(saved_err, STDERR_FILENO) < 0 || close(saved_out) || close(saved_err)) return 1;
    (void)snprintf(diagnostic, sizeof(diagnostic),
                   "process pool: task 1 terminated by signal %d\n", SIGKILL);
    if (!result || test.consumed != 3u || waitpid(-1, NULL, WNOHANG) != -1 ||
        errno != ECHILD || fseek(out, 0, SEEK_SET) || read_block(out) ||
        read_block(out) || fgetc(out) != EOF || ferror(out) ||
        !matches(err, diagnostic) ||
        fclose(out) || fclose(err)) {
        (void)fprintf(stderr, "FAIL [process-pool] large captures and signal handling\n");
        return 1;
    }
    (void)puts("PASS [process-pool] ordered output, payloads, failure, interrupt, signals and job limits");
    return 0;
}
