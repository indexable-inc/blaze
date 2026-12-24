// Thread-locals of C. From compiler/ for each target aarch64-macos, aarch64-linux-gnu and x86_64-linux-gnu:
//   zig cc -target $target -O2 -g0 -fPIC -fno-sanitize=all -fno-stack-protector -c src/rust/tests/archive_threads.c -o .zig-cache/plain.o
//   zig cc -target $target -O2 -g0 -fPIC -fno-sanitize=all -fno-stack-protector -DWIDE -c src/rust/tests/archive_threads.c -o .zig-cache/wide.o
//   zig ar rcsD src/rust/tests/$target-threads.a .zig-cache/plain.o .zig-cache/wide.o
#ifdef __linux__
#define MODEL(x) __attribute__((tls_model(x)))
#else
#define MODEL(x)
#endif
#ifdef WIDE
#define run threads_wide
// More than an allocator aligns to, and more than 64 KiB from the start of the block.
#define FIRST 0
#define asked wide_asked
#define slot wide_slot
#define own wide_own
#define held wide_held
#define call wide_call
__attribute__((aligned(256))) static __thread char first[70000];
#else
#define run threads
#define FIRST 3
static __thread char first[3] = {3};
#endif
// The compiler asks the loader for the address, takes the distance from a slot, or writes the distance itself.
__thread int asked = 5;
MODEL("initial-exec") __thread long slot = 7;
MODEL("local-exec") __thread short own = 11;
static __thread long zero[2];
// The loader writes these addresses once, and each thread starts with them.
static int numbers[2] = {0, 13};
static int nothing(void) { return 0; }
static int minus(void) { return -13; }
__thread int *held = &numbers[1];
__thread int (*call)(void) = minus;

extern int passed;
extern int pthread_create(void **, const void *, void *(*)(void *), void *);
extern int pthread_join(void *, void **);

__attribute__((noinline)) static int sum(void) {
    return first[0] + first[sizeof first - 1] + asked + (int)slot + own + (int)(zero[0] + zero[1]) + *held + call();
}
__attribute__((noinline)) static void set(int to) {
    first[0] = to;
    first[sizeof first - 1] = to;
    asked = to;
    slot = to;
    own = to;
    zero[0] = to;
    zero[1] = to;
    held = &numbers[0];
    call = nothing;
}
static void *other(void *mine) {
    // A new thread starts with the first values, wherever the one that made it is.
    long bad = sum() != FIRST + 23 || (void *)&asked == mine || (long)&first % (long)__alignof__(first);
    set(2);
    return (void *)(long)(bad || sum() != 14);
}
int run(void) {
    void *thread, *bad;
    if (sum() != FIRST + 23 || (long)&first % (long)__alignof__(first)) return 1;
    set(1);
    if (pthread_create(&thread, 0, other, &asked) || pthread_join(thread, &bad)) return 2;
    if (bad) return 3;
    if (sum() != 7) return 4;
    passed++;
    return 37;
}
#ifdef WIDE
int passed;
#else
// The highest number starts last and stops first. The last word is the process's status.
static int order;
extern void _exit(int);
__attribute__((constructor(202))) static void start_last(void) { order = order * 10 + 2; }
__attribute__((constructor(201))) static void start_first(void) { order = order * 10 + 1; }
__attribute__((destructor(201))) static void stop_last(void) { _exit(order == 123 && passed == 2 ? 37 : 20 + passed); }
__attribute__((destructor(202))) static void stop_first(void) { order = order * 10 + 3; }
#endif
