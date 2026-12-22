// What a build script compiles, for the test "rust.code a program links what it needs of an archive". PART picks the
// member. From this directory, to make archive.a again:
//   for p in 1 2 3; do zig cc -target aarch64-macos -O1 -g0 -fcommon -DPART=$p -c archive.c -o part$p.o; done
//   zig ar rcsD archive.a part1.o part2.o part3.o
// archive_linux.a has the parts 1 to 4 with -target aarch64-linux-gnu -fno-sanitize=all.
#if PART == 1
#include <stdlib.h>
extern int from_rust(int);         // the program has it
extern int second(int);            // another member has it
extern int shared[4];              // a common symbol of both members
extern int counter;                // another member's data
extern char **environ;             // the system has it, reached through a slot
__attribute__((weak)) int chosen(void) { return 1000; }
static int one(int x) { return x + 1; }
static int two(int x) { return x * 2; }
// `volatile` keeps the addresses in memory.
static int (*volatile table[])(int) = {one, two, from_rust, abs};
static const char *const volatile names[] = {"zero", "one", "two"};
static int zeros[100];
int shared[4];
int first(int x) {
    zeros[x] = 5;
    shared[1] = 3;
    counter += 1;
    int n = 0;
    for (int i = 0; i < 4; i++) n = n * 10 + table[i](i - 3);
    switch (x) {
    case 0: n += second(7); break;
    case 1: n += names[2][1]; break;
    case 2: n += chosen(); break;
    case 3: n += zeros[3] + zeros[4]; break;
    case 4: n += counter; break;
    case 5: n += environ != 0; break;
    default: n = -1;
    }
    return n;
}
#elif PART == 2
int shared[4];
int counter = 30;
extern char __dso_handle;          // whoever links makes it
// The loader calls it before main. Without its call, or with other arguments, the sum is wrong.
__attribute__((constructor)) static void begin(int argc, char **argv, char **environment) {
    void *volatile own = &__dso_handle;
    if (argc == 1 && argv[0] && !argv[1] && environment == argv + 2 && own) counter += 10;
}
int chosen(void) { return 2000; }
int second(int x) { return x * shared[1]; }
#elif PART == 4
// Linux puts it into a section of its own, which a linker sorts by its number.
extern volatile int late;
volatile int late = 1;    // or clang does its work and drops it
__attribute__((constructor(200))) static void begin(void) { late = 2; }
#else
// Nothing asks for this member, so nobody misses what it needs.
extern int nowhere(void);
int unused(void) { return nowhere(); }
#endif
