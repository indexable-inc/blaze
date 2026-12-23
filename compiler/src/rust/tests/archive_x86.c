// From compiler/ for each target x86_64-linux-gnu and x86_64-windows-gnu:
//   zig cc -target $target -O0 -g0 -Xclang -object-file-name=answer.obj -fno-emulated-tls -fcommon -fno-sanitize=all -fno-stack-protector -c src/rust/tests/archive_x86.c -o .zig-cache/answer.o
//   zig cc -target $target -x c++ -Xclang -mrelocation-model -Xclang static -O2 -g0 -Xclang -object-file-name=value.obj -fno-sanitize=all -fno-stack-protector -c src/rust/tests/archive_x86.c -o .zig-cache/value.o
//   zig ar rcsD src/rust/tests/$target.a .zig-cache/answer.o .zig-cache/value.o
#ifdef __cplusplus
extern "C" {
int value(void) { return 41; }
int marker = 0x64235abd;
#ifndef _WIN32
extern __thread int local;
int get_initial(void) { return local; }
__thread int own = 7;
int get_fixed(void) { return own; }
#endif
}
#else
extern int value(void);
extern int marker;
int shared;
int answer(void) { return value() + 1; }
static void start(void) { shared = marker; }
#ifdef _WIN32
__attribute__((section(".CRT$XCU"),used)) static void (*init)(void) = start;
__thread int local = 5;
#else
__attribute__((section(".init_array"),used)) static void (*init)(void) = start;
__thread int local = 5;
#endif
int get_local(void) { return local; }

// A fixed sequence independent of instruction selection. Each label names
// another member, so the assembler leaves all the fields for the linker.
__asm__(".text\n"
        ".long 0x174fe23b\n"
#ifdef _WIN32
        ".quad marker+2\n"
        ".rva marker+3\n"
        ".secrel32 marker\n"
        ".secidx marker\n"
        ".rept 6\n.long marker - . - 4\n.endr\n"
#else
        ".long marker - . + 1\n"
        "call value\n"
        ".long marker+2\n"
        "movq $marker+3, %rax\n"
        ".quad marker+4\n"
        ".quad marker - . + 5\n"
        ".long marker@GOTPCREL\n"
        "call *value@GOTPCREL(%rip)\n"
        "mov marker@GOTPCREL(%rip), %rax\n"
#endif
        ".data\n.quad value\n");
#endif

// Both members contribute the same COMDAT. Only one copy belongs in the image.
#ifdef _WIN32
__asm__(".section .rdata$once,\"dr\",discard,once\n"
#else
__asm__(".section .rodata.once,\"aG\",@progbits,once,comdat\n"
#endif
        ".globl once\nonce: .long 0x74ed9512\n");
