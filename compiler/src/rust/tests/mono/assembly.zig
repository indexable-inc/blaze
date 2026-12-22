//! Inline assembly from source to native code. Each row has its text for both architectures.
const std = @import("std");
const builtin = @import("builtin");
const mono = @import("../../mono/mod.zig");
const compile = @import("../../compile.zig");
const programs = @import("../programs.zig");

const prelude = "#[lang=\"copy\"] trait Duplicable {} #[rustc_builtin_macro] macro_rules! asm{()=>{}} #[rustc_builtin_macro] macro_rules! naked_asm{()=>{}} #[rustc_builtin_macro] macro_rules! global_asm{()=>{}} ";

/// What the platform puts before the name of a function.
const us = if (builtin.os.tag.isDarwin()) "_" else "";

fn here(comptime arm: []const u8, comptime x86: []const u8) []const u8 {
    return prelude ++ switch (builtin.cpu.arch) {
        .aarch64 => arm,
        .x86_64 => x86,
        else => @compileError("no assembler"),
    };
}

test "rust.code inline assembly runs with every kind of operand" {
    var failed: usize = 0;
    inline for (.{
        // out, in, const with an expression, and a modifier.
        .{
            "fn f()->i32{let x:i32=30; let r:i32; unsafe{asm!(\"add {0:w}, {1:w}, #{2}\", out(reg) r, in(reg) x, const 3+4);} r}",
            "fn f()->i32{let x:i32=30; let r:i32; unsafe{asm!(\"lea {0:e}, [{1:r} + {2}]\", out(reg) r, in(reg) x, const 3+4);} r}",
        },
        // inout, and inlateout into another place.
        .{
            "fn f()->i32{let mut x:u64=30; let y:u64; unsafe{asm!(\"add {0}, {0}, #2\", inout(reg) x); asm!(\"add {0}, {0}, {1}\", inlateout(reg) x=>y, in(reg) 5u64);} y as i32}",
            "fn f()->i32{let mut x:u64=30; let y:u64; unsafe{asm!(\"add {0}, 2\", inout(reg) x); asm!(\"add {0}, {1}\", inlateout(reg) x=>y, in(reg) 5u64);} y as i32}",
        },
        // Explicit registers, names, comments, two lines, and a memory operand.
        .{
            "fn f()->i32{let a=[7i32,37]; let mut r:i32=0; unsafe{asm!(\"ldr w9, [x1, #4] // load\", \"str w9, [{to}]\", to=in(reg) &raw mut r, in(\"x1\") &raw const a, out(\"x9\") _, options(nostack));} r}",
            "fn f()->i32{let a=[7i32,37]; let mut r:i32=0; unsafe{asm!(\"mov eax, dword ptr [rsi + 4] # load\", \"mov [{to}], eax\", to=in(reg) &raw mut r, in(\"rsi\") &raw const a, out(\"eax\") _, options(nostack));} r}",
        },
        // Many inputs take every register that the caller keeps too, and its values survive.
        .{
            "fn g(a:u64)->u64{let r:u64; unsafe{asm!(\"add {o}, {a}, {b}\", \"add {o}, {o}, {c}\", \"add {o}, {o}, {d}\", \"mov x20, #0\", \"mov x21, #0\", \"mov x28, #0\", a=in(reg) a, b=in(reg) 1u64, c=in(reg) 2u64, d=in(reg) 3u64, o=out(reg) r, out(\"x20\") _, out(\"x21\") _, out(\"x28\") _);} r} fn f()->i32{let mut s=0; let mut i=0; while i<4 {s+=g(i)+i; i+=1;} s as i32+1}",
            "fn g(a:u64)->u64{let r:u64; unsafe{asm!(\"lea {o}, [{a}+{b}]\", \"add {o}, {c}\", \"add {o}, {d}\", \"xor r12, r12\", \"xor r13, r13\", \"xor r15, r15\", a=in(reg) a, b=in(reg) 1u64, c=in(reg) 2u64, d=in(reg) 3u64, o=out(reg) r, out(\"r12\") _, out(\"r13\") _, out(\"r15\") _);} r} fn f()->i32{let mut s=0; let mut i=0; while i<4 {s+=g(i)+i; i+=1;} s as i32+1}",
        },
        // Floats in vector registers, and bytes.
        .{
            "fn f()->i32{let r:f64; let b:u8; unsafe{asm!(\"fadd {0:d}, {1:d}, {2:d}\", out(vreg) r, in(vreg) 30.5f64, in(vreg) 4.5f64); asm!(\"mov {0:w}, #2\", out(reg) b);} r as i32+b as i32}",
            "fn f()->i32{let r:f64; let b:u8; unsafe{asm!(\"movapd {0}, {1}\", \"addsd {0}, {2}\", out(xmm_reg) r, in(xmm_reg) 30.5f64, in(xmm_reg) 4.5f64); asm!(\"mov {0}, 2\", out(reg_byte) b);} r as i32+b as i32}",
        },
        // A loop with local labels.
        .{
            "fn f()->i32{let mut n:u64=37; let mut s:u64=0; unsafe{asm!(\"2:\", \"add {s}, {s}, #1\", \"subs {n}, {n}, #1\", \"b.ne 2b\", n=inout(reg) n, s=inout(reg) s);} (s+n) as i32}",
            "fn f()->i32{let mut n:u64=37; let mut s:u64=0; unsafe{asm!(\"2:\", \"add {s}, 1\", \"dec {n}\", \"jne 2b\", n=inout(reg) n, s=inout(reg) s);} (s+n) as i32}",
        },
        // A call of a function whose convention clobbers registers.
        .{
            "extern \"C\" fn add(a:u64,b:u64)->u64{a+b} fn f()->i32{let r:u64; unsafe{asm!(\"bl {f}\", f=sym add, inlateout(\"x0\") 30u64=>r, in(\"x1\") 7u64, clobber_abi(\"C\"));} r as i32}",
            // The first two argument registers of C, and on Windows the space that a caller leaves for them.
            if (builtin.os.tag == .windows)
                "extern \"sysv64\" fn unused(){} extern \"C\" fn add(a:u64,b:u64)->u64{a+b} fn f()->i32{let r:u64; unsafe{asm!(\"sub rsp, 32; call {f}; add rsp, 32\", f=sym add, in(\"rcx\") 30u64, in(\"rdx\") 7u64, lateout(\"rax\") r, clobber_abi(\"C\"));} r as i32}"
            else
                "extern \"sysv64\" fn unused(){} extern \"C\" fn add(a:u64,b:u64)->u64{a+b} fn f()->i32{let r:u64; unsafe{asm!(\"call {f}\", f=sym add, in(\"rdi\") 30u64, in(\"rsi\") 7u64, lateout(\"rax\") r, clobber_abi(\"C\"));} r as i32}",
        },
        // The address of a constant static and of one that changes.
        .{
            "static K:i32=30; static mut M:i32=1; fn f()->i32{let r:i32; let p:*const i32; unsafe{M=7; asm!(\"adrp {p}, {k}\", \"add {p}, {p}, :lo12:{k}\", \"ldr {r:w}, [{p}]\", p=out(reg) _, r=out(reg) r, k=sym K); asm!(\"adrp {p}, {k}\", \"add {p}, {p}, :lo12:{k}\", p=out(reg) p, k=sym M); r+*p}}",
            "static K:i32=30; static mut M:i32=1; fn f()->i32{let r:i32; let p:*const i32; unsafe{M=7; asm!(\"mov {r:e}, [rip + {k}]\", r=out(reg) r, k=sym K); asm!(\"lea {p}, [rip + {k}]\", p=out(reg) p, k=sym M); r+*p}}",
        },
        // Leaving at a label, and after the last instruction.
        .{
            "fn g(x:u64)->i32{unsafe{asm!(\"cbz {0}, {1}\", \"cmp {0}, #1\", \"b.eq {2}\", in(reg) x, label{return 30}, label{return 5});} 2} fn f()->i32{g(0)+g(1)+g(2)}",
            "fn g(x:u64)->i32{unsafe{asm!(\"test {0}, {0}\", \"je {1}\", \"cmp {0}, 1\", \"je {2}\", in(reg) x, label{return 30}, label{return 5});} 2} fn f()->i32{g(0)+g(1)+g(2)}",
        },
        // A block that never comes back except at its label.
        .{
            "fn f()->i32{let mut r=1; unsafe{asm!(\"b {0}\", label{r=37;}, options(noreturn));} r}",
            "fn f()->i32{let mut r=1; unsafe{asm!(\"jmp {0}\", label{r=37;}, options(noreturn));} r}",
        },
        // The constant belongs to the instance.
        .{
            "const K:i32=2; fn g<const N:i32>()->i32{let r:i32; unsafe{asm!(\"mov {0:w}, #{1}+{2}-{3}\", out(reg) r, const N, const K, const {N-N+2});} r} fn f()->i32{g::<40>()+g::<-3>()}",
            "const K:i32=2; fn g<const N:i32>()->i32{let r:i32; unsafe{asm!(\"mov {0:e}, {1}+{2}-{3}\", out(reg) r, const N, const K, const {N-N+2});} r} fn f()->i32{g::<40>()+g::<-3>()}",
        },
    }, 0..) |row, i| programs.expectSource(here(row[0], row[1]), 37) catch |err| {
        std.debug.print("row {d}: {t}\n", .{ i, err });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}

test "rust.code naked functions and global assembly are their text" {
    const windows = builtin.os.tag == .windows;
    const first = if (windows) .{ "rcx", "ecx" } else .{ "rdi", "edi" };
    const second = if (windows) "rdx" else "rsi";
    var failed: usize = 0;
    inline for (.{
        // Arguments and the result go where the system's C convention puts them. The text takes a constant of the instance.
        .{
            "#[unsafe(naked)] extern \"C\" fn add<const N:u64>(a:u64,b:u64)->u64{naked_asm!(\"add x0, x0, x1\", \"add x0, x0, #{n}\", \"ret\", n=const N)} fn f()->i32{(add::<3>(20,10)+add::<4>(0,0)) as i32}",
            "#[unsafe(naked)] extern \"C\" fn add<const N:u64>(a:u64,b:u64)->u64{naked_asm!(\"lea rax, [" ++ first[0] ++ " + " ++ second ++ " + {n}]\", \"ret\", n=const N)} fn f()->i32{(add::<3>(20,10)+add::<4>(0,0)) as i32}",
        },
        // A jump to another function, through a pointer, with comments inside a statement and an aligned start.
        .{
            "extern \"C\" fn inc(x:i32)->i32{x+1} #[unsafe(naked)] extern \"C\" fn go(x:i32)->i32{{naked_asm!(\".p2align 4\n .cfi_escape 0x0f, /* expression */ 5\n b {}\", sym inc);}} fn f()->i32{let p:extern \"C\" fn(i32)->i32=go; p(36)}",
            "extern \"C\" fn inc(x:i32)->i32{x+1} #[unsafe(naked)] extern \"C\" fn go(x:i32)->i32{{naked_asm!(\".p2align 4\n .cfi_escape 0x0f, /* expression */ 5\n jmp {}\", sym inc);}} fn f()->i32{let p:extern \"C\" fn(i32)->i32=go; p(36)}",
        },
        // Two functions that call each other's block, one name for a start with another, and a Rust function by its name.
        .{
            "global_asm!(\".text\", \".globl " ++ us ++ "one, " ++ us ++ "uno\", \".p2align 2\", \"" ++ us ++ "one:\", \"" ++ us ++ "uno:\", \"add w0, w0, #{}\", \"b " ++ us ++ "two\", \".globl " ++ us ++ "unused\", \"" ++ us ++ "unused:\", \"b " ++ us ++ "nowhere\", const 1+1); global_asm!(\".globl " ++ us ++ "two\", \"" ++ us ++ "two:\", \"cbz w0, 2f\", \"b " ++ us ++ "three\", \"2: ret\"); #[unsafe(no_mangle)] extern \"C\" fn three(x:i32)->i32{x*3} extern \"C\"{fn one(x:i32)->i32; fn uno(x:i32)->i32; safe fn two(x:i32)->i32;} fn f()->i32{unsafe{one(10)+uno(-2)+two(0)+1}}",
            "global_asm!(\".text\", \".globl " ++ us ++ "one, " ++ us ++ "uno\", \".p2align 4, 0x90\", \"" ++ us ++ "one:\", \"" ++ us ++ "uno:\", \"add " ++ first[1] ++ ", {}\", \"jmp " ++ us ++ "two\", \".globl " ++ us ++ "unused\", \"" ++ us ++ "unused:\", \"jmp " ++ us ++ "nowhere\", const 1+1); global_asm!(\".globl " ++ us ++ "two\", \"" ++ us ++ "two:\", \"mov eax, " ++ first[1] ++ "\", \"test " ++ first[1] ++ ", " ++ first[1] ++ "\", \"je 2f\", \"jmp " ++ us ++ "three\", \"2: ret\"); #[unsafe(no_mangle)] extern \"C\" fn three(x:i32)->i32{x*3} extern \"C\"{fn one(x:i32)->i32; fn uno(x:i32)->i32; safe fn two(x:i32)->i32;} fn f()->i32{unsafe{one(10)+uno(-2)+two(0)+1}}",
        },
    }, 0..) |row, i| programs.expectSource(here(row[0], row[1]), 37) catch |err| {
        std.debug.print("row {d}: {t}\n", .{ i, err });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}

test "rust.code inline assembly that cannot be encoded is refused by name" {
    inline for (.{
        .{ "fn f()->i32{unsafe{asm!(\"frobnicate x0\");} 1}", "GapAssembly UnknownInstruction: frobnicate x0" },
        .{ "fn f()->i32{unsafe{asm!(\"\", in(\"q99\") 1u64);} 1}", "GapAssembly UnknownRegister" },
        .{ "fn f()->i32{unsafe{asm!(\"nop\", clobber_abi(\"other\"));} 1}", "GapAssembly UnknownAbi" },
        .{ "global_asm!(\"nop\", \".globl " ++ us ++ "g\", \"" ++ us ++ "g: nop\"); fn f()->i32{1}", "GapAssembly FallsIntoLabel: " ++ us ++ "g" },
        .{ "global_asm!(\".section .init_array\"); fn f()->i32{1}", "GapAssembly UnknownInstruction: .section .init_array" },
        .{ "global_asm!(\".globl " ++ us ++ "g\", \"" ++ us ++ "g: ret\"); #[unsafe(no_mangle)] extern \"C\" fn g(){} extern \"C\"{#[link_name=\"g\"] fn h();} fn f()->i32{unsafe{h();} 1}", "DuplicateAssemblySymbol g" },
        // A name of another image.
        .{ "#[unsafe(naked)] extern \"C\" fn g(){naked_asm!(\"" ++ (if (builtin.cpu.arch == .aarch64) "b " else "jmp ") ++ us ++ "abort\")} fn f()->i32{g(); 1}", "GapExternalAssemblySymbol abort" },
    }) |row| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        const lang = mono.fixture[0..std.mem.find(u8, mono.fixture, "fn leaf").?];
        const source = try std.mem.concat(a, u8, &.{ lang, prelude ++ row[0] ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }" });
        try std.testing.expect(std.meta.isError(compile.singleEdition(a, source, null, &product, .rust2024)));
        try std.testing.expectEqualStrings(row[1], product.fault.?);
    }
}
