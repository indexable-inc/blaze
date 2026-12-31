//! Inline assembly from source to native code. Each row has its text for both architectures.
const std = @import("std");
const builtin = @import("builtin");
const mono = @import("../../mono/mod.zig");
const compile = @import("../../compile.zig");
const programs = @import("../programs.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const prelude =
    "#[lang=\"copy\"] trait Duplicable {} #[rustc_builtin_macro] macro_rules! asm{()=>{}} #[rustc_builtin_macro] macro_rules! naked_asm{()=>{}} #[rustc_builtin_macro] macro_rules! global_asm{()=>{}} ";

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
        // Arguments under a condition, the first one too.
        .{
            "fn f()->i32{let r:i32; unsafe{asm!(#[cfg(any())] \"bad {\", \"mov {0:w}, #{1}\", #[cfg(all())] \"add {0:w}, {0:w}, #7\", #[cfg(all())] #[cfg(any())] \"bad\", out(reg) r, #[cfg(any())] in(reg) f(1, 2), const 30);} r}",
            "fn f()->i32{let r:i32; unsafe{asm!(#[cfg(any())] \"bad {\", \"mov {0:e}, {1}\", #[cfg(all())] \"add {0:e}, 7\", #[cfg(all())] #[cfg(any())] \"bad\", out(reg) r, #[cfg(any())] in(reg) f(1, 2), const 30);} r}",
        },
        // Explicit registers, names, comments, two lines, and a memory operand.
        .{
            "fn f()->i32{let a=[7i32,37]; let mut r:i32=0; unsafe{asm!(\"ldr w9, [x1, #4] // load\", \"str w9, [{to}]\", to=in(reg) &raw mut r, in(\"x1\") &raw const a, out(\"x9\") _, options(nostack));} r}",
            "fn f()->i32{let a=[7i32,37]; let mut r:i32=0; unsafe{asm!(\"mov eax, dword ptr [rsi + 4] # load\", \"mov [{to}], eax\", to=in(reg) &raw mut r, in(\"rsi\") &raw const a, out(\"eax\") _, options(nostack));} r}",
        },
        // AT&T syntax, which only one of the two has.
        .{
            "fn f()->i32{let r:i32; unsafe{asm!(\"mov {0:w}, #37\", out(reg) r);} r}",
            "#[unsafe(naked)] extern \"sysv64\" fn n(a:u64)->u64{naked_asm!(\"leaq 1(%rdi,%rdi), %rax\", \"retq\", options(att_syntax))} fn f()->i32{let mut a=[7u64,20]; let p=&raw mut a; let r:u64; unsafe{asm!(\"mov 8({0}), {1}\", \"addq ${2}, {1}\", \"btsq $3, ({0})\", in(reg) p, out(reg) r, const 1+1, options(att_syntax));} (r+n(7)) as i32}",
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
        // Whole vectors.
        .{
            "#[lang=\"drop\"] trait Dispose {} #[repr(simd)] struct V([f32;4]); impl Duplicable for V{} struct Q{a:f32,b:f32,c:f32,d:f32} impl Duplicable for Q{} union B{v:V,q:Q} fn f()->i32{let mut v=V([1.0,2.0,3.0,30.0]); let w:V; unsafe{asm!(\"fadd {1:v}.4s, {0:v}.4s, {0:v}.4s\", in(vreg) v, out(vreg) w); asm!(\"fadd {0:v}.4s, {0:v}.4s, {1:v}.4s\", inout(vreg) v, in(vreg) V([0.0,0.0,0.0,5.0]));} unsafe{B{v:v}.q.d as i32+B{v:w}.q.a as i32}}",
            "#[lang=\"drop\"] trait Dispose {} #[repr(simd)] struct V([f32;4]); impl Duplicable for V{} struct Q{a:f32,b:f32,c:f32,d:f32} impl Duplicable for Q{} union B{v:V,q:Q} fn f()->i32{let mut v=V([1.0,2.0,3.0,30.0]); let w:V; unsafe{asm!(\"movaps {1}, {0}\", \"addps {1}, {0}\", in(xmm_reg) v, out(xmm_reg) w); asm!(\"addps {0}, {1}\", inout(xmm_reg) v, in(xmm_reg) V([0.0,0.0,0.0,5.0]));} unsafe{B{v:v}.q.d as i32+B{v:w}.q.a as i32}}",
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
        // References and the names of functions are passed as pointers.
        .{
            "extern \"C\" fn seven()->u64{7} fn f()->i32{let a=[1i32,20]; let mut m=10i32; let r:&mut i32=&mut m; let x:i32; let p:*const [i32;2]; let s:u64; unsafe{asm!(\"ldr {x:w}, [{a}, #4]\", \"str {x:w}, [{m}]\", a=in(reg) &a, m=in(reg) &mut *r, x=out(reg) x); asm!(\"/*{0}*/\", inout(reg) &a=>p); asm!(\"/*{0}*/\", inout(reg) &a=>_); asm!(\"blr {f}\", f=in(reg) seven, lateout(\"x0\") s, clobber_abi(\"C\"));} *r+unsafe{*(p as *const i32)}+s as i32+9}",
            "extern \"C\" fn seven()->u64{7} fn f()->i32{let a=[1i32,20]; let mut m=10i32; let r:&mut i32=&mut m; let x:i32; let p:*const [i32;2]; let s:u64; unsafe{asm!(\"mov {x:e}, dword ptr [{a} + 4]\", \"mov dword ptr [{m}], {x:e}\", a=in(reg) &a, m=in(reg) &mut *r, x=out(reg) x); asm!(\"/*{0}*/\", inout(reg) &a=>p); asm!(\"/*{0}*/\", inout(reg) &a=>_); asm!(\"call {f}\", f=in(reg) seven, lateout(\"rax\") s, clobber_abi(\"C\"));} *r+unsafe{*(p as *const i32)}+s as i32+9}",
        },
    }, 0..) |row, i| programs.expectSource(here(row[0], row[1]), 37) catch |err| {
        debug.print("row {d}: {t}\n", .{ i, err });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

test "rust.code naked functions and global assembly are their text" {
    const windows = builtin.os.tag == .windows;
    const first = if (windows) .{ "rcx", "ecx" } else .{ "rdi", "edi" };
    const second = if (windows) "rdx" else "rsi";
    var failed: usize = 0;
    inline for (.{
        // Arguments and the result go where the system's C convention puts them. The text takes a constant of the
        // instance.
        .{
            "#[unsafe(naked)] extern \"C\" fn add<const N:u64>(a:u64,b:u64)->u64{naked_asm!(\"add x0, x0, x1\", \"add x0, x0, #{n}\", \"ret\", n=const N)} fn f()->i32{(add::<3>(20,10)+add::<4>(0,0)) as i32}",
            "#[unsafe(naked)] extern \"C\" fn add<const N:u64>(a:u64,b:u64)->u64{naked_asm!(\"lea rax, [" ++
                first[0] ++
                " + " ++
                second ++
                " + {n}]\", \"ret\", n=const N)} fn f()->i32{(add::<3>(20,10)+add::<4>(0,0)) as i32}",
        },
        // Only text knows the convention, so only text calls it.
        .{
            "#[unsafe(naked)] unsafe extern \"custom\" fn odd(){naked_asm!(\"add x9, x9, #7\", \"ret\")} #[unsafe(naked)] extern \"C\" fn go()->i32{naked_asm!(\"mov x10, x30\", \"mov x9, #30\", \"bl {}\", \"mov x0, x9\", \"ret x10\", sym odd)} fn f()->i32{go()}",
            "#[unsafe(naked)] unsafe extern \"custom\" fn odd(){naked_asm!(\"add r11, 7\", \"ret\")} #[unsafe(naked)] extern \"C\" fn go()->i32{naked_asm!(\"mov r11, 30\", \"call {}\", \"mov rax, r11\", \"ret\", sym odd)} fn f()->i32{go()}",
        },
        // A jump to another function, through a pointer, with comments inside a statement and an aligned start.
        .{
            "extern \"C\" fn inc(x:i32)->i32{x+1} #[unsafe(naked)] extern \"C\" fn go(x:i32)->i32{{naked_asm!(\".p2align 4\n .cfi_escape 0x0f, /* expression */ 5\n b {}\", sym inc);}} fn f()->i32{let p:extern \"C\" fn(i32)->i32=go; p(36)}",
            "extern \"C\" fn inc(x:i32)->i32{x+1} #[unsafe(naked)] extern \"C\" fn go(x:i32)->i32{{naked_asm!(\".p2align 4\n .cfi_escape 0x0f, /* expression */ 5\n jmp {}\", sym inc);}} fn f()->i32{let p:extern \"C\" fn(i32)->i32=go; p(36)}",
        },
        // The address of a place that starts another function, which a foreign static names.
        .{
            "global_asm!(\".globl " ++
                us ++
                "go\", \"" ++
                us ++
                "go:\", \"adr x9, 2f\", \"br x9\", \"2:\", \".globl " ++
                us ++
                "mid\", \".alt_entry " ++
                us ++
                "mid\", \"" ++
                us ++
                "mid:\", \"mov w0, #30\", \"ret\"); #[lang=\"drop\"] trait Dispose {} extern \"C\"{fn go()->i32; static mid:[u8;0];} union U{a:*const [u8;0],b:extern \"C\" fn()->i32} fn f()->i32{unsafe{let u=U{a:&raw const mid}; go()+(u.b)()-23}}",
            "global_asm!(\".globl " ++
                us ++
                "go\", \"" ++
                us ++
                "go:\", \"lea rax, [rip + 2f]\", \"jmp rax\", \"2:\", \".globl " ++
                us ++
                "mid\", \".alt_entry " ++
                us ++
                "mid\", \"" ++
                us ++
                "mid:\", \"mov eax, 30\", \"ret\"); #[lang=\"drop\"] trait Dispose {} extern \"C\"{fn go()->i32; static mid:[u8;0];} union U{a:*const [u8;0],b:extern \"C\" fn()->i32} fn f()->i32{unsafe{let u=U{a:&raw const mid}; go()+(u.b)()-23}}",
        },
        // Two functions that call each other's block, one name for a start with another, and a Rust function by its
        // name.
        .{
            "global_asm!(\".text\", \".globl " ++
                us ++
                "one, " ++
                us ++
                "uno\", \".p2align 2\", \"" ++
                us ++
                "one:\", \"" ++
                us ++
                "uno:\", \"add w0, w0, #{}\", \"b " ++
                us ++
                "two\", \".globl " ++
                us ++
                "unused\", \"" ++
                us ++
                "unused:\", \"b " ++
                us ++
                "nowhere\", const 1+1); global_asm!(\".globl " ++
                us ++
                "two\", \"" ++
                us ++
                "two:\", \"cbz w0, 2f\", \"b " ++
                us ++
                "three\", \"2: ret\"); #[unsafe(no_mangle)] extern \"C\" fn three(x:i32)->i32{x*3} extern \"C\"{fn one(x:i32)->i32; fn uno(x:i32)->i32; safe fn two(x:i32)->i32;} fn f()->i32{unsafe{one(10)+uno(-2)+two(0)+1}}",
            "global_asm!(\".text\", \".globl " ++
                us ++
                "one, " ++
                us ++
                "uno\", \".p2align 4, 0x90\", \"" ++
                us ++
                "one:\", \"" ++
                us ++
                "uno:\", \"add " ++
                first[1] ++
                ", {}\", \"jmp " ++
                us ++
                "two\", \".globl " ++
                us ++
                "unused\", \"" ++
                us ++
                "unused:\", \"jmp " ++
                us ++
                "nowhere\", const 1+1); global_asm!(\".globl " ++
                us ++
                "two\", \"" ++
                us ++
                "two:\", \"mov eax, " ++
                first[1] ++
                "\", \"test " ++
                first[1] ++
                ", " ++
                first[1] ++
                "\", \"je 2f\", \"jmp " ++
                us ++
                "three\", \"2: ret\"); #[unsafe(no_mangle)] extern \"C\" fn three(x:i32)->i32{x*3} extern \"C\"{fn one(x:i32)->i32; fn uno(x:i32)->i32; safe fn two(x:i32)->i32;} fn f()->i32{unsafe{one(10)+uno(-2)+two(0)+1}}",
        },
    }, 0..) |row, i| programs.expectSource(here(row[0], row[1]), 37) catch |err| {
        debug.print("row {d}: {t}\n", .{ i, err });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

/// Arguments of every class in registers and on the stack, results in registers and in memory, a pointer,
/// and calls from a function of one convention to one of the other. 37 if every value arrives.
fn named(comptime a: []const u8, comptime b: []const u8) []const u8 {
    return prelude ++
        "#[lang=\"drop\"] trait Dispose {} #[repr(C)] struct Big{a:u64,b:u64,c:u64} #[repr(C)] struct Mix{a:f64,b:u64} " ++
        "extern \"" ++
        a ++
        "\" fn many(a:u8,b:i64,c:f64,d:f32,e:u64,f:i32,g:f64,h:u16,i:u64)->i64{a as i64+b*2+c as i64*4+d as i64*8+e as i64*16+f as i64*32+g as i64*64+h as i64*128+i as i64*256} " ++
        "extern \"" ++
        b ++
        "\" fn big(x:Big,y:u128,z:Mix)->Big{Big{a:x.a+y as u64,b:x.b+(y>>64) as u64,c:x.c+z.a as u64+z.b}} " ++
        "extern \"" ++
        a ++
        "\" fn wide(x:u128,y:Mix)->u128{let b=big(Big{a:1,b:2,c:3},x,y); (b.a as u128)|((b.b as u128)<<64)|((b.c as u128)<<32)} " ++
        "extern \"" ++
        b ++
        "\" fn mix(p:extern \"" ++
        a ++
        "\" fn(u128,Mix)->u128,x:f32)->Mix{let w=p((7u128<<64)|5,Mix{a:4.0,b:6}); Mix{a:x as f64*2.0,b:(w as u64&0xff)+((w>>32) as u64&0xff)+(w>>64) as u64}} " ++
        // 6+13+9 and 3.
        "fn f()->i32{let m=mix(wide,1.5); let n=many(1,-1,1.0,1.0,1,-1,1.0,1,1); if n!=1-2+4+8+16-32+64+128+256 {return 0} m.b as i32+m.a as i32+6}";
}

test "rust.code a function, a pointer and a call follow the convention that they name" {
    const intel = builtin.cpu.arch == .x86_64;
    const Names = []const [2][]const u8;
    const pairs: Names = if (intel)
        &.{
            .{ "C", "cdecl" },       .{ "C", "sysv64" },            .{ "C", "win64" },
            .{ "sysv64", "efiapi" }, .{ "win64", "sysv64-unwind" }, .{ "win64-unwind", "C" },
        }
    else
        &.{ .{ "C", "efiapi" }, .{ "cdecl", "system" }, .{ "efiapi", "cdecl-unwind" } };
    const text: []const []const u8 = if (!intel) &.{} else &.{
        // The fifth argument of Win64 is above 32 bytes that belong to the callee. SysV has six in registers.
        prelude ++
            "#[unsafe(naked)] extern \"win64\" fn w(a:u64,b:u64,c:u64,d:u64,e:u64)->u64{naked_asm!(\"lea rax, [rcx + rdx*2]\", \"lea rax, [rax + r8*4]\", \"lea rax, [rax + r9*8]\", \"sub rax, [rsp + 40]\", \"ret\")} #[unsafe(naked)] extern \"sysv64\" fn s(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64)->u64{naked_asm!(\"lea rax, [rdi + rsi*2]\", \"lea rax, [rax + rdx*4]\", \"lea rax, [rax + rcx*8]\", \"sub rax, r8\", \"sub rax, r9\", \"sub rax, [rsp + 8]\", \"ret\")} fn f()->i32{(w(1,2,3,4,5)+s(1,1,1,1,1,1,8)-12) as i32}",
        // A Win64 function keeps rsi, rdi and all of xmm6 to xmm15 for its caller, though it calls a SysV function that
        // does not.
        prelude ++
            "#[unsafe(naked)] extern \"sysv64\" fn trash()->i32{naked_asm!(\"xor esi, esi\", \"xor edi, edi\", \"xorps xmm6, xmm6\", \"xorps xmm15, xmm15\", \"mov eax, 1\", \"ret\")} extern \"win64\" fn inner()->i32{trash()} #[unsafe(naked)] extern \"sysv64\" fn outer()->i32{naked_asm!(\"sub rsp, 56\", \"mov esi, 7\", \"mov edi, 11\", \"mov [rsp + 40], rsi\", \"movhps xmm6, [rsp + 40]\", \"movq xmm15, rdi\", \"call {}\", \"add eax, esi\", \"add eax, edi\", \"movhps [rsp + 40], xmm6\", \"add eax, [rsp + 40]\", \"movq rcx, xmm15\", \"add eax, ecx\", \"add rsp, 56\", \"ret\", sym inner)} fn f()->i32{outer()}",
        // What a call with unnamed arguments adds: Win64 has a float in both registers, SysV has the number of vector
        // registers in al.
        prelude ++
            "#[lang=\"drop\"] trait Dispose {} union W{f:extern \"win64\" fn(i32,f64)->u64, v:unsafe extern \"win64\" fn(i32,...)->u64} union S{f:extern \"sysv64\" fn(i32,f64)->u64, v:unsafe extern \"sysv64\" fn(i32,...)->u64} #[unsafe(naked)] extern \"win64\" fn w(a:i32,b:f64)->u64{naked_asm!(\"mov rax, rdx\", \"shr rax, 52\", \"ret\")} #[unsafe(naked)] extern \"sysv64\" fn s(a:i32,b:f64)->u64{naked_asm!(\"movzx eax, al\", \"add eax, edi\", \"ret\")} fn f()->i32{unsafe{((W{f:w}.v)(1,2.0f64)-1024) as i32+(S{f:s}.v)(35,2.0f64,3.0f64) as i32}}",
    };
    var failed: usize = 0;
    inline for (pairs) |p| programs.expectSource(comptime named(p[0], p[1]), 37) catch |err| {
        debug.print("{s} and {s}: {t}\n", .{ p[0], p[1], err });
        failed += 1;
    };
    inline for (text, 0..) |source, i| programs.expectSource(source, 37) catch |err| {
        debug.print("row {d}: {t}\n", .{ i, err });
        failed += 1;
    };
    try testing.expectEqual(0, failed);
}

test "rust.code a function that saves fewer registers or lies far away is called as Rust's own" {
    // The pointers have types of their own, and a call through one runs the function that a direct call runs.
    const source = prelude ++ "#[lang=\"drop\"] trait Dispose {} " ++
        "extern \"rust-preserve-none\" fn h(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64)->u64{a+b*2+c*3+d*4+e*5+f*6+g*7} extern \"rust-cold\" fn k(a:i32)->i32{a-1} " ++
        "fn f()->i32{let p:extern \"rust-preserve-none\" fn(u64,u64,u64,u64,u64,u64,u64)->u64=h; let q:extern \"rust-cold\" fn(i32)->i32=k; (p(1,1,1,1,1,1,1)-h(0,0,0,0,0,0,1)) as i32+q(k(18))}";
    try programs.expectSource(source, 37);
}

test "rust.code slices, wrapped words, enums and empty values go to C functions" {
    const wrapped =
        "#[lang=\"drop\"] trait Dispose {} #[repr(transparent)] struct T(u64); unsafe extern \"C\"{fn snprintf(b:*mut u8,n:usize,f:*const u8,...)->i32;}" ++
        "extern \"C\" fn last(a:i32,s:&[u8],b:i32)->i32{match s{[_,_,x]=>a+(*x as i32)*b,_=>0}} fn f()->i32{let mut b=[0u8;32]; let n=unsafe{snprintf(&raw mut b as *mut u8,32,b\"%d.%lld.%c\\0\" as *const [u8;11] as *const u8,7i32,T(1234567890123),'%' as u32 as i32)}; n+last(3,&[1,2,3],5)+match b{[55,46,49,_,_,_,_,_,_,_,_,_,_,_,51,46,37,..]=>2,_=>0}}";
    const empty =
        "#[lang=\"drop\"] trait Dispose {} #[repr(C)] struct E; struct N; extern \"C\" fn g(a:i32,_x:(),_y:E,_z:[u8;0],b:i32,_w:N)->i32{a*4+b} extern \"C\" fn e(a:i32)->E{let _=a; E} fn f()->i32{let p:extern \"C\" fn(i32,(),E,[u8;0],i32,N)->i32=g; p(8,(),e(1),[],3,N)+g(0,(),E,[],2,N)}";
    const enums =
        "#[lang=\"drop\"] trait Dispose {} #[repr(u8)] enum D{A(f64),B(f64)} #[repr(u8)] enum X{A(u8,i32),B(i32,i32)} #[repr(C)] enum Y{A(f64,i32),B(i32)} #[repr(u8)] enum Z{A(u8),B(u8,u8,u8)} enum O{N,S(u8,u64,u64)}" ++
        "extern \"C\" fn d(n:i32,a:D)->D{match a{D::A(x)=>D::B(x),D::B(_)=>D::A(n as f64)}} extern \"C\" fn x(a:X,n:i32)->X{match a{X::A(p,q)=>X::B(q+n,p as i32),X::B(p,_)=>X::A(1,p)}} extern \"C\" fn y(a:Y)->Y{match a{Y::A(_,n)=>Y::B(n),Y::B(n)=>Y::A(0.0,n)}} extern \"C\" fn z(a:Z)->Z{match a{Z::A(n)=>Z::B(0,n,0),Z::B(_,n,_)=>Z::A(n)}} extern \"C\" fn o(a:O)->O{match a{O::N=>O::S(1,2,3),O::S(p,q,r)=>O::S(p,r,q)}}" ++
        "fn f()->i32{let p:extern \"C\" fn(X,i32)->X=x; (match d(9,D::B(0.5)){D::A(v)=>v as i32,D::B(_)=>0})+(match p(X::A(4,5),6){X::B(a,b)=>a+b,X::A(..)=>0})+(match y(Y::A(1.5,7)){Y::B(n)=>n,Y::A(..)=>0})+(match z(Z::A(3)){Z::B(0,n,0)=>n as i32,_=>0})+(match o(O::S(0,0,3)){O::S(0,3,0)=>3,_=>0})}";
    // The C library of Windows exports no snprintf.
    if (builtin.os.tag != .windows) try programs.expectSource(prelude ++ wrapped, 37);
    try programs.expectSource(prelude ++ enums, 37);
    // Windows refuses them: GapCEmptyArgument.
    if (builtin.os.tag != .windows) try programs.expectSource(prelude ++ empty, 37);
}

test "rust.code inline assembly that cannot be encoded is refused by name" {
    inline for (.{
        .{ "fn f()->i32{unsafe{asm!(\"frobnicate x0\");} 1}", "GapAssembly UnknownInstruction: frobnicate x0" },
        .{ "fn f()->i32{unsafe{asm!(\"\", in(\"q99\") 1u64);} 1}", "GapAssembly UnknownRegister" },
        .{ "fn f()->i32{unsafe{asm!(\"nop\", clobber_abi(\"other\"));} 1}", "GapAssembly UnknownAbi" },
        .{
            "global_asm!(\"nop\", \".globl " ++ us ++ "g\", \"" ++ us ++ "g: nop\"); fn f()->i32{1}",
            "GapAssembly FallsIntoLabel: " ++ us ++ "g",
        },
        .{
            "global_asm!(\".section .init_array\"); fn f()->i32{1}",
            "GapAssembly UnknownInstruction: .section .init_array",
        },
        .{
            "global_asm!(\".globl " ++
                us ++
                "g\", \"" ++
                us ++
                "g: ret\"); #[unsafe(no_mangle)] extern \"C\" fn g(){} extern \"C\"{#[link_name=\"g\"] fn h();} fn f()->i32{unsafe{h();} 1}",
            "DuplicateAssemblySymbol g",
        },
        // A name of another image.
        .{
            "#[unsafe(naked)] extern \"C\" fn g(){naked_asm!(\"" ++
                (if (builtin.cpu.arch == .aarch64) "b " else "jmp ") ++
                us ++
                "abort\")} fn f()->i32{g(); 1}",
            "GapExternalAssemblySymbol abort",
        },
    }) |row| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        const lang = mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?];
        const source = try mem.concat(
            a,
            u8,
            &.{ lang, prelude ++ row[0] ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }" },
        );
        try testing.expect(std.meta.isError(compile.singleEdition(a, source, null, &product, .rust2024)));
        try testing.expectEqualStrings(row[1], product.said.fault.?);
    }
}

test "rust.code an intrinsic with two encodings takes the one of the function around it" {
    const lib =
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[repr(simd)] struct V([i32;4]); #[repr(simd)] struct B([u8;16]); impl Duplicable for V{} impl Duplicable for B{} unsafe extern \"llvm-intrinsic\"{#[link_name=\"llvm.x86.avx512.vpdpbusd.128\"] fn dot(_:V,_:B,_:B)->V;} ";
    const vex = [_]u8{ 0xc4, 0xe2, 0x71, 0x50, 0xc2 };
    const wide = [_]u8{ 0x62, 0xf2, 0x75, 0x08, 0x50, 0xc2 };
    inline for (.{
        .{ "#[target_feature(enable=\"avxvnni\")]", &vex, "" },
        .{ "#[inline] #[target_feature(enable=\"avx512vnni,avx512vl\")]", &wide, "" },
        .{ "", &wide, "GapVendorIntrinsic llvm.x86.avx512.vpdpbusd.128 without a processor that has it" },
    }) |row| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{
            .target = .sysv,
            .cfg = &.{ .{ .key = "target_os", .value = "linux" }, .{ .key = "target_arch", .value = "x86_64" } },
        };
        errdefer debug.print("{s}: {?s}\n", .{ row[0], product.said.fault });
        const source = try mem.concat(
            a,
            u8,
            &.{
                mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?],
                lib ++
                    row[0] ++
                    " unsafe fn g(v:V,b:B)->V{unsafe{dot(v,b,b)}} #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{g(V([1,2,3,4]),B([1;16]));} 0}",
            },
        );
        const made = compile.single(a, source, null, &product);
        if (row[2].len != 0) {
            try testing.expectError(error.GapVendorIntrinsic, made);
            try testing.expectEqualStrings(row[2], product.said.fault.?);
            continue;
        }
        try made;
        const found = for (product.module.functions.items) |f| {
            if (f.machine) |m| if (mem.find(u8, m.code, row[1]) != null) break true;
        } else false;
        try testing.expect(found);
    }
}

test "rust.code what a function may use of the processor is what it and its crate name" {
    const lib =
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[rustc_builtin_macro] macro_rules! asm{()=>{}} #[repr(simd)] struct D([f64;8]); impl Duplicable for D{} #[repr(simd)] struct W([i32;8]); impl Duplicable for W{} " ++
        "#[rustc_intrinsic] unsafe fn simd_fma<T>(x:T,y:T,z:T)->T; ";
    const fuse = " unsafe fn g(){unsafe{let x=D([1.5;8]); simd_fma(x,x,x);}} ";
    const load =
        " unsafe fn g(){let w:W; let from=W([1;8]); unsafe{asm!(\"vmovdqu ymm3, [rax]\", out(\"ymm3\") w, in(\"rax\") &raw const from);}} ";
    const add = [_]u8{ 0xc4, 0xe2, 0xf1, 0xa8, 0xc3 };
    const move = [_]u8{ 0xc5, 0xfe, 0x6f, 0x18 };
    const fma: @import("../../names/cfg.zig").Value = .{ .key = "target_feature", .value = "fma" };
    inline for (.{
        .{ "#[target_feature(enable=\"avx512dq\")]", fuse, false, &add, null },
        .{ "", fuse, true, &add, null },
        .{ "#[target_feature(enable=\"avx2\")]", fuse, false, &add, error.GapVectorFused },
        .{ "#[target_feature(enable=\"avx2\")]", load, false, &move, null },
        .{ "", load, false, &move, error.AssemblyTargetFeature },
    }, 0..) |row, i| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const linux = [_]@import("../../names/cfg.zig").Value{
            .{ .key = "target_os", .value = "linux" },
            .{ .key = "target_arch", .value = "x86_64" },
            fma,
        };
        var product: mono.Product = .{ .target = .sysv, .cfg = linux[0..if (row[2]) 3 else 2] };
        errdefer debug.print("row {d}: {?s}\n", .{ i, product.said.fault });
        const source = try mem.concat(
            a,
            u8,
            &.{
                mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?],
                lib ++ row[0] ++ row[1] ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{g()} 0}",
            },
        );
        const made = compile.single(a, source, null, &product);
        if (@as(?anyerror, row[4])) |err| {
            try testing.expectError(err, made);
            continue;
        }
        try made;
        const image = try @import("../../../codegen/x86_64.zig").compileModule(a, &product.module, .native);
        try testing.expect(mem.find(u8, image.bytes.items, row[3]) != null);
    }
}

test "rust.code an instruction of the ARM processor stays one operation in the body that asks for it" {
    const ssa = @import("../../../ir/ssa/mod.zig");
    const Value = @import("../../names/cfg.zig").Value;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{
        .target = .apple_arm64,
        .cfg = &[_]Value{ .{ .key = "target_os", .value = "macos" }, .{ .key = "target_arch", .value = "aarch64" } },
    };
    errdefer debug.print("fault {?s}\n", .{product.said.fault});
    // The round is a function of its own, so its body reaches `g` as a block that then joins the one around it.
    const source = try mem.concat(a, u8, &.{
        mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?],
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[repr(simd)] struct V([i32;4]); impl Duplicable for V{}
        \\unsafe extern "llvm-intrinsic"{#[link_name="llvm.aarch64.crypto.sha256h"] fn first(_:V,_:V,_:V)->V; #[link_name="llvm.aarch64.crypto.sha256h2"] fn second(_:V,_:V,_:V)->V;}
        \\#[inline] #[target_feature(enable="sha2")] unsafe fn round(p:V,q:V,k:V)->V{unsafe{first(second(q,p,k),q,k)}}
        \\#[inline(never)] #[target_feature(enable="sha2")] unsafe fn g(p:V,q:V,k:V)->V{unsafe{round(round(p,q,k),q,k)}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{unsafe{g(V([1,2,3,4]),V([5,6,7,8]),V([9,10,11,12]));} 0}
    });
    try compile.single(a, source, null, &product);
    const m = &product.module;
    _ = try @import("../../../ir/opt.zig").optimizeModule(a, m);
    var most: usize = 0;
    for (m.functions.items) |*f| {
        if (f.machine != null) continue;
        try ssa.validateFunc(a, f, m);
        const ops = f.insts.items(.op);
        const n = mem.countScalar(ssa.Op, ops, .encoded);
        most = @max(most, n);
        if (n != 0) try testing.expectEqual(0, mem.countScalar(ssa.Op, ops, .call));
    }
    try testing.expectEqual(4, most);
}

test "rust.code an instruction of the x86-64 processor stays one operation in the body that asks for it" {
    const ssa = @import("../../../ir/ssa/mod.zig");
    const Value = @import("../../names/cfg.zig").Value;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{
        .target = .sysv,
        .cfg = &[_]Value{ .{ .key = "target_os", .value = "linux" }, .{ .key = "target_arch", .value = "x86_64" } },
    };
    errdefer debug.print("fault {?s}\n", .{product.said.fault});
    const source = try mem.concat(a, u8, &.{
        mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?],
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[repr(simd)] struct V([i32;4]); impl Duplicable for V{}
        \\unsafe extern "llvm-intrinsic"{
        \\  #[link_name="llvm.x86.sha256rnds2"] fn rnds2(_:V,_:V,_:V)->V;
        \\  #[link_name="llvm.x86.sha256msg1"] fn msg1(_:V,_:V)->V;
        \\  #[link_name="llvm.x86.sha256msg2"] fn msg2(_:V,_:V)->V;
        \\  #[link_name="llvm.x86.ssse3.pshuf.b.128"] fn pshufb(_:V,_:V)->V;
        \\}
        \\#[inline] #[target_feature(enable="sha,ssse3")] unsafe fn step(a:V,b:V,w:V)->V{unsafe{let m=msg2(msg1(a,w),b); rnds2(pshufb(a,w),b,m)}}
        \\#[inline(never)] #[target_feature(enable="sha,ssse3")] unsafe fn g(a:V,b:V,w:V)->V{unsafe{step(a,b,w)}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{unsafe{g(V([1,2,3,4]),V([5,6,7,8]),V([9,10,11,12]));} 0}
    });
    try compile.single(a, source, null, &product);
    const m = &product.module;
    _ = try @import("../../../ir/opt.zig").optimizeModule(a, m);
    var most: usize = 0;
    for (m.functions.items) |*f| {
        if (f.machine != null) continue;
        try ssa.validateFunc(a, f, m);
        const ops = f.insts.items(.op);
        const n = mem.countScalar(ssa.Op, ops, .encoded);
        most = @max(most, n);
        if (n != 0) try testing.expectEqual(0, mem.countScalar(ssa.Op, ops, .call));
    }
    try testing.expectEqual(4, most);

    // MXCSR-dependent fallback x86-64 intrinsics stay outlined calls with conservative `.unknown` effects.
    var fallback: mono.Product = .{
        .target = .sysv,
        .cfg = &[_]Value{ .{ .key = "target_os", .value = "linux" }, .{ .key = "target_arch", .value = "x86_64" } },
    };
    const fp_source = try mem.concat(a, u8, &.{
        mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?],
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[repr(simd)] struct F([f32;4]); #[repr(simd)] struct I([i32;4]); impl Duplicable for F{} impl Duplicable for I{}
        \\unsafe extern "llvm-intrinsic"{#[link_name="llvm.x86.sse2.cvtps2dq"] fn cvt(_:F)->I;}
        \\#[inline(never)] unsafe fn g(x:F)->I{unsafe{cvt(x)}}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32{unsafe{g(F([1.5,2.5,3.5,4.5]));} 0}
    });
    try compile.single(a, fp_source, null, &fallback);
    var saw_fallback = false;
    for (fallback.module.functions.items) |*f| {
        if (f.machine) |mach| {
            if (mach.vendor) {
                try testing.expect(mach.touches == .unknown);
                try testing.expectEqual(@as(?ssa.Machine.One, null), mach.one);
                saw_fallback = true;
            }
        }
    }
    try testing.expect(saw_fallback);
}

test "rust.code an instruction of the ARM processor on a float keeps its types" {
    const ssa = @import("../../../ir/ssa/mod.zig");
    const Value = @import("../../names/cfg.zig").Value;
    inline for (.{ .{ "f32", "llvm.aarch64.neon.frecpe.f32" }, .{ "f64", "llvm.aarch64.neon.frecpe.f64" } }) |row| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{
            .target = .apple_arm64,
            .cfg = &[_]Value{
                .{ .key = "target_os", .value = "macos" },
                .{ .key = "target_arch", .value = "aarch64" },
            },
        };
        errdefer debug.print("fault {?s}\n", .{product.said.fault});
        const source = try mem.concat(a, u8, &.{
            mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?],
            "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} unsafe extern \"llvm-intrinsic\"{#[link_name=\"" ++ row[1] ++ "\"] fn guess(_:" ++ row[0] ++ ")->" ++ row[0] ++ ";} " ++
                "#[inline(never)] unsafe fn g(x:" ++ row[0] ++ ")->" ++ row[0] ++ "{unsafe{guess(x)}} #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{g(3.25);} 0}",
        });
        try compile.single(a, source, null, &product);
        const m = &product.module;
        for (m.functions.items) |*f| if (f.machine == null) try ssa.validateFunc(a, f, m);
        _ = try @import("../../../ir/opt.zig").optimizeModule(a, m);
        for (m.functions.items) |*f| {
            if (f.machine != null) continue;
            errdefer {
                for (f.insts.items(.op), f.insts.items(.ty), f.insts.items(
                    .lhs,
                ), f.insts.items(.rhs), f.insts.items(.aux), 0..) |op, t, l, r, x, i| {
                    debug.print("{d} {t} {t} {d} {d} {x}\n", .{ i, op, t, l, r, x });
                }
            }
            try ssa.validateFunc(a, f, m);
        }
    }
}
