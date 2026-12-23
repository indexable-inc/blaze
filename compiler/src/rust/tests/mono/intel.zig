//! x86-64 instructions that only some processors have, run on the host against what Zig computes for x86-64.
//! `dev fast` runs these under Rosetta, which has AVX2 and FMA. A host without them skips, and says so.
const std = @import("std");
const builtin = @import("builtin");
const mono = @import("../../mono/mod.zig");
const native = @import("../../../codegen/tests/calling.zig");
const Value = @import("../../names/cfg.zig").Value;

const intel = builtin.cpu.arch == .x86_64 and builtin.os.tag != .windows;
const sysv: std.lang.CallingConvention = .{ .x86_64_sysv = .{} };
const n = 128;

const Feature = enum { fma, avx2 };

fn cpuid(leaf: u32) [2]u32 {
    var b: u32 = undefined;
    var c: u32 = undefined;
    asm volatile ("cpuid"
        : [b] "={ebx}" (b),
          [c] "={ecx}" (c),
        : [l] "{eax}" (leaf),
          [s] "{ecx}" (@as(u32, 0)),
        : .{ .rax = true, .rdx = true });
    return .{ b, c };
}

fn need(comptime feature: Feature) !void {
    if (!intel) return error.SkipZigTest;
    const basic = cpuid(1)[1];
    // The system must keep the wide registers too: OSXSAVE and AVX.
    const wide = basic >> 27 & 1 != 0 and basic >> 28 & 1 != 0;
    if (wide and switch (feature) {
        .fma => basic >> 12 & 1 != 0,
        .avx2 => cpuid(7)[0] >> 5 & 1 != 0,
    }) return;
    std.debug.print("skipped: cpuid names no {t} (under Rosetta, set ROSETTA_ADVERTISE_AVX=1)\n", .{feature});
    return error.SkipZigTest;
}

/// The routines that a program links, with the f16 in a vector register as SysV has it. The Mac's own take an integer.
const halves = struct {
    const Half = native.Passed(f16);
    fn extend(x: Half) callconv(sysv) f32 {
        return native.as(f16, x);
    }
    fn truncate(x: f32) callconv(sysv) Half {
        return native.pass(@as(f16, @floatCast(x)));
    }
};
comptime {
    if (intel) {
        @export(&halves.extend, .{ .name = "blaze_test_extend_half" });
        @export(&halves.truncate, .{ .name = "blaze_test_truncate_half" });
    }
}

const prelude =
    \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
    \\#[rustc_builtin_macro] macro_rules! asm{()=>{}}
    \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U; #[rustc_intrinsic] unsafe fn simd_fsqrt<T>(x:T)->T; #[rustc_intrinsic] const unsafe fn simd_fma<T>(x:T,y:T,z:T)->T;
    \\
;

/// `f` gives the number of lanes that hold what Zig computed.
fn expect(source: []const u8, expected: i32) !void {
    if (!intel) unreachable;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const cfg = [_]Value{.{ .key = "target_arch", .value = "x86_64" }};
    var product: mono.Product = .{ .target = .sysv, .cfg = &cfg };
    errdefer std.debug.print("fault {?s}\n", .{product.fault});
    const whole = try std.mem.concat(a, u8, &.{ @import("../programs.zig").items, prelude, source, "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{f()}" });
    try @import("../../compile.zig").single(a, whole, null, &product);
    for (product.module.extern_syms.items) |*name| {
        if (std.mem.eql(u8, name.*, "__extendhfsf2")) name.* = try a.dupe(u8, "blaze_test_extend_half");
        if (std.mem.eql(u8, name.*, "__truncsfhf2")) name.* = try a.dupe(u8, "blaze_test_truncate_half");
    }
    var code = try native.publishAbi(a, &product.module, .sysv);
    defer code.deinit();
    try std.testing.expectEqual(expected, (try code.getFn(*const fn () callconv(sysv) i32, 0))());
}

/// The bits of `values`, as the elements of an array.
fn bits(a: std.mem.Allocator, comptime Word: type, values: anytype) ![]const u8 {
    var text: std.Io.Writer.Allocating = .init(a);
    for (values) |v| try text.writer.print("{d},", .{@as(Word, @bitCast(v))});
    return text.written();
}

test "rust.code x86-64 fused sums of doubles round once, as Zig's do" {
    try need(.fma);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var prng = std.Random.DefaultPrng.init(64);
    const rng = prng.random();
    var in: [3][n]f64 = undefined;
    var out: [n]f64 = undefined;
    var twice: usize = 0;
    for (0..n) |i| while (true) {
        for (&in) |*v| v[i] = @bitCast(rng.int(u64));
        // Every second sum nearly cancels, so the bits that a rounded product loses are the answer.
        if (i & 1 != 0) {
            in[0][i] = 1 + rng.float(f64);
            in[1][i] = 1 + rng.float(f64);
            in[2][i] = -(in[0][i] * in[1][i]);
        }
        out[i] = @mulAdd(f64, in[0][i], in[1][i], in[2][i]);
        // NaNs keep no one payload.
        if (out[i] != out[i]) continue;
        twice += @intFromBool(in[0][i] * in[1][i] + in[2][i] != out[i]);
        break;
    };
    // Rounding twice must not pass.
    try std.testing.expect(twice > n / 4);
    try expect(try std.fmt.allocPrint(a,
        \\#[repr(simd)] struct S([f64;{0d}]); impl Duplicable for S {{}}
        \\#[target_feature(enable="fma")] unsafe fn g(x:S,y:S,z:S)->S{{unsafe{{simd_fma(x,y,z)}}}}
        \\fn f()->i32{{unsafe{{let x=transmute::<[u64;{0d}],S>([{1s}]); let y=transmute::<[u64;{0d}],S>([{2s}]); let z=transmute::<[u64;{0d}],S>([{3s}]); let w:[u64;{0d}]=[{4s}];
        \\  let v=transmute::<S,[u64;{0d}]>(g(x,y,z)); let mut k=0; let mut i=0; while i<{0d} {{if v[i]==w[i] {{k+=1}} i+=1;}} k}}}}
    , .{ n, try bits(a, u64, in[0]), try bits(a, u64, in[1]), try bits(a, u64, in[2]), try bits(a, u64, out) }), n);
}

test "rust.code x86-64 roots of halves are Zig's" {
    if (!intel) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var prng = std.Random.DefaultPrng.init(16);
    var in: [n]f16 = undefined;
    var out: [n]f16 = undefined;
    // Zero, the least and greatest numbers below and above the normal ones, and infinity; then any.
    const edges = [_]u16{ 0, 0x8000, 1, 0x3ff, 0x400, 0x7bff, 0x7c00, 0x3c00 };
    for (&in, &out, 0..) |*x, *y, i| {
        x.* = @bitCast(if (i < edges.len) edges[i] else prng.random().uintLessThan(u16, 0x7c00));
        y.* = @sqrt(x.*);
    }
    try expect(try std.fmt.allocPrint(a,
        \\#[repr(simd)] struct S([f16;{0d}]); impl Duplicable for S {{}}
        \\fn f()->i32{{unsafe{{let x=transmute::<[u16;{0d}],S>([{1s}]); let w:[u16;{0d}]=[{2s}];
        \\  let v=transmute::<S,[u16;{0d}]>(simd_fsqrt(x)); let mut k=0; let mut i=0; while i<{0d} {{if v[i]==w[i] {{k+=1}} i+=1;}} k}}}}
    , .{ n, try bits(a, u16, in), try bits(a, u16, out) }), n);
}

test "rust.code x86-64 assembly gets and gives all of a ymm register" {
    try need(.avx2);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const V = @Vector(8, u32);
    const x: V = .{ 1, 0x80000000, 3, 0xffffffff, 5, 0x7fffffff, 7, 0xdeadbeef };
    const y: V = .{ 9, 0x80000001, 11, 2, 13, 0x7fffffff, 15, 0x11111111 };
    // The halves change places, so each lane of the answer comes from the other half.
    const sum: [8]u32 = x +% @shuffle(u32, y, undefined, [8]i32{ 4, 5, 6, 7, 0, 1, 2, 3 });
    inline for (.{
        "asm!(\"vperm2i128 {t}, {y}, {y}, 1\", \"vpaddd {x}, {x}, {t}\", x=inout(ymm_reg) v, y=in(ymm_reg) y, t=out(ymm_reg) _);",
        "asm!(\"vperm2i128 ymm9, ymm4, ymm4, 1\", \"vpaddd ymm3, ymm3, ymm9\", inout(\"ymm3\") v, in(\"ymm4\") y, out(\"ymm9\") _);",
    }) |text| try expect(try std.fmt.allocPrint(a,
        \\#[repr(simd)] struct S([u32;8]); impl Duplicable for S {{}}
        \\#[target_feature(enable="avx2")] unsafe fn g(x:S,y:S)->S{{let mut v=x; unsafe{{{s}}} v}}
        \\fn f()->i32{{unsafe{{let w:[u32;8]=[{s}]; let v=transmute::<S,[u32;8]>(g(S([{s}]),S([{s}]))); let mut k=0; let mut i=0; while i<8 {{if v[i]==w[i] {{k+=1}} i+=1;}} k}}}}
    , .{ text, try bits(a, u32, sum), try bits(a, u32, @as([8]u32, x)), try bits(a, u32, @as([8]u32, y)) }), 8);
}
