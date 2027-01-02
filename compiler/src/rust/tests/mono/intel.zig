//! x86-64 instructions that only some processors have, run on the host against what Zig computes for x86-64.
//! `dev fast` runs these under Rosetta, which has AVX2 and FMA. A host without them skips, and says so.
const std = @import("std");
const builtin = @import("builtin");
const mono = @import("../../mono/mod.zig");
const native = @import("../../../codegen/tests/calling.zig");
const Value = @import("../../names/cfg.zig").Value;
const fmt = std.fmt;
const heap = std.heap;
const testing = std.testing;
const mem = std.mem;

const intel = builtin.cpu.arch == .x86_64 and builtin.os.tag != .windows;
const sysv: std.lang.CallingConvention = .{ .x86_64_sysv = .{} };
const n = 128;

fn need(comptime feature: std.Target.x86.Feature) !void {
    if (!intel) return error.SkipZigTest;
    // Zig checks XCR0 as well as CPUID before any generated code can use a YMM register.
    const host = try std.zig.system.resolveTargetQuery(testing.io, .{ .cpu_model = .native, .os_tag = builtin.os.tag });
    if (host.cpu.has(.x86, feature)) return;
    std.debug.print("skipped: host lacks {t} (under Rosetta, set ROSETTA_ADVERTISE_AVX=1)\n", .{feature});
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

fn compile(a: mem.Allocator, source: []const u8, product: *mono.Product) !void {
    product.* = .{ .target = .sysv, .cfg = &.{.{ .key = "target_arch", .value = "x86_64" }} };
    errdefer std.debug.print("fault {?s}\n", .{product.said.fault});
    const whole = try mem.concat(
        a,
        u8,
        &.{
            @import("../programs.zig").items,
            prelude,
            source,
            "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{f()}",
        },
    );
    try @import("../../compile.zig").single(a, whole, null, product);
}

fn expect(source: []const u8, expected: i32) !void {
    if (!intel) unreachable;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = undefined;
    try compile(a, source, &product);
    for (product.module.extern_syms.items) |*name| {
        if (mem.eql(u8, name.*, "__extendhfsf2")) name.* = try a.dupe(u8, "blaze_test_extend_half");
        if (mem.eql(u8, name.*, "__truncsfhf2")) name.* = try a.dupe(u8, "blaze_test_truncate_half");
    }
    var code = try native.publishAbi(a, &product.module, .sysv);
    defer code.deinit();
    try testing.expectEqual(expected, (try code.getFn(*const fn () callconv(sysv) i32, 0))());
}

/// The bits of `values`, as the elements of an array.
fn bits(a: mem.Allocator, comptime Word: type, values: anytype) ![]const u8 {
    var text: std.Io.Writer.Allocating = .init(a);
    for (values) |v| try text.writer.print("{d},", .{@as(Word, @bitCast(v))});
    return text.written();
}

test "rust.code x86-64 fused sums of doubles round once, as Zig's do" {
    try need(.fma);
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var prng = std.Random.DefaultPrng.init(64);
    const rng = prng.random();
    var in: [3][n]f64 = undefined;
    var out: [n]f64 = undefined;
    var twice: usize = 0;
    for (0..n) |i| {
        while (true) {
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
        }
    }
    // Rounding twice must not pass.
    try testing.expect(twice > n / 4);
    try expect(try fmt.allocPrint(a,
        \\#[repr(simd)] struct S([f64;{0d}]); impl Duplicable for S {{}}
        \\#[target_feature(enable="fma")] unsafe fn g(x:S,y:S,z:S)->S{{unsafe{{simd_fma(x,y,z)}}}}
        \\fn f()->i32{{unsafe{{let x=transmute::<[u64;{0d}],S>([{1s}]); let y=transmute::<[u64;{0d}],S>([{2s}]); let z=transmute::<[u64;{0d}],S>([{3s}]); let w:[u64;{0d}]=[{4s}];
        \\  let v=transmute::<S,[u64;{0d}]>(g(x,y,z)); let mut k=0; let mut i=0; while i<{0d} {{if v[i]==w[i] {{k+=1}} i+=1;}} k}}}}
    , .{ n, try bits(a, u64, in[0]), try bits(a, u64, in[1]), try bits(a, u64, in[2]), try bits(a, u64, out) }), n);
}

test "rust.code x86-64 roots of halves are Zig's" {
    if (!intel) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    try expect(try fmt.allocPrint(a,
        \\#[repr(simd)] struct S([f16;{0d}]); impl Duplicable for S {{}}
        \\fn f()->i32{{unsafe{{let x=transmute::<[u16;{0d}],S>([{1s}]); let w:[u16;{0d}]=[{2s}];
        \\  let v=transmute::<S,[u16;{0d}]>(simd_fsqrt(x)); let mut k=0; let mut i=0; while i<{0d} {{if v[i]==w[i] {{k+=1}} i+=1;}} k}}}}
    , .{ n, try bits(a, u16, in), try bits(a, u16, out) }), n);
}

test "rust.code x86-64 assembly gets and gives all of a ymm register" {
    try need(.avx2);
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    }) |text| try expect(try fmt.allocPrint(a,
        \\#[repr(simd)] struct S([u32;8]); impl Duplicable for S {{}}
        \\#[target_feature(enable="avx2")] unsafe fn g(x:S,y:S)->S{{let mut v=x; unsafe{{{s}}} v}}
        \\fn f()->i32{{unsafe{{let w:[u32;8]=[{s}]; let v=transmute::<S,[u32;8]>(g(S([{s}]),S([{s}]))); let mut k=0; let mut i=0; while i<8 {{if v[i]==w[i] {{k+=1}} i+=1;}} k}}}}
    , .{ text, try bits(a, u32, sum), try bits(a, u32, @as([8]u32, x)), try bits(a, u32, @as([8]u32, y)) }), 8);
}

// Compare the search mask and the eight-byte sums used by Adler-32 independently.
// A high byte on both sides of each lane boundary catches sign extension and swapped halves.
fn byteBlocks(a: mem.Allocator, comptime width: usize) ![]const u8 {
    comptime std.debug.assert(width == 16 or width == 32);
    var data: [width]u8 = undefined;
    var sums: [width / 8]u64 = @splat(0);
    var mask: u32 = 0;
    for (&data, 0..) |*v, i| {
        v.* = if (i % 8 == 7 or i % 8 == 0 or i == 3) 255 else @intCast(i * 7);
        if (v.* == 255) mask |= @as(u32, 1) << @intCast(i);
        sums[i / 8] += v.*;
    }
    const feature = if (width == 16) "sse2" else "avx2";
    return fmt.allocPrint(a,
        \\#[rustc_intrinsic] const unsafe fn simd_eq<T,U>(x:T,y:T)->U;
        \\#[rustc_intrinsic] const unsafe fn simd_bitmask<T,U>(x:T)->U;
        \\#[repr(simd)] struct B([u8;{0d}]); impl Duplicable for B {{}}
        \\#[repr(simd)] struct M([i8;{0d}]);
        \\#[repr(simd)] struct Q([u64;{1d}]);
        \\unsafe extern "llvm-intrinsic" {{ #[link_name="llvm.x86.{2s}.psad.bw"] fn sums(x:B,y:B)->Q; }}
        \\#[target_feature(enable="{2s}")] unsafe fn check(x:B)->i32 {{ unsafe {{
        \\    let eq:M = simd_eq(x,B([255;{0d}]));
        \\    let mask:u{0d} = simd_bitmask(eq);
        \\    if mask != {3d}u{0d} {{ return 0; }}
        \\    let got:[u64;{1d}] = transmute(sums(x,B([0;{0d}])));
        \\    let expected:[u64;{1d}] = [{4s}];
        \\    let mut i=0;
        \\    while i<{1d} {{ if got[i] != expected[i] {{ return 1; }} i+=1; }}
        \\    37
        \\}} }}
        \\fn f()->i32 {{ unsafe {{ check(B([{5s}])) }} }}
    , .{ width, sums.len, feature, mask, try bits(a, u64, sums), try bits(a, u8, data) });
}

test "rust.code x86-64 search mask and checksum lanes compile for both widths on every host" {
    inline for (.{ 16, 32 }) |width| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = undefined;
        try compile(a, try byteBlocks(a, width), &product);
        const image = try @import("../../../codegen/x86_64.zig").compileModule(a, &product.module, .native);
        try testing.expect(image.bytes.items.len != 0);
    }
}

fn checkBlock(comptime width: usize) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    try expect(try byteBlocks(arena.allocator(), width), 37);
}

test "rust.code x86-64 search mask and checksum lanes on baseline SSE2" {
    if (!intel) return error.SkipZigTest;
    try checkBlock(16);
}

test "rust.code x86-64 fused sums of floats round once, as Zig's do" {
    try need(.fma);
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var prng = std.Random.DefaultPrng.init(32);
    const rng = prng.random();
    var in: [3][n]f32 = undefined;
    var out: [n]f32 = undefined;
    var twice: usize = 0;
    for (0..n) |i| {
        for (0..4096) |_| {
            for (&in) |*v| v[i] = @bitCast(rng.int(u32));
            if (i & 1 != 0) {
                in[0][i] = 1 + rng.float(f32);
                in[1][i] = 1 + rng.float(f32);
                in[2][i] = -(in[0][i] * in[1][i]);
            }
            out[i] = @mulAdd(f32, in[0][i], in[1][i], in[2][i]);
            if (out[i] != out[i]) continue;
            twice += @intFromBool(in[0][i] * in[1][i] + in[2][i] != out[i]);
            break;
        } else unreachable;
    }
    try testing.expect(twice > n / 4);
    try expect(try fmt.allocPrint(a,
        \\#[repr(simd)] struct S([f32;{0d}]); impl Duplicable for S {{}}
        \\#[target_feature(enable="fma")] unsafe fn g(x:S,y:S,z:S)->S{{unsafe{{simd_fma(x,y,z)}}}}
        \\fn f()->i32{{unsafe{{let x=transmute::<[u32;{0d}],S>([{1s}]); let y=transmute::<[u32;{0d}],S>([{2s}]); let z=transmute::<[u32;{0d}],S>([{3s}]); let w:[u32;{0d}]=[{4s}];
        \\  let v=transmute::<S,[u32;{0d}]>(g(x,y,z)); let mut k=0; let mut i=0; while i<{0d} {{if v[i]==w[i] {{k+=1}} i+=1;}} k}}}}
    , .{ n, try bits(a, u32, in[0]), try bits(a, u32, in[1]), try bits(a, u32, in[2]), try bits(a, u32, out) }), n);
}

test "rust.code x86-64 256-bit VEX vendor intrinsics inline and match Zig" {
    try need(.avx2);
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var src_b: [32]u8 = undefined;
    var mask_b: [32]u8 = undefined;
    var want_b: [32]u8 = undefined;
    for (0..32) |i| {
        src_b[i] = @intCast((i * 11 + 3) & 0xff);
        mask_b[i] = if (i % 7 == 0) 0x80 else @intCast(15 - (i % 16));
    }
    for (0..32) |i| {
        const base = i & ~@as(usize, 15);
        want_b[i] = if (mask_b[i] & 0x80 != 0) 0 else src_b[base + (mask_b[i] & 15)];
    }
    const vals_w = [8]u32{ 10, 20, 30, 40, 50, 60, 70, 80 };
    const idx_w = [8]u32{ 7, 0, 5, 2, 6, 1, 4, 3 };
    var want_w: [8]u32 = undefined;
    for (0..8) |i| want_w[i] = vals_w[idx_w[i] & 7];
    const source = try fmt.allocPrint(a,
        \\#[repr(simd)] struct B([u8;32]); impl Duplicable for B {{}}
        \\#[repr(simd)] struct W([u32;8]); impl Duplicable for W {{}}
        \\unsafe extern "llvm-intrinsic" {{
        \\  #[link_name="llvm.x86.avx2.pshuf.b"] fn pshufb(a:B,b:B)->B;
        \\  #[link_name="llvm.x86.avx2.permd"] fn permd(a:W,idx:W)->W;
        \\}}
        \\#[target_feature(enable="avx2")] unsafe fn check(a:B,m:B,v:W,idx:W)->i32 {{ unsafe {{
        \\  let gb:[u8;32] = transmute(pshufb(a,m));
        \\  let wb:[u8;32] = [{0s}];
        \\  let mut i=0; while i<32 {{ if gb[i] != wb[i] {{ return 1; }} i+=1; }}
        \\  let gw:[u32;8] = transmute(permd(v,idx));
        \\  let ww:[u32;8] = [{1s}];
        \\  i=0; while i<8 {{ if gw[i] != ww[i] {{ return 2; }} i+=1; }}
        \\  37
        \\}} }}
        \\fn f()->i32 {{ unsafe {{ check(B([{2s}]),B([{3s}]),W([{4s}]),W([{5s}])) }} }}
    , .{
        try bits(a, u8, want_b),
        try bits(a, u32, want_w),
        try bits(a, u8, src_b),
        try bits(a, u8, mask_b),
        try bits(a, u32, vals_w),
        try bits(a, u32, idx_w),
    });
    // Both 256-bit intrinsics lower to SSA `.encoded` without out-of-line raw-machine helpers or calls after opt.
    var product: mono.Product = undefined;
    try compile(a, source, &product);
    for (product.module.functions.items) |*func| {
        try testing.expect(func.machine == null);
    }
    _ = try @import("../../../ir/opt.zig").optimizeModule(a, &product.module);
    var saw_encoded = false;
    for (product.module.functions.items) |*func| {
        if (func.absent()) continue;
        const ops = func.insts.items(.op);
        if (mem.findScalar(@import("../../../ir/ssa/mod.zig").Op, ops, .encoded) != null) {
            saw_encoded = true;
            try testing.expectEqual(@as(usize, 0), mem.countScalar(@import("../../../ir/ssa/mod.zig").Op, ops, .call));
        }
    }
    try testing.expect(saw_encoded);
    try expect(source, 37);
}

test "rust.code x86-64 search mask and checksum lanes on AVX2" {
    try need(.avx2);
    try checkBlock(32);
}
