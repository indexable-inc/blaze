const std = @import("std");
const ssa = @import("../../../ir/ssa/mod.zig");
const Module = ssa.Module;
const aarch64 = @import("../../aarch64.zig");
const compileModule = aarch64.compileModule;
const enc = aarch64.enc;
const jit = @import("../../tier0_aarch64.zig");
const builtin = @import("builtin");
const enums = std.enums;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

test "native pairs adjacent words before a long arithmetic chain reuses the register" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    for (enums.values(enum { plain, fence, divide, store })) |how| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "words", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const data = try b.param(0);
        const factor = try b.param(1);
        var x = try b.load64(data, 0);
        for (0..4) |_| x = try b.bitXor(try b.mul(x, factor), factor);
        switch (how) {
            .plain => {},
            .fence => try b.atomicFence(),
            .divide => x = try b.udiv(x, factor),
            .store => try b.store64(data, x, 8),
        }
        const y = try b.load64(data, 8);
        try b.ret(try b.sub(x, y));
        _ = try module.addFunction(a, try b.finish());
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        var pair = false;
        for (image.words.items) |w| {
            if (w & 0xffff8000 == 0xa9400000 and w >> 5 & 31 != 31) pair = true;
        }
        try testing.expectEqual(how == .plain, pair);
        var input = [2]u64{ 137, 61 };
        var want = input[0];
        for (0..4) |_| want = (want *% 17) ^ 17;
        if (how == .divide) want /= 17;
        const result = try jit.runJitRaw(image.words.items, @intFromPtr(&input), 17, 0);
        try testing.expectEqual(if (how == .store) 0 else want -% 61, result);
    }
}

test "native NEON broadcasts a scalar double without a trip through an integer" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "broadcast", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const flipped = try b.fneg(try b.reinterpret(try b.param(0), .f64));
    const both = try b.v128(.vsplat64, flipped, ssa.NONE);
    try b.ret(try b.v128(.vword1, both, ssa.NONE));
    _ = try module.addFunction(a, try b.finish());
    try ssa.validateModule(a, &module);
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    for (image.words.items) |w| {
        if (w & 0xfffffc00 == 0x4e080400) break;
    } else return error.MissingLaneBroadcast;
    for ([_]u64{ 0, 1, 0x8000000000000000, 0x7ff8000000000007 }) |bits| {
        const result = try jit.runJitRaw(image.words.items, bits, 0, 0);
        try testing.expectEqual(bits ^ (1 << 63), result);
    }
}

const ProductCheck = struct {
    const machine = @import("../regalloc_decode.zig");
    const check = @import("../../regalloc_check.zig");
    witness: machine.Witness = .{ .see = see },
    seen: bool = false,

    fn see(w: *machine.Witness, in: check.Input, isa: machine.Decoder) void {
        const self: *ProductCheck = @fieldParentPtr("witness", w);
        self.plant(in, isa) catch |err| std.debug.panic("checking lane product: {t}", .{err});
    }

    fn plant(self: *ProductCheck, in: check.Input, isa: machine.Decoder) !void {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const copy = try a.dupe(u32, isa.words);
        for (isa.words, 0..) |word, i| {
            if (word & 0xffe0fc00 != 0x4fc09000) continue;
            // Feed the wrong scalar, then use both lanes of the right register.
            for ([_]u32{ word ^ (1 << 16), (word & ~@as(u32, 0xffe0fc00)) | 0x6e60dc00 }) |bad| {
                copy[i] = bad;
                var fault = check.Fault{};
                try testing.expectError(
                    error.WrongAllocation,
                    check.For(machine.Decoder).run(a, in, .{ .words = copy }, &fault),
                );
            }
            self.seen = true;
            return;
        }
    }
};

test "native NEON multiplies by a live scalar lane without a broadcast" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    for ([_]bool{ true, false }) |only_products| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "scale", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pair = try b.load128(.f64x2, try b.param(0), 0);
        const scale = try b.fneg(try b.reinterpret(try b.param(1), .f64));
        const both = try b.v128(.vsplat64, scale, ssa.NONE);
        const once = try b.v128(.vmul_f64x2, pair, both);
        const twice = try b.v128(if (only_products) .vmul_f64x2 else .vadd_f64x2, once, both);
        const sum = try b.v128(.vsum_f64x2, twice, ssa.NONE);
        try b.ret(try b.reinterpret(try b.fadd(sum, scale), .u64));
        _ = try module.addFunction(a, try b.finish());
        try ssa.validateModule(a, &module);
        var probe = ProductCheck{};
        if (only_products) ProductCheck.machine.witness = &probe.witness;
        defer ProductCheck.machine.witness = null;
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        try testing.expectEqual(only_products, probe.seen);
        var broadcasts: u32 = 0;
        var products: u32 = 0;
        for (image.words.items) |w| {
            broadcasts += @intFromBool(w & 0xfffffc00 == 0x4e080400);
            products += @intFromBool(w & 0xffe0fc00 == 0x4fc09000);
        }
        try testing.expectEqual(@as(u32, if (only_products) 0 else 1), broadcasts);
        try testing.expectEqual(@as(u32, if (only_products) 2 else 0), products);
        const v = [2]f64{ 0.25, -3.0 };
        for ([_]f64{ -0.0, 0.0, -1.5, 0x1p-512 }) |s| {
            const result = try jit.runJitRaw(image.words.items, @intFromPtr(&v), @bitCast(-s), 0);
            const x = v[0] * s;
            const y = v[1] * s;
            const total = if (only_products) x * s + y * s else (x + s) + (y + s);
            try testing.expectEqual(@as(u64, @bitCast(total + s)), result);
        }
    }
}

test "native NEON horizontal double sum keeps scalar rounding and signed zero" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "fields", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const pair = try b.load128(.f64x2, try b.param(0), 0);
    const sum = try b.v128(.vsum_f64x2, pair, ssa.NONE);
    try b.ret(try b.reinterpret(try b.fneg(sum), .u64));
    _ = try module.addFunction(a, try b.finish());
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    // The following arithmetic reads the result in its floating register.
    for (image.words.items) |w| {
        if (w & 0xfffffc00 != 0x7e70d800) continue;
        try testing.expect(w & 31 >= 2);
        break;
    } else return error.MissingDoubleSum;
    for ([_][2]f64{ .{ -0.0, -0.0 }, .{ 0.125, -0.5 }, .{ 1, 0x1p-53 }, .{ 0x1p-1074, 0x1p-1074 } }) |v| {
        const result = try jit.runJitRaw(image.words.items, @intFromPtr(&v), 0, 0);
        try testing.expectEqual(@as(u64, @bitCast(-(v[0] + v[1]))), result);
    }
}

test "native NEON masked xor shares the inverse without changing other mask users" {
    const t = testing;
    const a = t.allocator;
    for (enums.values(enum { fuse, baseline, keep_and, keep_mask, keep_word, uneven })) |how| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "toggle", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const x = try b.load128(.u8x16, p, 0);
        const y = try b.load128(.u8x16, p, 16);
        const bits: u64 = if (how == .uneven) 0x0102_0304_0506_0708 else 0x5252_5252_5252_5252;
        const word = try b.constU64(bits);
        const mask = try b.v128(.vsplat64, word, ssa.NONE);
        const first = try b.v128(.vand128, y, mask);
        const left = try b.v128(.vxor128, x, first);
        const second = try b.v128(.vand128, mask, x);
        const right = try b.v128(.vxor128, second, y);
        try b.store128(p, left, 32);
        try b.store128(p, right, 48);
        if (how == .keep_and) try b.store128(p, first, 64);
        if (how == .keep_mask) try b.store128(p, mask, 64);
        try b.ret(if (how == .keep_word) word else try b.constU64(0));
        _ = try module.addFunction(a, try b.finish());
        try ssa.validateModule(a, &module);
        const enabled = how != .baseline;
        var image = try compileModule(a, &module, .native, .{ .sha3 = enabled });
        defer image.deinit(a);
        var count: usize = 0;
        for (image.words.items) |w| {
            if (w & 0xffe08000 == 0xce200000) {
                count += 1;
            }
        }
        const expected: usize = switch (how) {
            .fuse, .keep_word, .keep_mask => 2,
            .baseline, .keep_and, .uneven => 0,
        };
        try t.expectEqual(expected, count);
        try ssa.validateModule(a, &module);
        if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) continue;
        if (enabled and !@import("../../../cpu_features.zig").native().sha3) continue;
        var data: [80]u8 = @splat(0);
        for (data[0..32], 0..) |*byte, i| byte.* = @truncate(i * 79);
        const result = try jit.runJitRaw(image.words.items, @intFromPtr(&data), 0, 0);
        try t.expectEqual(if (how == .keep_word) bits else 0, result);
        for (0..16) |i| {
            const m: u8 = @truncate(bits >> @intCast(8 * (i % 8)));
            try t.expectEqual(data[i] ^ (data[16 + i] & m), data[32 + i]);
            try t.expectEqual(data[16 + i] ^ (data[i] & m), data[48 + i]);
            if (how == .keep_and) try t.expectEqual(data[16 + i] & m, data[64 + i]);
            if (how == .keep_mask) try t.expectEqual(m, data[64 + i]);
        }
    }
}

test "native NEON bit test joins integer comparisons in either order" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    const widths = [_]ssa.VectorOp{ .veq_u8x16, .veq_u16x8, .veq_u32x4 };
    for (widths, 0..) |cmp, size| {
        for (0..8) |order| {
            var module: Module = .{};
            defer module.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "intersects", &.{.ptr}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const x = try b.load128(.u8x16, p, 0);
            const y = try b.load128(.u8x16, p, 16);
            const z = try b.v128(.vsplat64, try b.constU64(0), ssa.NONE);
            const ones = try b.v128(.vsplat64, try b.constU64(math.maxInt(u64)), ssa.NONE);
            const both = if (order & 1 == 0) try b.v128(.vand128, x, y) else try b.v128(.vand128, y, x);
            const eq = if (order & 2 == 0) try b.v128(cmp, both, z) else try b.v128(cmp, z, both);
            const ne = if (order & 4 == 0) try b.v128(.vxor128, eq, ones) else try b.v128(.vxor128, ones, eq);
            try b.ret(try b.v128(.vmask_u8x16, ne, ssa.NONE));
            _ = try module.addFunction(a, try b.finish());
            var image = try compileModule(a, &module, .native, .native());
            defer image.deinit(a);
            const expected = @as(u32, 0x4e208c00) | @as(u32, @intCast(size)) << 22;
            var found: usize = 0;
            for (image.words.items) |w| {
                if (w & 0xffe0fc00 == expected) found += 1;
            }
            try testing.expectEqual(1, found);
            // Low and high bits, disjoint nonzero bytes and zeros in distinct lanes.
            const data = [16]u8{ 1, 0, 6, 0, 1, 2, 4, 8, 0, 0, 0, 0, 0, 0, 0, 128 } ++
                [16]u8{ 1, 2, 4, 0, 2, 4, 8, 1, 0, 0, 0, 0, 0, 0, 0, 128 };
            const masks = [_]u64{ 0x8005, 0xc00f, 0xf00f };
            try testing.expectEqual(masks[size], try jit.runJitRaw(image.words.items, @intFromPtr(&data), 0, 0));
        }
    }
}

test "native NEON bit test needs exact constants, private intermediates and equality" {
    const a = testing.allocator;
    for (enums.values(enum { nonzero, partial, other, ordered, keep_and, keep_eq, keep_splats })) |how| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "compare", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const x = try b.load128(.u8x16, p, 0);
        const y = try b.load128(.u8x16, p, 16);
        const zero = try b.constU64(if (how == .nonzero) 0x100 else 0);
        const mask = try b.constU64(if (how == .partial) 0xff else math.maxInt(u64));
        const z = try b.v128(.vsplat64, zero, ssa.NONE);
        const ones = try b.v128(.vsplat64, mask, ssa.NONE);
        const both = try b.v128(if (how == .other) .vor128 else .vand128, x, y);
        const eq = try b.v128(if (how == .ordered) .vgt_i8x16 else .veq_u8x16, both, z);
        const ne = try b.v128(.vxor128, eq, ones);
        switch (how) {
            .keep_and => try b.store128(p, both, 32),
            .keep_eq => try b.store128(p, eq, 32),
            .keep_splats => {
                try b.store128(p, z, 32);
                try b.store128(p, ones, 48);
            },
            else => {},
        }
        try b.ret(try b.v128(.vmask_u8x16, ne, ssa.NONE));
        _ = try module.addFunction(a, try b.finish());
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        const found = for (image.words.items) |w| {
            if (w & 0xffe0fc00 == 0x4e208c00) break true;
        } else false;
        try testing.expectEqual(how == .keep_splats, found);
        if (how == .keep_splats and builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            var data: [64]u8 = @splat(3);
            try testing.expectEqual(0xffff, try jit.runJitRaw(image.words.items, @intFromPtr(&data), 0, 0));
            try testing.expectEqual(@as([16]u8, @splat(0)), data[32..48].*);
            try testing.expectEqual(@as([16]u8, @splat(255)), data[48..].*);
        }
    }
}

test "native NEON integer product high cross terms, iota, store and horizontal reduction" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mul2d", &.{ .ptr, .u64, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const src = try b.param(0);
    const base = try b.param(1);
    const out = try b.param(2);
    const none = ssa.NONE;
    const x = try b.vector(.vload128, src, none, try b.stackAlloc(16, 16));
    const y = try b.vector(.viota64, base, none, try b.stackAlloc(16, 16));
    const prod = try b.vector(.vmul_u64x2, x, y, x);
    const sum = try b.vector(.vadd_u64x2, prod, y, prod);
    _ = try b.vector(.vstore128, sum, out, none);
    const high = try b.smulh(base, try b.constU64(3));
    try b.ret(try b.add(try b.vector(.vsum_u64x2, sum, none, none), high));
    _ = try module.addFunction(a, try b.finish());
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    const inputs = [_]u64{ 0xdeadcafe12345678, 0xfede1122fedc9810 };
    for ([_]u64{ 0, 1, 0x8123456712345678, 0xffffffffffffffff }) |start| {
        var actual: [2]u64 = undefined;
        const result = try jit.runJitRaw(image.words.items, @intFromPtr(&inputs), start, @intFromPtr(&actual));
        const high_word: i64 = @intCast((@as(i128, @as(i64, @bitCast(start))) * 3) >> 64);
        var expected: u64 = @bitCast(high_word);
        for (inputs, actual, 0..) |v, lane, i| {
            const value = (v +% 1) *% (start +% i);
            try testing.expectEqual(value, lane);
            expected +%= value;
        }
        try testing.expectEqual(expected, result);
    }
}

test "native NEON packed multiply accumulate and add" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    const none = ssa.NONE;
    inline for (.{ u32, f64 }) |T| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "mla", &.{ .ptr, .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const rhs = try b.param(1);
        const out = try b.param(2);
        const acc = try b.vector(.vload128, src, none, try b.stackAlloc(16, 16));
        _ = try b.vector(if (T == u32) .vmla_u32x4 else .vmla_f64x2, src, rhs, acc);
        _ = try b.vector(if (T == u32) .vadd_u32x4 else .vadd_f64x2, acc, rhs, acc);
        _ = try b.vector(.vstore128, acc, out, none);
        try b.ret(try b.constU64(0));
        _ = try module.addFunction(a, try b.finish());
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        const x: [16 / @sizeOf(T)]T = @splat(3);
        const y: [16 / @sizeOf(T)]T = @splat(5);
        var result: [16 / @sizeOf(T)]T = undefined;
        _ = try jit.runJitRaw(image.words.items, @intFromPtr(&x), @intFromPtr(&y), @intFromPtr(&result));
        for (result) |v| try testing.expectEqual(@as(T, 23), v);
    }
}

fn portableCount(b: *ssa.SsaBuilder, input: ssa.ValueId) !ssa.ValueId {
    var v = input;
    v = try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555_5555_5555_5555)));
    const pairs = try b.constU64(0x3333_3333_3333_3333);
    v = try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs));
    v = try b.bitAnd(try b.add(v, try b.lsr(v, try b.constU64(4))), try b.constU64(0x0f0f_0f0f_0f0f_0f0f));
    return b.lsr(try b.mul(v, try b.constU64(0x0101_0101_0101_0101)), try b.constU64(56));
}

const Scalar = enum {
    cnt,
    ctz,
    abs,
    smin,
    smax,
    umin,
    umax,

    fn build(op: Scalar, b: *ssa.SsaBuilder) !ssa.ValueId {
        const x = try b.param(0);
        switch (op) {
            .cnt, .ctz => {
                // The portable bit count, which selection must recognise.
                const mask = try b.constU64(math.maxInt(u64));
                var v = try b.bitAnd(x, mask);
                if (op == .ctz) v = try b.bitAnd(try b.bitXor(v, mask), try b.sub(v, try b.constU64(1)));
                return portableCount(b, v);
            },
            .abs => {
                const zero = try b.constU64(0);
                const neg = try b.sub(zero, x);
                return b.select(.u64, try b.cmp(.cmp_lt, x, zero), neg, x);
            },
            .smin, .smax, .umin, .umax => {
                const y = try b.param(1);
                const less = try b.cmp(if (op == .smin or op == .smax) .cmp_lt else .cmp_ult, x, y);
                const min = op == .smin or op == .umin;
                return b.select(.u64, less, if (min) x else y, if (min) y else x);
            },
        }
    }

    fn expected(op: Scalar, x: u64, y: u64) u64 {
        const sx: i64 = @bitCast(x);
        const sy: i64 = @bitCast(y);
        return switch (op) {
            .cnt => @popCount(x),
            .ctz => @ctz(x),
            .abs => @abs(sx),
            .smin => @bitCast(@min(sx, sy)),
            .smax => @bitCast(@max(sx, sy)),
            .umin => @min(x, y),
            .umax => @max(x, y),
        };
    }
};

test "CSSC Apple Silicon scalar lowering beats portable code and matches edge cases" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos or !aarch64.CpuFeatures.native().cssc) {
        return error.SkipZigTest;
    }
    const a = testing.allocator;
    const cases = [_]u64{ 0, 1, 1 << 63, math.maxInt(i64), math.maxInt(u64), @bitCast(@as(i64, -42)) };
    for ([_]Scalar{ .cnt, .ctz, .abs, .smin, .smax, .umin, .umax }, [_]u32{
        enc.cnt(0, 0),     enc.ctz(0, 0),     enc.abs(0, 0), enc.smin(0, 0, 0), enc.smax(0, 0, 0),
        enc.umin(0, 0, 0), enc.umax(0, 0, 0),
    }) |op, opcode| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, @tagName(op), &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try op.build(&b));
        _ = try module.addFunction(a, try b.finish());
        var native = try compileModule(a, &module, .native, .native());
        defer native.deinit(a);
        var portable = try compileModule(a, &module, .native, .{});
        defer portable.deinit(a);
        const mask: u32 = if (op == .cnt or op == .ctz or op == .abs) 0xffff_fc00 else 0xffe0_fc00;
        for (native.words.items[0..native.code_words]) |word| {
            if (word & mask == opcode) break;
        } else return error.MissingScalarInstruction;
        try testing.expect(native.code_words < portable.code_words);
        for (cases, 0..) |x, i| {
            const y = cases[cases.len - i - 1];
            const expected = op.expected(x, y);
            try testing.expectEqual(expected, try jit.runJitRaw(portable.words.items, x, y, 0));
            try testing.expectEqual(expected, try jit.runJitRaw(native.words.items, x, y, 0));
        }
    }
}

test "HBC native bounds guard hints only the cold exit edge" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "guard", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const hot = try b.createBlock();
    const cold = try b.createBlock();
    const x = try b.param(0);
    try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(7)), hot, cold);
    b.switchToBlock(hot);
    try b.ret(x);
    b.switchToBlock(cold);
    try b.ret(try b.syscall(1, &.{x}));
    _ = try module.addFunction(a, try b.finish());
    for ([_]bool{ false, true }) |hbc| {
        var out = try compileModule(a, &module, .native, .{ .hbc = hbc });
        defer out.deinit(a);
        for (out.words.items[0..out.code_words]) |word| {
            if (word & 0xff00_000f != enc.bCond(.cs, 0)) continue;
            try testing.expectEqual(hbc, word & 16 != 0);
            break;
        } else return error.MissingLocalBranch;
    }
}

test "HBC Apple Silicon executes both arms of BC.cond" {
    try testing.expectEqual(@as(u32, 0x5400_0072), enc.bcCond(.cs, 3));
    try testing.expectEqual(@as(u32, 0x54ff_fff1), enc.bcCond(.ne, -1));
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos or !aarch64.CpuFeatures.native().hbc) {
        return error.SkipZigTest;
    }
    const words = [_]u32{ enc.cmpImm(0, 7), enc.bcCond(.cs, 3), enc.movReg(0, 1), enc.RET, enc.movReg(0, 2), enc.RET };
    try testing.expectEqual(11, try jit.runJitRaw(&words, 6, 11, 22));
    try testing.expectEqual(22, try jit.runJitRaw(&words, 7, 11, 22));
}

test "CSSC signed and unsigned immediate limits and W forms" {
    try testing.expectEqual(@as(u32, 0x5ac01c41), enc.cntW(1, 2));
    try testing.expectEqual(@as(u32, 0x5ac01841), enc.ctzW(1, 2));
    try testing.expectEqual(@as(u32, 0x5ac02041), enc.absW(1, 2));
    try testing.expectEqual(@as(u32, 0x11ca0041), enc.sminImmW(1, 2, -128));
    try testing.expectEqual(@as(u32, 0x11cffc41), enc.uminImmW(1, 2, 255));
    if (!aarch64.CpuFeatures.native().cssc) return;
    for ([_]u32{
        enc.sminImm(0, 0, -128),
        enc.smaxImm(0, 0, 127),
        enc.uminImm(0, 0, 255),
        enc.umaxImm(0, 0, 255),
    }, [_]u64{ 0, 0, 256, 1 }, [_]u64{ @bitCast(@as(i64, -128)), 127, 255, 255 }) |word, x, want| {
        try testing.expectEqual(want, try jit.runJitRaw(&.{ word, enc.RET }, x, 0, 0));
    }
}

test "ARM JIT chooses Linux anonymous mapping without changing Darwin code" {
    const t = testing;
    const a = t.allocator;
    const runtime = @import("../../runtime.zig");
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "allocate", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const zero = try b.constU64(0);
    const size = try b.constU64(4096);
    const ptr = try b.syscall(
        runtime.DARWIN_SYS_MMAP,
        &.{
            zero,                             size,
            try b.constU64(runtime.PROT_RW),  try b.constU64(runtime.MAP_PRIVATE_ANON),
            try b.constU64(math.maxInt(u64)), zero,
        },
    );
    try b.ret(try b.syscall(runtime.DARWIN_SYS_MUNMAP, &.{ ptr, size }));
    _ = try module.addFunction(a, try b.finish());
    var linux = try compileModule(a, &module, .linux, .native());
    defer linux.deinit(a);
    const words = linux.words.items[0..linux.code_words];
    try t.expect(mem.indexOf(u32, words, &.{ enc.movz(3, 0x22, 0), enc.movz(8, 222, 0), enc.svc(0) }) != null);
    try t.expect(mem.indexOf(u32, words, &.{ enc.movz(8, 215, 0), enc.svc(0) }) != null);
    var mac = try compileModule(a, &module, .native, .native());
    defer mac.deinit(a);
    try t.expectEqual(2, mem.countScalar(u32, mac.words.items[0..mac.code_words], enc.svc(0x80)));
}

test "rust.code aarch64 halfword addressing and atomic width" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "half", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const base = try b.param(0);
    const input = try b.param(1);
    const index = try b.param(2);
    const offsets = [_]u32{ 3, 258, 8191, 8194 };
    var sum = try b.constU64(0);
    for (offsets) |offset| {
        try b.store16(base, input, offset);
        sum = try b.add(sum, try b.load16(base, offset));
    }
    try b.store16(try b.gep(base, index, 2), input, 0);
    sum = try b.add(sum, try b.load16(try b.gep(base, index, 2), 0));
    try b.atomicStore(.u16, base, input);
    const one = try b.constU64(1);
    const old = try b.atomicCas(.u16, base, input, one);
    const replaced = try b.atomicRmwAdd(.u16, base, input);
    const result = try b.atomicLoad(.u16, base);
    try b.ret(try b.add(try b.add(sum, old), try b.add(replaced, result)));
    _ = try module.addFunction(a, try b.finish());
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    for ([_]u64{ 0, 0xabcd1234, 0xffff_ffff_ffff_ffff }) |value| {
        var bytes: [8197]u8 align(2) = @splat(0x55);
        const low: u16 = @truncate(value);
        const got = try jit.runJitRaw(image.words.items, @intFromPtr(&bytes), value, 7);
        try testing.expectEqual(6 * @as(u64, low) + 1 + (low +% 1), got);
        var want: [8197]u8 = @splat(0x55);
        for (offsets ++ [_]u32{14}) |at| mem.writeInt(u16, want[at..][0..2], low, .little);
        mem.writeInt(u16, want[0..2], low +% 1, .little);
        try testing.expectEqualSlices(u8, &want, &bytes);
    }
}

test "rust.code aarch64 single precision arithmetic rounds at each operation" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "single", &.{ .f32, .f32 }, .f32);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const delta = try b.fsub(try b.fadd(x, y), x);
    try b.ret(try b.fneg(try b.fsqrt(try b.fdiv(try b.fmul(delta, y), y))));
    _ = try module.addFunction(a, try b.finish());
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    var arena = try @import("../../jit.zig").JitArena.load(a, &image);
    defer arena.deinit();
    const run = try arena.getFn(*const fn (f32, f32) callconv(.c) f32, 0);
    for ([_]f32{ 16777216, 0, 3.5 }, [_]f32{ 1, 9, 0.125 }) |lhs, rhs| {
        const expected: f32 = -@sqrt(((lhs + rhs) - lhs) * rhs / rhs);
        try testing.expectEqual(expected, run(lhs, rhs));
    }
}

test "rust.code aarch64 independent integer and FP argument banks spill in source order" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    const types = [_]ssa.IrType{
        .f64,
        .u64,
        .f64,
        .u64,
        .f64,
        .u64,
        .f64,
        .u64,
        .f64,
        .u64,
        .f64,
        .u64,
        .f64,
        .u64,
        .f64,
        .u64,
        .f64,
        .u64,
    };
    var leaf = try ssa.SsaBuilder.init(a, "leaf", &types, .f64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    // The prologue must count parameters with no SSA uses.
    const y = try leaf.param(16);
    const flag = try leaf.param(17);
    const x = try leaf.param(0);
    const sign = try leaf.param(1);
    const cond = try leaf.cmp(.cmp_eq, flag, sign);
    try leaf.ret(try leaf.select(.f64, cond, try leaf.fadd(x, y), try leaf.fsub(x, y)));
    const id = try module.addFunction(a, try leaf.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &types, .f64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    var args: [types.len]ssa.ValueId = undefined;
    for (&args, 0..) |*v, i| v.* = try caller.param(@intCast(i));
    const sum = try caller.call(id, .f64, &args);
    try caller.ret(try caller.fadd(sum, args[2]));
    const entry = try module.addFunction(a, try caller.finish());
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    var arena = try @import("../../jit.zig").JitArena.load(a, &image);
    defer arena.deinit();
    const run = try arena.getFn(
        *const fn (
            f64,
            u64,
            f64,
            u64,
            f64,
            u64,
            f64,
            u64,
            f64,
            u64,
            f64,
            u64,
            f64,
            u64,
            f64,
            u64,
            f64,
            u64,
        ) callconv(.c) f64,
        entry,
    );
    for (0..2048) |i| {
        const y_val: f64 = @floatFromInt(i);
        const expected = (if (i % 2 == 0) 7.25 + y_val else 7.25 - y_val) + 3.5;
        try testing.expectEqual(expected, run(7.25, 0, 3.5, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, y_val, i % 2));
    }
}

test "AArch64 defers a two-step update when its other reader became a bit count" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |shared| {
        var b = try ssa.SsaBuilder.init(a, "first", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const y = try b.param(1);
        const one = try b.constU64(1);
        const mask = try b.constU64(math.maxInt(u64));
        try b.writeVar(0, entry, n);
        try b.jump(head);
        b.switchToBlock(head);
        const x = try b.readVar(0, head);
        const pred = try b.sub(x, one);
        const bits = try portableCount(&b, try b.bitAnd(try b.bitXor(x, mask), pred));
        try b.writeVar(0, head, try b.bitAnd(x, pred));
        try b.branch(try b.cmp(.cmp_ult, bits, y), head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(if (shared) pred else bits);
        var m: Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        var lowered: ?ssa.Function = null;
        const kinds = try @import("../arithmetic.zig").scalarize(
            arena.allocator(),
            &m.functions.items[0],
            &lowered,
            true,
        );
        const f = &lowered.?;
        try ssa.validateFunc(a, f, null);
        try testing.expectEqual(f.insts.len, kinds.len);
        try testing.expectEqual(@as(usize, if (shared) 3 else 4), f.blocks.items.len);
        if (!shared) {
            const info = f.blocks.items[3];
            try testing.expectEqualSlices(
                ssa.Op,
                &.{ .block, .sub, .bit_and, .jump },
                f.insts.items(.op)[info.inst_start..info.inst_end],
            );
        }
        var image = try compileModule(a, &m, .native, .native());
        defer image.deinit(a);
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            for ([_]u64{ 0, 1, 16, 0x124, math.maxInt(u64) }) |input| {
                const rest = input & ~@as(u64, 15);
                const expected: u64 = if (shared) rest -% 1 else @ctz(rest);
                try testing.expectEqual(expected, try jit.runJitRaw(image.words.items, input, 4, 0));
            }
        }
    }
}

test "AArch64 leading zero count requires a complete smear and preserves shared users" {
    const a = testing.allocator;
    for ([_]u6{ 32, 31 }) |last| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "leading", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const shared = try b.bitOr(try b.lsr(x, try b.constU64(1)), x);
        var v = shared;
        for ([_]u6{ 2, 4, 8, 16, last }) |by| v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
        const zeros = try portableCount(&b, try b.bitXor(try b.constU64(math.maxInt(u64)), v));
        try b.ret(try b.bitXor(shared, zeros));
        _ = try module.addFunction(a, try b.finish());
        for ([_]aarch64.CpuFeatures{ .{}, .native() }) |cpu| {
            var image = try compileModule(a, &module, .native, cpu);
            defer image.deinit(a);
            var count: usize = 0;
            for (image.words.items[0..image.code_words]) |w| {
                if (w & 0xffff_fc00 == enc.clz(0, 0)) count += 1;
            }
            try testing.expectEqual(@as(usize, @intFromBool(last == 32)), count);
            if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) continue;
            for (0..65) |bit| {
                const input: u64 = if (bit == 64) 0 else @as(u64, 1) << @intCast(bit);
                var smeared = input;
                for ([_]u6{ 1, 2, 4, 8, 16, last }) |by| smeared |= smeared >> by;
                const expected: u64 = if (last == 32) @clz(input) else @popCount(~smeared);
                try testing.expectEqual(
                    expected ^ (input | (input >> 1)),
                    try jit.runJitRaw(image.words.items, input, 0, 0),
                );
            }
        }
    }
}

test "AArch64 word counts require a truncated product and bounded smear" {
    const a = testing.allocator;
    const Case = enum { pop, leading, trailing, high_smear, full_product };
    for (enums.values(Case)) |case| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, @tagName(case), &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const raw = try b.param(0);
        const mask = try b.constU64(0xffff_ffff);
        var v = if (case == .high_smear) raw else try b.bitAnd(raw, mask);
        switch (case) {
            .leading, .high_smear => {
                for ([_]u64{ 1, 2, 4, 8, 16 }) |by| v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
                v = try b.bitXor(v, mask);
            },
            .trailing => v = try b.bitAnd(try b.bitXor(v, mask), try b.bitAnd(try b.sub(v, try b.constU64(1)), mask)),
            .pop, .full_product => {},
        }
        const pairs = try b.constU64(0x3333_3333);
        v = try b.bitAnd(
            try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555_5555))),
            mask,
        );
        v = try b.bitAnd(try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs)), mask);
        v = try b.bitAnd(
            try b.bitAnd(try b.add(v, try b.lsr(v, try b.constU64(4))), mask),
            try b.constU64(0x0f0f_0f0f),
        );
        v = try b.mul(v, try b.constU64(0x0101_0101));
        if (case != .full_product) v = try b.bitAnd(v, mask);
        try b.ret(try b.lsr(v, try b.constU64(24)));
        _ = try module.addFunction(a, try b.finish());
        for ([_]bool{ false, true }) |cssc| {
            var image = try compileModule(a, &module, .native, .{ .cssc = cssc });
            defer image.deinit(a);
            var count: usize = 0;
            for (image.words.items[0..image.code_words]) |word| {
                const op = word & 0xffff_fc00;
                if (op == enc.cntW(0, 0) or op == enc.ctzW(0, 0) or op == enc.clzW(0, 0) or word == 0x0e205800) {
                    count += 1;
                    try testing.expectEqual(switch (case) {
                        .pop, .high_smear => if (cssc) enc.cntW(0, 0) else 0x0e205800,
                        .leading => enc.clzW(0, 0),
                        .trailing => if (cssc) enc.ctzW(0, 0) else enc.clzW(0, 0),
                        .full_product => return error.UnexpectedWordCount,
                    }, op);
                }
            }
            try testing.expectEqual(@as(usize, @intFromBool(case != .full_product)), count);
            if (builtin.cpu.arch != .aarch64 or
                !builtin.os.tag.isDarwin() or
                (cssc and !aarch64.CpuFeatures.native().cssc))
            {
                continue;
            }
            for ([_]u64{ 0, 1, 0x8000_0000, 0x12345678_00000010, 1 << 32, math.maxInt(u64) }) |value| {
                const x: u32 = @truncate(value);
                const expected: u64 = switch (case) {
                    .pop => @popCount(x),
                    .leading => @clz(x),
                    .trailing => @ctz(x),
                    .high_smear => blk: {
                        var smeared = value;
                        for ([_]u6{ 1, 2, 4, 8, 16 }) |by| smeared |= smeared >> by;
                        break :blk @popCount(@as(u32, @truncate(~smeared)));
                    },
                    .full_product => blk: {
                        const bytes: @Vector(4, u8) = @bitCast(x);
                        const sums: u32 = @bitCast(@as(@Vector(4, u8), @popCount(bytes)));
                        break :blk (@as(u64, sums) * 0x01010101) >> 24;
                    },
                };
                try testing.expectEqual(expected, try jit.runJitRaw(image.words.items, value, 0, 0));
            }
        }
    }
}

test "native MFunc FP bank keeps a single use on the right of subtraction" {
    const t = testing;
    inline for (.{ f32, f64 }) |T| {
        const ty: ssa.IrType = if (T == f32) .f32 else .f64;
        var module: Module = .{};
        defer module.deinit(t.allocator);
        var b = try ssa.SsaBuilder.init(t.allocator, "subtract", &.{ ty, ty }, ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        try b.ret(try b.fsub(x, try b.fmul(x, y)));
        _ = try module.addFunction(t.allocator, try b.finish());
        var image = try compileModule(t.allocator, &module, .native, .native());
        defer image.deinit(t.allocator);
        const words = image.words.items;
        const start = mem.findScalar(u32, words, enc.precision(enc.fmulD(0, 2, 1), T == f32)) orelse
            return error.MissingProduct;
        // Keep x in v2 across the two separately rounded operations.
        try t.expect(start + 1 < words.len);
        try t.expectEqual(enc.precision(enc.fsubD(0, 2, 0), T == f32), words[start + 1]);
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            var arena = try @import("../../jit.zig").JitArena.load(t.allocator, &image);
            defer arena.deinit();
            const run = try arena.getFn(*const fn (T, T) callconv(.c) T, 0);
            try t.expectEqual(@as(T, -9), run(3, 4));
        }
    }
}

test "native MFunc FP bank materializes shared results and keeps vector slots disjoint" {
    const t = testing;
    const mir = @import("../../mfunc.zig");
    const regalloc = @import("../regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "mixed", &.{ .ptr, .ptr, .f64 }, .f64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const src = try b.param(0);
    const dst = try b.param(1);
    const x = try b.param(2);
    const q = try b.vector(.vload128, src, ssa.NONE, try b.stackAlloc(16, 16));
    const product = try b.fmul(x, x);
    const delta = try b.fsub(product, x);
    _ = try b.vector(.vstore128, q, dst, ssa.NONE);
    try b.ret(try b.fadd(product, delta));
    const f = try b.finish();
    const allocation = try regalloc.allocate(a, &f, .native, null);
    const slots = try @import("../../vector_homes.zig").registers(a, &f, allocation.use_count, &.{ssa.frequency.once});
    var m = try mir.MFunc.init(a, f.blocks.items);
    defer m.deinit(a);
    const body = f.blocks.items[0];
    @import("../selection.zig").block(&m, &f, allocation, &.{}, &slots, body.inst_start + 1, body.inst_end);
    const ops = f.insts.items(.op);
    const mul = m.get(@intCast(mem.findScalar(ssa.Op, ops, .fmul).?));
    try t.expect(mul.op == .fp and mul.fp.bank == .d and !mul.fp.forward);
    const load = m.get(@intCast(mem.findScalar(ssa.Op, ops, .vector).?));
    const store = m.get(@intCast(mem.findScalarLast(ssa.Op, ops, .vector).?));
    try t.expect(load.op == .neon and store.op == .neon);
    try t.expect(load.vector.dst >= 16 and store.vector.lhs == load.vector.dst);
    try t.expectEqual(0, store.vector.rhs);
}

test "native vector population reduction counts whole words, and those of a part of them" {
    const t = testing;
    const a = t.allocator;
    // Without the 64th a full word counts for nothing.
    for ([_]u64{ 0xffff_ffff, 63 }) |mask| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "population", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const len = try b.param(1);
        const zero = try b.constU64(0);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const sum = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
        b.switchToBlock(body);
        const x = try b.load64(try b.gep(ptr, i, 8), 0);
        const bits = try b.bitAnd(try portableCount(&b, x), try b.constU64(mask));
        try b.writeVar(1, body, try b.add(sum, bits));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        for ([_]ssa.BlockId{ head, body, exit }) |block| try b.sealBlock(block);
        b.switchToBlock(exit);
        try b.ret(sum);
        _ = try module.addFunction(a, try b.finish());
        _ = try @import("../../../ir/opt.zig").optimizeModuleWithOptions(a, &module, .{ .vectors = true });
        var image = try compileModule(a, &module, .native, .{});
        defer image.deinit(a);
        var vectors: usize = 0;
        for (image.words.items[0..image.code_words]) |word| {
            if (word & 0xffff_fc00 == 0x4e20_5800) vectors += 1;
        }
        try t.expect(vectors != 0);
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            var arena = try @import("../../jit.zig").JitArena.load(a, &image);
            defer arena.deinit();
            const run = try arena.getFn(*const fn ([*]const u64, usize) callconv(.c) u64, 0);
            var words: [35]u64 = @splat(math.maxInt(u64));
            for (&words, 0..) |*word, j| {
                if (j % 3 == 0) word.* = j * 0x0123_4567_89ab;
            }
            var expected: u64 = 0;
            for (0..words.len) |n| {
                try t.expectEqual(expected, run(&words, n));
                expected += @as(u64, @popCount(words[n])) & mask;
            }
        }
    }
}

test "native masked word rotate requires complementary shifts of the same zero-extended word" {
    const t = testing;
    const Case = struct {
        k: u6 = 13,
        reverse: bool = false,
        masked_input: bool = true,
        other: bool = false,
        gap: u6 = 0,
        output: bool = true,
        rotate: bool = true,
    };
    for ([_]Case{
        .{ .k = 1 },
        .{ .k = 31, .reverse = true },
        .{ .masked_input = false, .rotate = false },
        .{ .other = true, .rotate = false },
        .{ .gap = 1, .rotate = false },
        .{ .output = false, .rotate = false },
    }) |case| {
        var module: Module = .{};
        defer module.deinit(t.allocator);
        var b = try ssa.SsaBuilder.init(t.allocator, "rotate", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const low = math.maxInt(u32);
        const mask = try b.constU64(low);
        const src = if (case.masked_input) try b.bitAnd(x, mask) else x;
        const left_k = 32 - case.k + case.gap;
        const right = try b.lsr(src, try b.constU64(case.k));
        const shifted = try b.shl(if (case.other) y else src, try b.constU64(left_k));
        const left = if (case.reverse or !case.output) shifted else try b.bitAnd(shifted, mask);
        const joined = if (case.reverse) try b.bitOr(left, right) else try b.bitOr(right, left);
        try b.ret(if (case.output) try b.bitAnd(joined, mask) else joined);
        _ = try module.addFunction(t.allocator, try b.finish());
        var image = try compileModule(t.allocator, &module, .native, .{});
        defer image.deinit(t.allocator);
        var count: usize = 0;
        for (image.words.items[0..image.code_words]) |word| {
            if (word & 0xffe0_fc00 == enc.rorW(0, 0, @intCast(case.k))) count += 1;
        }
        try t.expectEqual(@as(usize, @intFromBool(case.rotate)), count);
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            const second: u64 = 0xba9876543210fedc;
            for ([_]u64{ 0, 1, 1 << 32, 0xfeedface81234567, math.maxInt(u64) }) |first| {
                const v = if (case.masked_input) first & low else first;
                const value = (v >> case.k) | ((if (case.other) second else v) << left_k);
                try t.expectEqual(
                    if (case.output) value & low else value,
                    try jit.runJitRaw(image.words.items, first, second, 0),
                );
            }
        }
    }
}

test "native FP register bank chains conversions, arithmetic, compare and reinterpret without GPR ping-pong" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ f32, f64 }) |T| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "fp_chain", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hi = try b.createBlock();
        const lo = try b.createBlock();
        b.switchToBlock(entry);
        const ia = try b.param(0);
        const ib = try b.param(1);
        const fa = try b.convertFloat(ia, .f64, false);
        const fb = try b.convertFloat(ib, .f64, true);
        const sa = if (T == f32) try b.convertFloat(fa, .f32, false) else fa;
        const sb = if (T == f32) try b.convertFloat(fb, .f32, false) else fb;
        const prod = try b.fmul(sa, sb);
        const diff = try b.fsub(sa, sb);
        const sum = try b.fadd(prod, diff);
        const bits = try b.reinterpret(sum, .u64);
        const one_bits: u64 = if (T == f32) @as(u32, @bitCast(@as(f32, 1.0))) else @bitCast(@as(f64, 1.0));
        const one = try b.constTyped(if (T == f32) .f32 else .f64, one_bits);
        try b.branch(try b.cmp(.fcmp_lt, prod, one), hi, lo);
        b.switchToBlock(hi);
        try b.ret(bits);
        b.switchToBlock(lo);
        try b.ret(try b.add(bits, try b.constU64(1)));
        _ = try module.addFunction(a, try b.finish());

        var image = try compileModule(a, &module, .native, .{});
        defer image.deinit(a);
        const words = image.words.items[0..image.code_words];
        // No GPR->FP fmov (0x1E27 / 0x9E67) is needed: ucvtf/scvtf/fcvt/fmul/fsub/fadd/fcmp stay in FP regs
        // and 1.0 is materialized via fmov #imm8.
        var gpr_to_fp: usize = 0;
        var fp_imm: usize = 0;
        for (words) |w| {
            if (w & 0x7FBF_FC00 == 0x1E27_0000) gpr_to_fp += 1;
            if (w & 0xFF20_1FE0 == 0x1E20_1000) fp_imm += 1;
        }
        try t.expectEqual(@as(usize, 0), gpr_to_fp);
        try t.expectEqual(@as(usize, 1), fp_imm);
    }
}

test "native FP register bank uses v16..v31 beyond six simultaneous values and encodes all 256 imm8 values" {
    const t = testing;
    const a = t.allocator;
    // Exhaustively verify all 256 AArch64 8-bit FP immediates in both f32 and f64.
    for (0..256) |raw| {
        const imm8: u8 = @intCast(raw);
        const sign: u64 = (imm8 >> 7) & 1;
        const b_bit: u1 = @truncate(imm8 >> 6);
        const rest: u64 = imm8 & 0x3f;
        const f32_bits: u64 = (sign << 31) | (@as(u64, if (b_bit == 1) 0x1f else 0x20) << 25) | (rest << 19);
        const f64_bits: u64 = (sign << 63) | (@as(u64, if (b_bit == 1) 0x0ff else 0x100) << 54) | (rest << 48);
        try t.expectEqual(imm8, enc.encodeFpImm8(f32_bits, true).?);
        try t.expectEqual(imm8, enc.encodeFpImm8(f64_bits, false).?);
    }
    try t.expectEqual(@as(?u8, null), enc.encodeFpImm8(0, true));
    try t.expectEqual(@as(?u8, null), enc.encodeFpImm8(0, false));
    try t.expectEqual(@as(?u8, null), enc.encodeFpImm8(@bitCast(@as(f64, 3.141592653589793)), false));

    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "many_fp", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.convertFloat(try b.param(0), .f64, false);
    const y = try b.convertFloat(try b.param(1), .f64, false);
    const half = try b.constTyped(.f64, @bitCast(@as(f64, 0.5)));
    var vals: [10]ssa.ValueId = undefined;
    for (&vals) |*v| v.* = try b.fmul(x, y);
    var acc = try b.fadd(vals[0], half);
    for (vals[1..]) |v| acc = try b.fadd(acc, v);
    try b.ret(try b.convertFloat(acc, .u64, false));
    _ = try module.addFunction(a, try b.finish());

    var image = try compileModule(a, &module, .native, .{});
    defer image.deinit(a);
    var high_fp: usize = 0;
    for (image.words.items[0..image.code_words]) |w| {
        if (w & 0xFFE0_FC00 == enc.fmulD(0, 0, 0) and (w & 31) >= 16) high_fp += 1;
    }
    try t.expect(high_fp >= 4);
}

fn buildReverseBits(
    b: *ssa.SsaBuilder,
    input: ssa.ValueId,
    comptime Word: type,
    mask_u32: bool,
    skip_last: bool,
) !ssa.ValueId {
    const ones: u64 = math.maxInt(Word);
    const masks = [_]struct { s: u6, m: u64 }{
        .{ .s = 1, .m = 0x5555_5555_5555_5555 & ones },
        .{ .s = 2, .m = 0x3333_3333_3333_3333 & ones },
        .{ .s = 4, .m = 0x0f0f_0f0f_0f0f_0f0f & ones },
        .{ .s = 8, .m = 0x00ff_00ff_00ff_00ff & ones },
        .{ .s = 16, .m = 0x0000_ffff_0000_ffff & ones },
        .{ .s = 32, .m = 0x0000_0000_ffff_ffff },
    };
    const n_stages: usize = if (Word == u32) 5 else 6;
    const start: usize = if (skip_last) 1 else 0;
    var v = input;
    for (masks[start..n_stages]) |stage| {
        const m = try b.constU64(stage.m);
        const s = try b.constU64(stage.s);
        const down = try b.bitAnd(try b.lsr(v, s), m);
        const up = try b.shl(try b.bitAnd(v, m), s);
        v = try b.bitOr(down, up);
        if (Word == u32 and mask_u32) v = try b.bitAnd(v, try b.constU64(ones));
    }
    return v;
}

test "native RBIT lowers 64-bit and 32-bit reverse_bits swap networks and rejects broken stages" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ u64, u32 }) |Word| {
        for ([_]bool{ false, true }) |broken| {
            for ([_]bool{ false, true }) |masked| {
                if (Word == u64 and masked) continue;
                var module: Module = .{};
                defer module.deinit(a);
                var b = try ssa.SsaBuilder.init(a, "rbit_test", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const x = try b.param(0);
                try b.ret(try buildReverseBits(&b, x, Word, masked, broken));
                _ = try module.addFunction(a, try b.finish());

                var image = try compileModule(a, &module, .native, .{});
                defer image.deinit(a);
                const want_op = if (Word == u64) enc.rbit(0, 0) else enc.rbitW(0, 0);
                var count: usize = 0;
                for (image.words.items[0..image.code_words]) |w| {
                    if (w & 0xffff_fc00 == want_op) count += 1;
                }
                try t.expectEqual(@as(usize, @intFromBool(!broken)), count);
                if (!broken and builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
                    for ([_]u64{ 0, 1, 0x8000_0000, 0x1234_5678_9abc_def0, math.maxInt(u64) }) |in| {
                        const expected: u64 = @bitReverse(@as(Word, @truncate(in)));
                        try t.expectEqual(expected, try jit.runJitRaw(image.words.items, in, 0, 0));
                    }
                }
            }
        }
    }
}

test "the bytes of a word in the other order are one REV, and with one pair left in place or one shift turned round are not" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ u64, u32 }) |Word| {
        for ([_]bool{ false, true }) |masked| {
            for ([_]enum { whole, hole, sides }{ .whole, .hole, .sides }) |form| {
                // A mask of all ones is gone before code is made.
                if (Word == u64 and masked) continue;
                const ones: u64 = math.maxInt(Word);
                var module: Module = .{};
                defer module.deinit(a);
                var b = try ssa.SsaBuilder.init(a, "swap_bytes", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var v = try b.param(0);
                const stages = [_]struct { by: u64, mask: u64 }{
                    .{ .by = 8, .mask = 0x00ff_00ff_00ff_00ff },
                    .{ .by = 16, .mask = 0x0000_ffff_0000_ffff },
                    .{ .by = 32, .mask = 0xffff_ffff },
                };
                for (stages[0..if (Word == u64) 3 else 2]) |stage| {
                    // A mask with a hole keeps one byte out of the exchange.
                    const hole: u64 = if (form == .hole and stage.by == 8) 0xff else 0;
                    const mask = try b.constU64(stage.mask & ones & ~hole);
                    const by = try b.constU64(stage.by);
                    // A number that is moved by the word is no word that is moved by a number.
                    v = try b.bitOr(
                        try b.bitAnd(try b.lsr(v, by), mask),
                        if (form == .sides and stage.by == @bitSizeOf(Word) / 2)
                            try b.shl(by, v)
                        else
                            try b.shl(try b.bitAnd(v, mask), by),
                    );
                    if (masked) v = try b.bitAnd(v, try b.constU64(ones));
                }
                try b.ret(v);
                _ = try module.addFunction(a, try b.finish());

                var image = try compileModule(a, &module, .native, .{});
                defer image.deinit(a);
                const want = if (Word == u64) enc.rev(0, 0) else enc.revW(0, 0);
                var count: usize = 0;
                for (image.words.items[0..image.code_words]) |w| count += @intFromBool(w & 0xffff_fc00 == want);
                try t.expectEqual(@as(usize, @intFromBool(form == .whole)), count);
                if (form != .hole and builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
                    for ([_]u64{ 0, 1, 0x8000_0000, 0x1234_5678_9abc_def0, math.maxInt(u64) }) |in| {
                        const got = try jit.runJitRaw(image.words.items, in, 0, 0);
                        if (form == .whole) {
                            try t.expectEqual(@as(u64, @byteSwap(@as(Word, @truncate(in)))), got);
                        } else if (in == 0) {
                            try t.expectEqual(@bitSizeOf(Word) / 2, got);
                        }
                    }
                }
            }
        }
    }
}

test "native CLZ matches smear after simplifying (x | 1) >> 1 to x >> 1" {
    const t = testing;
    const a = t.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "clz_or1", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const or1 = try b.bitOr(x, try b.constU64(1));
    var v = try b.bitOr(or1, try b.lsr(x, try b.constU64(1)));
    inline for (.{ 2, 4, 8, 16, 32 }) |k| {
        v = try b.bitOr(v, try b.lsr(v, try b.constU64(k)));
    }
    var n = try b.bitXor(v, try b.constU64(math.maxInt(u64)));
    n = try b.sub(n, try b.bitAnd(try b.lsr(n, try b.constU64(1)), try b.constU64(0x5555_5555_5555_5555)));
    n = try b.add(
        try b.bitAnd(n, try b.constU64(0x3333_3333_3333_3333)),
        try b.bitAnd(try b.lsr(n, try b.constU64(2)), try b.constU64(0x3333_3333_3333_3333)),
    );
    n = try b.bitAnd(try b.add(n, try b.lsr(n, try b.constU64(4))), try b.constU64(0x0f0f_0f0f_0f0f_0f0f));
    try b.ret(try b.lsr(try b.mul(n, try b.constU64(0x0101_0101_0101_0101)), try b.constU64(56)));
    _ = try module.addFunction(a, try b.finish());

    var image = try compileModule(a, &module, .native, .{});
    defer image.deinit(a);
    var clz_count: usize = 0;
    for (image.words.items[0..image.code_words]) |w| {
        if (w & 0xffff_fc00 == enc.clz(0, 0)) clz_count += 1;
    }
    try t.expectEqual(@as(usize, 1), clz_count);
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        for ([_]u64{ 0, 1, 2, 0x80, 0x1000_0000, math.maxInt(u64) }) |in| {
            try t.expectEqual(@as(u64, @clz(in | 1)), try jit.runJitRaw(image.words.items, in, 0, 0));
        }
    }
}

test "u16 byte swap emits rev16 alone for load16 and rev16 plus mask for arbitrary u64" {
    const t = testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |from_load| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "swap16", &.{if (from_load) .ptr else .u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = if (from_load) try b.load16(try b.param(0), 0) else try b.param(0);
        const down_in = if (from_load) src else try b.bitAnd(src, try b.constU64(0xffff));
        const res = try b.bitOr(
            try b.lsr(down_in, try b.constU64(8)),
            try b.shl(try b.bitAnd(src, try b.constU64(0xff)), try b.constU64(8)),
        );
        try b.ret(res);
        _ = try module.addFunction(a, try b.finish());

        var image = try compileModule(a, &module, .native, .{});
        defer image.deinit(a);
        var rev16_count: usize = 0;
        var mask16_count: usize = 0;
        for (image.words.items[0..image.code_words]) |w| {
            if (w & 0xffff_fc00 == enc.rev16W(0, 0)) rev16_count += 1;
            if (w & 0xffff_fc00 == enc.andHalfW(0, 0)) mask16_count += 1;
        }
        try t.expectEqual(@as(usize, 1), rev16_count);
        try t.expectEqual(@as(usize, @intFromBool(!from_load)), mask16_count);
    }
}

test "vf32_to_f64_lo and vf32_to_f64_hi emit fcvtl and fcvtl2 and pass regalloc_check" {
    const t = testing;
    const a = t.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "widen_neon", &.{ .ptr, .ptr }, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const src = try b.param(0);
    const dst = try b.param(1);
    const v = try b.load128(.f32x4, src, 0);
    try b.store128(dst, try b.v128(.vf32_to_f64_lo, v, ssa.NONE), 0);
    try b.store128(dst, try b.v128(.vf32_to_f64_hi, v, ssa.NONE), 16);
    try b.ret(ssa.NONE);
    _ = try module.addFunction(a, try b.finish());

    var image = try compileModule(a, &module, .native, .{});
    defer image.deinit(a);
    var fcvtl_count: usize = 0;
    var fcvtl2_count: usize = 0;
    for (image.words.items[0..image.code_words]) |w| {
        if (w & 0xffff_fc00 == 0x0e61_7800) fcvtl_count += 1;
        if (w & 0xffff_fc00 == 0x4e61_7800) fcvtl2_count += 1;
    }
    try t.expectEqual(@as(usize, 1), fcvtl_count);
    try t.expectEqual(@as(usize, 1), fcvtl2_count);
}
