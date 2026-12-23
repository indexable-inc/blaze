//! Streaming scans of contiguous bytes. Keep short inputs out of streaming mode.
const std = @import("std");
const builtin = @import("builtin");
const apple = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const threshold = 16 * 1024;

fn wide() bool {
    if (comptime !apple) return false;
    if (!@import("../cpu_features.zig").native().sme2) return false;
    // RDSVL X9, #1 reads this thread's streaming width without entering SM.
    return asm volatile (".inst 0x04bf5829"
        : [bytes] "={x9}" (-> usize),
    ) == 64;
}

pub fn count(data: []const u8, byte: u8) usize {
    if (apple and data.len >= threshold and wide()) {
        const groups = data.len / 256;
        return full(data.ptr, groups, byte) + std.mem.countScalar(u8, data[groups * 256 ..], byte);
    }
    return std.mem.countScalar(u8, data, byte);
}

// SMSTART and SMSTOP clear every vector register, including the preserved D8..15.
const streaming: std.lang.assembly.Clobbers = if (!apple) .{} else blk: {
    @setEvalBranchQuota(100000);
    var regs: std.lang.assembly.Clobbers = .{
        .x9 = true,
        .x10 = true,
        .x11 = true,
        .x12 = true,
        .x13 = true,
        .x14 = true,
        .x15 = true,
        .nzcv = true,
        .memory = true,
    };
    if (builtin.cpu.has(.aarch64, .sve)) {
        for (0..16) |i| @field(regs, std.fmt.comptimePrint("p{d}", .{i})) = true;
        for (0..32) |i| @field(regs, std.fmt.comptimePrint("z{d}", .{i})) = true;
    } else {
        for (0..32) |i| @field(regs, std.fmt.comptimePrint("v{d}", .{i})) = true;
    }
    break :blk regs;
};

// Four complete 64-byte vectors per group. Count in separate 64-bit registers
// so neither long runs nor the final reduction can overflow.
noinline fn full(ptr: [*]const u8, groups: usize, byte: u8) usize {
    return asm volatile (
        \\.arch_extension sme2
        \\mov x9, %[src]
        \\mov x10, %[groups]
        \\mov x15, %[needle]
        \\mov x11, #0
        \\mov x12, #0
        \\mov x13, #0
        \\mov x14, #0
        \\smstart sm
        \\ptrue p0.b
        \\ptrue pn8.b
        \\dup z4.b, w15
        \\1:
        \\ld1b {z0.b-z3.b}, pn8/z, [x9]
        \\add x9, x9, #256
        \\cmpeq p1.b, p0/z, z0.b, z4.b
        \\cmpeq p2.b, p0/z, z1.b, z4.b
        \\cmpeq p3.b, p0/z, z2.b, z4.b
        \\cmpeq p4.b, p0/z, z3.b, z4.b
        \\incp x11, p1.b
        \\incp x12, p2.b
        \\incp x13, p3.b
        \\incp x14, p4.b
        \\subs x10, x10, #1
        \\b.ne 1b
        \\smstop sm
        \\add x11, x11, x12
        \\add x13, x13, x14
        \\add %[total], x11, x13
        : [total] "=r" (-> usize),
        : [src] "r" (ptr),
          [groups] "r" (groups),
          [needle] "r" (@as(usize, byte)),
        : streaming);
}

test "accel.SME2 byte counts match scalar for every tail and misalignment" {
    const t = std.testing;
    var storage: [threshold + 256 + 64]u8 align(64) = undefined;
    for (&storage, 0..) |*v, i| v.* = @truncate(i * 37 + i / 113);
    for (0..256) |tail| {
        const byte: u8 = @intCast(tail);
        const start = tail % 64;
        const input = storage[start..][0 .. threshold + tail];
        var expected: usize = 0;
        for (input) |v| expected += @intFromBool(v == byte);
        try t.expectEqual(expected, count(input, byte));
    }
    @memset(&storage, 255);
    for ([_]usize{ 0, 1, threshold - 1, threshold, threshold + 1, storage.len }) |n| {
        try t.expectEqual(n, count(storage[0..n], 255));
        try t.expectEqual(0, count(storage[0..n], 0));
    }
}

test "accel.SME2 source scan against the portable counter" {
    if (!wide()) return error.SkipZigTest;
    const t = std.testing;
    var text: [64 * 1024]u8 = undefined;
    for (&text, 0..) |*v, i| v.* = if (i % 71 == 0) '\n' else 'a';
    const now = @import("platform.zig").now;
    var rates: [2]f64 = undefined;
    inline for (.{ false, true }, 0..) |streaming_mode, i| {
        const start = now();
        for (0..512) |j| {
            const input = text[0 .. text.len - (j & 63)];
            const actual = if (streaming_mode) count(input, '\n') else std.mem.countScalar(u8, input, '\n');
            try t.expectEqual((input.len + 70) / 71, actual);
        }
        rates[i] = @as(f64, @floatFromInt((text.len * 64 - 63 * 32) * 8)) / @as(f64, @floatFromInt(now() - start));
    }
    std.debug.print("64 KiB source line count: portable {d:.2} GB/s, SME2 {d:.2} GB/s\n", .{ rates[0], rates[1] });
}
