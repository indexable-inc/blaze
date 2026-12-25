const std = @import("std");
const t = std.testing;
const l = @import("../../accel/pmull_lexer.zig");
const Builder = @import("../../accel/inproc_sfi_exec.zig").SfiBuilder;
const s = @import("in_daemon_sfi.zig");

test "prefix XOR basis and exhaustive repeated 16-bit patterns with both escape carries" {
    for (0..64) |i| {
        const b = @as(u64, 1) << @intCast(i);
        try t.expectEqual(0 -% b, l.prefixXor(b));
    }
    for (0..65536) |v| {
        const x = v * 0x0001000100010001;
        for ([_]bool{ false, true }) |initial| {
            var run = initial;
            var mask: u64 = 0;
            var prefix: u64 = 0;
            var odd = false;
            for (0..64) |i| {
                const b = @as(u64, 1) << @intCast(i);
                if (run) mask |= b;
                run = x & b != 0 and !run;
                odd = odd != (x & b != 0);
                if (odd) prefix |= b;
            }
            var carry = initial;
            try t.expectEqual(prefix, l.prefixXor(x));
            try t.expectEqual(mask, l.escaped(x, &carry));
            try t.expectEqual(run, carry);
        }
    }
}

fn reject(words: []const u32) !void {
    s.verify(.capabilities, words) catch return;
    return error.UnexpectedAcceptance;
}

test "SFI rejects forbidden instructions and invalid control flow" {
    try reject(&.{});
    try reject(&.{0xd2800000});
    try reject(&.{0xd63f0320});
    for ([_]u32{
        0xd4000001, 0xd4000002, 0xd4000003, 0xd4200000, 0xd4400000,
        0xd61f0000, 0xd63f0000, 0xd65f03c0, 0xf9400000, 0xf9000000,
        0x14000002, 0x17ffffff, 0x34000040, 0x35000040, 0x54000040,
        0xffffffff,
    }) |w| try reject(&.{ w, 0xd61f0300 });
    for ([_]u32{ 18, 24, 25, 26, 27, 28, 29, 30, 31 }) |r| try reject(&.{ 0xd2800000 | r, 0xd61f0300 });
    try s.verify(.capabilities, &.{ 0x14000001, 0x34000020, 0x35000020, 0x54000020, 0xd61f0300 });
}

test "capture, reset window, clock, exit and denial" {
    if (!s.supported) return error.SkipZigTest;
    var storage: [16]u32 = undefined;
    var b = Builder{ .storage = &storage };
    try b.movz(1, 0);
    try b.movz(2, 1);
    try b.cap(.write_stdout);
    try b.movz(1, 37);
    try b.cap(.exit_code);
    try b.movz(0, 99);
    try b.exit();
    var h = try s.loadGuest(b.words());
    defer h.deinit();
    h.heap()[0] = 'Z';
    const first = try s.invoke(&h, 5, 0);
    try t.expectEqualStrings("Z", first.stdout);
    try t.expectEqual(37, first.exit_code);
    const second = try s.invoke(&h, 5, 4096);
    try t.expectEqualStrings("\x00", second.stdout);
    const denied = try s.invoke(&h, 0, 4096);
    try t.expectEqual(0, denied.stdout.len);
    try t.expectEqual(99, denied.exit_code);
    var clock = Builder{ .storage = &storage };
    try clock.cap(.clock_ns);
    try clock.exit();
    var c = try s.loadGuest(clock.words());
    defer c.deinit();
    try t.expectEqual(std.math.maxInt(u64), (try s.invoke(&c, 0, 4096)).value);
    const start = (try s.invoke(&c, 2, 4096)).value;
    try t.expect(start > 0 and (try s.invoke(&c, 2, 4096)).value >= start);
}

fn runOnce(words: []const u32, caps: u32) !i32 {
    var h = try s.loadGuest(words);
    defer h.deinit();
    return (try s.invoke(&h, caps, 65536)).exit_code;
}

test "indexed store and load, out-of-range capture" {
    if (!s.supported) return error.SkipZigTest;
    var storage: [16]u32 = undefined;
    var b = Builder{ .storage = &storage };
    try b.storeByte(7, 42);
    try b.loadByte(0, 4);
    try b.exit();
    try t.expectEqual(42, try runOnce(b.words(), 0));
    var write = Builder{ .storage = &storage };
    try write.movz(1, 65535);
    try write.movz(2, 2);
    try write.cap(.write_stdout);
    try write.exit();
    try t.expectEqual(-1, try runOnce(write.words(), 1));
}
