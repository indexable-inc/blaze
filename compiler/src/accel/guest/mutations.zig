//! Check accepted single-bit changes separately by architectural instruction
//! class. Never execute mutants to decide whether they are safe.
const std = @import("std");
const t = std.testing;
const verify = @import("verify.zig").check;
const sfi = @import("../in_daemon_sfi.zig");

fn writable(r: u5) bool {
    return switch (r) {
        0...17, 19...22, 29 => true,
        else => false,
    };
}

fn harmless(words: []const u32, body: usize, i: usize) !void {
    const w = words[i];
    const d: u5 = @truncate(w);
    if (i >= body) {
        // Only the branch at the end of a watchdog may change.
        try t.expectEqual(6, (i - body) % 7);
        try t.expectEqual(5, w >> 26);
        const offset: i26 = @truncate(@as(i32, @bitCast(w)));
        const target = @as(i64, @intCast(i)) + offset;
        try t.expect(target >= 0 and target < body);
        return;
    }
    // The only indirect transfers use immutable host gates.
    if (w == 0xd63f0320 or w == 0xd61f0300) return;
    switch (w >> 25 & 15) {
        4, 6, 12, 14 => {
            // Single integer transfer, unsigned word index, no writeback.
            try t.expectEqual(0b111000001, w >> 21 & 0x1fd);
            try t.expectEqual(0b010010, w >> 10 & 63);
            try t.expectEqual(26, w >> 5 & 31);
            try t.expect(d == 31 or writable(d));
        },
        10, 11 => {
            // A changed branch must stay forward, landing outside thunk interiors.
            const direct = w >> 26 == 5;
            try t.expect(direct or w >> 24 == 0x54 or w >> 25 & 63 == 26);
            const delta: i32 = if (direct) @as(i26, @truncate(@as(i32, @bitCast(w)))) else @as(i19, @truncate(@as(i32, @bitCast(w)) >> 5));
            try t.expect(delta > 0);
            const target = i + @as(usize, @intCast(delta));
            try t.expect(target < words.len and (target < body or (target - body) % 7 == 0));
        },
        8, 9, 5, 13 => {
            // Data processing writes just Rd. Register 31 must discard the
            // result, never name SP in a non-flag-setting immediate form.
            try t.expect(writable(d) or (d == 31 and (w >> 25 & 7 == 5 or w >> 29 & 1 == 1)));
        },
        else => return error.UnexpectedAcceptedMutation,
    }
}

pub fn check(a: std.mem.Allocator, words: []const u32) !void {
    var engine = try sfi.SfiEngine.init(.batch);
    defer engine.deinit();
    engine.guest.ctx.strict = 2;
    const bytes = try engine.prepareBatch(words);
    const copy = try a.dupe(u32, engine.staging[0 .. bytes / 4]);
    defer a.free(copy);
    for (copy, 0..) |*w, i| for (0..32) |bit| {
        const mask = @as(u32, 1) << @intCast(bit);
        w.* ^= mask;
        defer w.* ^= mask;
        verify(copy, words.len, true, true) catch continue;
        try harmless(copy, words.len, i);
    };
}
