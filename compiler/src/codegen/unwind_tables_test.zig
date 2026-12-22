//! Reads the tables as the unwinder and Rust's personality do, with code of its own.
const std = @import("std");
const tables = @import("unwind_tables.zig");
const macho = @import("macho_unwind.zig");
const t = std.testing;

const Reader = struct {
    b: []const u8,
    at: usize,
    fn byte(r: *Reader) u8 {
        defer r.at += 1;
        return r.b[r.at];
    }
    fn word(r: *Reader) u32 {
        defer r.at += 4;
        return std.mem.readInt(u32, r.b[r.at..][0..4], .little);
    }
    fn relative(r: *Reader) usize {
        const from: i64 = @intCast(r.at);
        return @intCast(from + @as(i32, @bitCast(r.word())));
    }
    fn uleb(r: *Reader) u64 {
        var out: u64 = 0;
        var shift: u6 = 0;
        while (true) : (shift += 7) {
            const b = r.byte();
            out |= @as(u64, b & 0x7f) << shift;
            if (b & 0x80 == 0) return out;
        }
    }
};

const Found = struct { lsda: ?usize, personality: ?usize, size: u64, saved: [32]?u64 };

/// The entry at `at` of `.eh_frame`, checked to belong to `start..end`.
fn frame(image: []const u8, at: usize, start: usize, end: usize) !Found {
    var r: Reader = .{ .b = image, .at = at };
    const stop = r.word() + r.at;
    const back = r.at;
    var cie: Reader = .{ .b = image, .at = back - r.word() };
    var out: Found = .{ .lsda = null, .personality = null, .size = 0, .saved = @splat(null) };
    _ = cie.word();
    try t.expectEqual(0, cie.word());
    try t.expectEqual(1, cie.byte());
    const augmentation = std.mem.sliceTo(image[cie.at..], 0);
    cie.at += augmentation.len + 1;
    try t.expectEqual(1, cie.uleb());
    try t.expectEqual(0x78, cie.byte());
    try t.expectEqual(30, cie.byte());
    _ = cie.uleb();
    for (augmentation[1..]) |c| switch (c) {
        'P' => {
            try t.expectEqual(0x1b, cie.byte());
            out.personality = cie.relative();
        },
        'L', 'R' => try t.expectEqual(0x1b, cie.byte()),
        else => return error.Augmentation,
    };
    try t.expectEqual(start, r.relative());
    try t.expectEqual(end - start, r.word());
    const extra = r.uleb();
    const rules = r.at + extra;
    if (augmentation.len == 4) out.lsda = r.relative();
    try t.expectEqual(rules, r.at);
    while (r.at < stop) switch (r.byte()) {
        0 => {},
        0x0c => {
            try t.expectEqual(29, r.uleb());
            out.size = r.uleb();
        },
        0x80...0xbf => |op| out.saved[op & 0x3f] = r.uleb() * 8,
        else => return error.Rule,
    };
    try t.expectEqual(stop, r.at);
    return out;
}

/// What the personality does at `ip`, an offset in the function: its search, which ends the program at a gap.
const Answer = union(enum) { terminate, pass, cleanup: u64, catches: u64 };
fn lookup(image: []const u8, lsda: usize, ip: u64) !Answer {
    var r: Reader = .{ .b = image, .at = lsda };
    try t.expectEqual(0xff, r.byte());
    try t.expectEqual(0xff, r.byte());
    try t.expectEqual(1, r.byte());
    const size = r.uleb();
    const actions = r.at + size;
    while (r.at < actions) {
        const start = r.uleb();
        const len = r.uleb();
        const pad = r.uleb();
        const action = r.uleb();
        if (ip < start) return .terminate;
        if (ip >= start + len) continue;
        if (pad == 0) return .pass;
        if (action == 0) return .{ .cleanup = pad };
        try t.expectEqual(1, image[actions + action - 1]);
        return .{ .catches = pad };
    }
    return .terminate;
}

/// The hint for `at`, found by halves as the system does.
fn indexed(info: []const u8, at: u32) ?u32 {
    const w = struct {
        fn f(b: []const u8, o: usize) u32 {
            return std.mem.readInt(u32, b[o..][0..4], .little);
        }
    }.f;
    const index = w(info, 20);
    const n = w(info, 24);
    var page: usize = 0;
    while (page + 1 < n and w(info, index + (page + 1) * 12) <= at) page += 1;
    if (page + 1 == n) return null;
    const second = w(info, index + page * 12 + 4);
    const count = std.mem.readInt(u16, info[second + 6 ..][0..2], .little);
    var low: usize = 0;
    var high: usize = count;
    while (high - low > 1) {
        const mid = (low + high) / 2;
        if (w(info, second + 8 + mid * 8) <= at) low = mid else high = mid;
    }
    const code = w(info, second + 8 + low * 8 + 4);
    return if (code == 0) null else code & 0xff_ffff;
}

test "rust.code unwind tables lead every address of a call to its frame and its pad" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const code = 0x1000;
    // Enough functions for several pages of the index and for numbers of two and three bytes.
    const functions = try a.alloc(tables.Function, 1300);
    var at: u32 = 0;
    for (functions, 0..) |*f, i| {
        const words: u32 = if (i % 97 == 5) 0 else @intCast(4 + i * 31 % 400 * @as(usize, if (i % 50 == 0) 60 else 1));
        f.* = .{ .start = at, .end = at + words * 4, .frame = null };
        at = f.end;
        if (words == 0 or i % 5 > 2) continue;
        const own = try a.create(tables.Frame);
        own.* = .{ .base = 29, .size = @intCast(16 + i % 300 * 16) };
        own.save(29, 0);
        own.save(30, 8);
        if (own.size >= 32) own.save(19, 16);
        f.frame = own;
        if (i % 5 != 1) continue;
        var list: std.ArrayList(@import("common.zig").Landing) = .empty;
        // The first call returns after one unit, the last as the function ends, and two follow each other.
        for ([_]u32{ 1, 2, words / 2 + 1, words }, 0..) |returns, k| {
            if (list.items.len != 0 and returns <= list.getLast().returns) continue;
            try list.append(a, .{ .returns = returns, .pad = 1 + returns % (words - 1), .catches = k % 2 == i % 2 });
        }
        f.landings = list.items;
    }
    var bytes: std.ArrayListUnmanaged(u8) = .empty;
    const made = try tables.write(a, &bytes, at, .arm, functions[1].start, functions);
    try t.expect(made.pads);
    try t.expectEqual(at + bytes.items.len, made.frames + made.len);
    const image = try a.alloc(u8, at + bytes.items.len);
    @memset(image[0..at], 0);
    @memcpy(image[at..], bytes.items);
    const info = try a.alloc(u8, @intCast(macho.size(&made)));
    macho.write(&made, info, code, code + at);

    for (functions) |f| {
        for ([_]u32{ f.start, f.end -| 1 }) |ip| {
            if (f.start == f.end) continue;
            const hint = indexed(info, code + ip) orelse {
                try t.expect(f.frame == null);
                continue;
            };
            const got = try frame(image, made.frames + hint, f.start, f.end);
            const want = f.frame.?;
            try t.expectEqual(want.size, got.size);
            try t.expectEqual(want.size, got.saved[29]);
            try t.expectEqual(want.size - 8, got.saved[30]);
            try t.expectEqual(if (want.size >= 32) @as(?u64, want.size - 16) else null, got.saved[19]);
            try t.expectEqual(f.landings.len != 0, got.lsda != null);
            const lsda = got.lsda orelse continue;
            try t.expectEqual(functions[1].start, got.personality);
            var next: usize = 0;
            var word: u32 = 1;
            while (word * 4 <= f.end - f.start) : (word += 1) {
                const answer = try lookup(image, lsda, word * 4 - 1);
                if (next == f.landings.len or f.landings[next].returns != word) {
                    try t.expectEqual(Answer.pass, answer);
                    continue;
                }
                const l = f.landings[next];
                next += 1;
                try t.expectEqual(if (l.catches) Answer{ .catches = l.pad * 4 } else Answer{ .cleanup = l.pad * 4 }, answer);
            }
            try t.expectEqual(f.landings.len, next);
        }
    }
    try t.expectEqual(null, indexed(info, code + at));

    // A pad that the personality would read as none, a return outside the function, and pads without a frame.
    const frame_: tables.Frame = .{ .base = 29, .size = 16 };
    for ([_]tables.Function{
        .{ .start = 0, .end = 16, .frame = &frame_, .landings = &.{.{ .returns = 1, .pad = 0, .catches = false }} },
        .{ .start = 0, .end = 16, .frame = &frame_, .landings = &.{.{ .returns = 5, .pad = 1, .catches = false }} },
        .{ .start = 0, .end = 16, .frame = &frame_, .landings = &.{ .{ .returns = 2, .pad = 1, .catches = false }, .{ .returns = 2, .pad = 3, .catches = false } } },
        .{ .start = 0, .end = 16, .frame = null, .landings = &.{.{ .returns = 1, .pad = 2, .catches = false }} },
    }) |bad| {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        try t.expectError(error.InvalidLanding, tables.write(a, &out, 16, .arm, 0, &.{bad}));
    }
}
