//! What stays of a source file's text: enough for the line and column of each byte. The bytes themselves are read again
//! by the few that show them.
const std = @import("std");
const Near = @import("../../store/near.zig").Near;
const A = std.mem.Allocator;
const Str = []const u8;
const mem = std.mem;

pub const Text = struct {
    pub const unsaved = .{ "bytes", "placed" };

    file: Str,
    len: u32,
    /// Null once the crate comes out of an image.
    bytes: ?Str = null,
    /// Where each line starts.
    lines: []const u32,
    /// The bytes that continue a character.
    rest: []const u32,
    /// Set once somebody but those of `Crate.lines` asked for a line or column, so an answer can follow from where a
    /// token stands. Null in an image.
    placed: ?*std.atomic.Value(bool) = null,
    /// For `splice.zig`: no edit can be put in, and what its comments on items say.
    fixed: bool = false,
    docs: u64 = 0,

    pub fn of(a: A, file: Str, bytes: Str) (A.Error || error{SourceTooLarge})!Text {
        const len = std.math.cast(u32, bytes.len) orelse return error.SourceTooLarge;
        const lines = try a.alloc(u32, 1 + @import("../../accel/sme.zig").count(bytes, '\n'));
        lines[0] = 0;
        var at: usize = 0;
        for (lines[1..]) |*start| {
            at = mem.findScalarPos(u8, bytes, at, '\n').? + 1;
            start.* = @intCast(at);
        }
        var rest: std.ArrayList(u32) = .empty;
        const wide = 64;
        var i: usize = 0;
        while (i < bytes.len) {
            if (bytes.len - i >= wide) {
                const block: @Vector(wide, u8) = bytes[i..][0..wide].*;
                if (@reduce(.Or, block) < 0x80) {
                    i += wide;
                    continue;
                }
            }
            const end = @min(bytes.len, i + wide);
            while (i < end) : (i += 1) if (bytes[i] & 0xc0 == 0x80) try rest.append(a, @intCast(i));
        }
        const placed = try a.create(std.atomic.Value(bool));
        placed.* = .init(false);
        return .{
            .file = file,
            .len = len,
            .bytes = bytes,
            .lines = lines,
            .rest = try rest.toOwnedSlice(a),
            .placed = placed,
        };
    }

    /// Hashes all that the line and column of each token are computed from. `starts` has the first byte of each.
    pub fn hashPlaces(t: *const Text, starts: *const Near, h: anytype) void {
        h.update(mem.asBytes(&[_]u64{ t.len, t.lines.len, t.rest.len, starts.len() }));
        h.update(mem.sliceAsBytes(t.lines));
        h.update(mem.sliceAsBytes(t.rest));
        for (0..starts.len()) |i| h.update(mem.asBytes(&starts.at(i)));
    }

    /// How many of `list`, which rises, are at most `at`.
    fn upTo(list: []const u32, at: u32) usize {
        return std.sort.upperBound(u32, list, at, struct {
            fn order(want: u32, x: u32) std.math.Order {
                return std.math.order(want, x);
            }
        }.order);
    }

    /// From 1.
    pub fn line(t: *const Text, offset: u32) u32 {
        if (t.placed) |placed| placed.store(true, .monotonic);
        return @intCast(upTo(t.lines, offset));
    }

    pub const At = struct { line: u32, column: u32 };

    /// Both from 1; columns count characters.
    pub fn place(t: *const Text, offset: u32) At {
        if (t.placed) |placed| placed.store(true, .monotonic);
        return t.noted(offset);
    }

    /// `place` for one who notes in `Crate.lines` that it asked.
    pub fn noted(t: *const Text, offset: u32) At {
        const n: u32 = @intCast(upTo(t.lines, offset));
        const start = t.lines[n - 1];
        const before = if (t.rest.len == 0) 0 else upTo(t.rest, offset -| 1) - upTo(t.rest, start -| 1);
        return .{ .line = n, .column = @intCast(1 + (offset - start) - if (offset == start) 0 else before) };
    }

    /// The bytes. `a` holds them when they are read again.
    pub fn read(t: *const Text, a: A, from: @import("modules.zig").Read) anyerror!Str {
        if (t.bytes) |bytes| return bytes;
        const bytes = try from(a, t.file);
        return if (bytes.len == t.len) bytes else error.SourceChanged;
    }
};

test "rust.names source line offsets across streaming blocks and an incomplete tail" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var bytes: [32769]u8 = @splat('x');
    for ([_]usize{ 0, 63, 64, 127, 128, 191, 192, 255, 256, 16383, 16384, 32767, 32768 }) |i| bytes[i] = '\n';
    const text = try Text.of(arena.allocator(), "f", &bytes);
    try t.expectEqualSlices(
        u32,
        &.{ 0, 1, 64, 65, 128, 129, 192, 193, 256, 257, 16384, 16385, 32768, 32769 },
        text.lines,
    );
}

test "rust.names the text of a file gives the line and column of any offset" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const long = &@as([70]u8, @splat('x')) ++ "\u{e9}\n" ++ &@as([130]u8, @splat('y')) ++ "\u{1f600}\u{e9}";
    for ([_]Str{ "a\nb\u{e9}c\n\n\u{1f600}d", "\n\nx", "", "\u{e9}", long }) |bytes| {
        const text = try Text.of(arena.allocator(), "f", bytes);
        var line: u32 = 1;
        var column: u32 = 1;
        for (0..bytes.len + 1) |i| {
            if (i == bytes.len or bytes[i] & 0xc0 != 0x80) {
                const at = text.place(@intCast(i));
                try t.expectEqual(line, at.line);
                try t.expectEqual(column, at.column);
            }
            if (i == bytes.len) break;
            if (bytes[i] == '\n') {
                line += 1;
                column = 1;
            } else if (i + 1 == bytes.len or bytes[i + 1] & 0xc0 != 0x80) column += 1;
        }
    }
    const Again = struct {
        fn read(_: A, file: Str) anyerror!Str {
            return file;
        }
    };
    var text = try Text.of(arena.allocator(), "four", "1234");
    try t.expectEqualStrings("1234", try text.read(t.allocator, Again.read));
    text.bytes = null;
    try t.expectEqualStrings("four", try text.read(t.allocator, Again.read));
    text.len = 5;
    try t.expectError(error.SourceChanged, text.read(t.allocator, Again.read));
}
