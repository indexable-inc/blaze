//! Which closures of the checked body an answer read, and when each of them learned something last.
//! A set is a number, equal for equal sets, so an answer keeps it in a word however many closures the body has.
const std = @import("std");
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;

pub const Set = enum(u32) {
    none = 0,
    /// Of an answer that depends on more than closures.
    unknown = std.math.maxInt(u32),
    _,
};

pub const Learned = struct {
    const Row = struct {
        from: u32,
        len: u32,
        /// The last change among the members, as of revision `at`.
        last: u64 = 0,
        at: u64 = 0,
    };
    const Pair = packed struct(u64) { x: u32, y: u32 };

    revision: u64 = 1,
    /// By closure, in the order in which they were first named.
    members: std.array_hash_map.Auto(Def, struct { changed: u64, alone: Set }) = .empty,
    /// A bit for each closure. The last word of a set is not 0.
    words: std.ArrayList(u64) = .empty,
    /// The row of set `i + 1`.
    rows: std.ArrayList(Row) = .empty,
    known: std.HashMapUnmanaged(u32, void, ByRow, std.hash_map.default_max_load_percentage) = .empty,
    joined: std.hash_map.AutoHashMapUnmanaged(Pair, Set) = .empty,

    const ByRow = struct {
        of: *const Learned,

        pub fn hash(c: ByRow, row: u32) u64 {
            return ByWords.hash(.{ .of = c.of }, c.of.bits(row));
        }

        pub fn eql(_: ByRow, x: u32, y: u32) bool {
            return x == y;
        }
    };
    const ByWords = struct {
        of: *const Learned,

        pub fn hash(_: ByWords, w: []const u64) u64 {
            return std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(w));
        }

        pub fn eql(c: ByWords, w: []const u64, row: u32) bool {
            return std.mem.eql(u64, w, c.of.bits(row));
        }
    };

    pub fn deinit(l: *Learned, a: A) void {
        l.members.deinit(a);
        l.words.deinit(a);
        l.rows.deinit(a);
        l.known.deinit(a);
        l.joined.deinit(a);
    }

    fn bits(l: *const Learned, row: u32) []const u64 {
        const r = l.rows.items[row];
        return l.words.items[r.from..][0..r.len];
    }

    pub fn only(l: *Learned, a: A, d: Def) A.Error!Set {
        if (l.members.get(d)) |m| return m.alone;
        const i = l.members.count();
        try l.members.ensureUnusedCapacity(a, 1);
        const from = l.words.items.len;
        try l.words.appendNTimes(a, 0, i / 64 + 1);
        l.words.items[from + i / 64] = @as(u64, 1) << @intCast(i % 64);
        const alone = try l.set(a, from);
        l.members.putAssumeCapacity(d, .{ .changed = 0, .alone = alone });
        return alone;
    }

    pub fn join(l: *Learned, a: A, x: Set, y: Set) A.Error!Set {
        if (x == y or y == .none or x == .unknown) return x;
        if (x == .none or y == .unknown) return y;
        const p: Pair = .{ .x = @min(@backingInt(x), @backingInt(y)), .y = @max(@backingInt(x), @backingInt(y)) };
        if (l.joined.get(p)) |found| return found;
        const from = l.words.items.len;
        const n = @max(l.rows.items[p.x - 1].len, l.rows.items[p.y - 1].len);
        try l.words.appendNTimes(a, 0, n);
        const out = l.words.items[from..];
        for ([_]u32{ p.x, p.y }) |s| {
            for (out[0..l.rows.items[s - 1].len], l.bits(s - 1)) |*o, w| {
                o.* |= w;
            }
        }
        const made = try l.set(a, from);
        try l.joined.put(a, p, made);
        return made;
    }

    /// The set whose words are the last ones, from `from` on. They stay only if it is new.
    fn set(l: *Learned, a: A, from: usize) A.Error!Set {
        const w = l.words.items[from..];
        try l.rows.ensureUnusedCapacity(a, 1);
        const found = try l.known.getOrPutContextAdapted(a, @as([]const u64, w), ByWords{ .of = l }, .{ .of = l });
        if (found.found_existing) {
            l.words.shrinkRetainingCapacity(from);
        } else {
            found.key_ptr.* = @intCast(l.rows.items.len);
            l.rows.appendAssumeCapacity(.{ .from = @intCast(from), .len = @intCast(w.len) });
        }
        return @fromBackingInt(found.key_ptr.* + 1);
    }

    /// All in `s` learn something now.
    pub fn change(l: *Learned, s: Set) void {
        l.revision += 1;
        for (l.bits(@backingInt(s) - 1), 0..) |word, i| {
            var left = word;
            while (left != 0) : (left &= left - 1) l.members.values()[i * 64 + @ctz(left)].changed = l.revision;
        }
    }

    /// Whether one in `s` learned something after revision `at`.
    pub fn since(l: *Learned, s: Set, at: u64) bool {
        if (s == .none) return false;
        if (s == .unknown) return true;
        const row = &l.rows.items[@backingInt(s) - 1];
        if (row.at != l.revision) {
            row.at = l.revision;
            for (l.bits(@backingInt(s) - 1), 0..) |word, i| {
                var left = word;
                while (left != 0) : (left &= left - 1) {
                    row.last = @max(row.last, l.members.values()[i * 64 + @ctz(left)].changed);
                }
            }
        }
        return row.last > at;
    }
};

test "rust.types a set of closures changes with its members alone, however many there are" {
    const t = std.testing;
    const a = t.allocator;
    var l: Learned = .{};
    defer l.deinit(a);
    var all: Set = .none;
    var back: Set = .none;
    var one: [200]Set = undefined;
    for (&one, 0..) |*s, i| {
        s.* = try l.only(a, .{ .crate = 1, .index = @intCast(i * 64) });
        all = try l.join(a, all, s.*);
    }
    for (0..one.len) |i| back = try l.join(a, back, one[one.len - 1 - i]);
    try t.expectEqual(all, back);
    try t.expectEqual(.unknown, try l.join(a, .unknown, all));
    const sets = l.rows.items.len;
    try t.expectEqual(all, try l.join(a, one[70], all));
    try t.expectEqual(sets, l.rows.items.len);
    const at = l.revision;
    l.change(one[130]);
    for (one, 0..) |s, i| try t.expectEqual(i == 130, l.since(s, at));
    try t.expect(l.since(all, at) and !l.since(all, l.revision));
}
