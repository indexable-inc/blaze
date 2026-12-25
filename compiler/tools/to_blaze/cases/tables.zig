//! Hash maps and sets, and a call that allocates from another allocator.
const std = @import("std");
const A = std.mem.Allocator;

const Table = struct {
    rows: std.AutoHashMapUnmanaged(u32, u64) = .empty,
    seen: std.AutoHashMapUnmanaged(u32, void) = .empty,

    fn add(self: *Table, gpa: A, key: u32, value: u64) !void {
        try self.rows.put(gpa, key, value);
        try self.seen.put(gpa, key + 1, {});
    }

    fn sum(self: *const Table, keys: []const u32) u64 {
        var n: u64 = 0;
        for (keys) |k| {
            n += self.rows.get(k) orelse 1000;
            if (self.seen.contains(k)) n += 7;
        }
        return n;
    }

    fn deinit(self: *Table, gpa: A) void {
        self.rows.deinit(gpa);
        self.seen.deinit(gpa);
    }
};

fn total(gpa: A, n: u32) !u64 {
    var list: std.ArrayList(u64) = .empty;
    defer list.deinit(gpa);
    for (0..n) |i| try list.append(gpa, i * 3);
    var out: u64 = 0;
    for (list.items) |x| out += x;
    return out;
}

fn both(gpa: A, scratch: A) !u64 {
    const a = try total(gpa, 4);
    const b = try total(scratch, 5);
    return a * 100 + b;
}

pub fn runIn(gpa: A) !i64 {
    var t: Table = .{};
    defer t.deinit(gpa);
    try t.add(gpa, 1, 10);
    try t.add(gpa, 2, 20);
    try t.add(gpa, 1, 11);
    if (t.rows.getPtr(2)) |v| v.* += 5;
    _ = t.rows.remove(9);
    const s = t.sum(&.{ 1, 2, 3 }) * 10 + t.rows.count();
    return @intCast(s * 100_000 + try both(gpa, gpa));
}
