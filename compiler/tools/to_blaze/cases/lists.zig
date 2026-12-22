//! `ArrayList` and an allocator handed down.
const std = @import("std");
const Allocator = std.mem.Allocator;

fn squares(gpa: Allocator, n: u32) !std.ArrayList(u32) {
    var list: std.ArrayList(u32) = .empty;
    errdefer list.deinit(gpa);
    var i: u32 = 0;
    while (i < n) : (i += 1) try list.append(gpa, i * i);
    return list;
}

fn total(xs: []const u32) u32 {
    var out: u32 = 0;
    for (xs) |x| out += x;
    return out;
}

pub fn runIn(gpa: Allocator) !i64 {
    var list = try squares(gpa, 10);
    defer list.deinit(gpa);
    const last = list.pop() orelse 0;
    list.items[0] = 1000;
    try list.append(gpa, 7);
    for (list.items) |*x| x.* += 1;
    const n: u32 = @intCast(list.items.len);
    return total(list.items) * n + last + total(list.items[2..4]);
}
