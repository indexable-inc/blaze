//! A union's tags on their own.
const std = @import("std");

const Shape = union(enum) { dot, line: u32, box: struct { w: u32, h: u32 } };
const Tag = std.meta.Tag(Shape);

fn weight(t: Tag) i64 {
    return switch (t) {
        .dot => 1,
        .line => 20,
        .box => 300,
    };
}

fn count(shapes: []const Shape, t: Tag) i64 {
    var n: i64 = 0;
    for (shapes) |s| {
        if (s == t) n += 1;
    }
    return n;
}

pub fn run() i64 {
    const shapes = [_]Shape{ .dot, .{ .line = 4 }, .{ .box = .{ .w = 2, .h = 3 } }, .{ .line = 9 } };
    var sum = count(&shapes, .line) * 1000;
    for (shapes) |s| sum += weight(std.meta.activeTag(s));
    if (shapes[2] == .box) sum += 5000;
    return sum;
}
