//! Generic functions and types, comptime numbers.
fn max(comptime T: type, a: T, b: T) T {
    return if (a > b) a else b;
}

fn fill(comptime n: usize, v: u8) [n]u8 {
    var out: [n]u8 = undefined;
    for (&out) |*o| o.* = v;
    return out;
}

fn Ring(comptime T: type, comptime size: usize) type {
    return struct {
        const Self = @This();
        items: [size]T,
        at: usize = 0,

        fn init(v: T) Self {
            return .{ .items = @splat(v) };
        }

        fn put(self: *Self, v: T) T {
            const old = self.items[self.at];
            self.items[self.at] = v;
            self.at = (self.at + 1) % size;
            return old;
        }
    };
}

fn twice(x: anytype) u64 {
    return x + x;
}

pub fn run() i64 {
    var ring: Ring(u32, 3) = .init(5);
    var total: i64 = 0;
    for (0..7) |i| total = total * 2 + ring.put(@intCast(i + 10));
    const bytes = fill(4, 9);
    var wide: Ring(i64, 2) = .init(-1);
    total += wide.put(8) + wide.put(9) + wide.put(1);
    const n: u64 = 21;
    return total + max(i32, -4, 7) + max(u8, 200, 100) + bytes[3] + @as(i64, @intCast(twice(n)));
}
