//! Structs, methods, defaults, nested types and constants.
const Point = struct {
    x: i32,
    y: i32 = 3,

    const origin: Point = .{ .x = 0, .y = 0 };

    fn init(x: i32) Point {
        return .{ .x = x };
    }

    fn add(self: Point, other: Point) Point {
        return .{ .x = self.x + other.x, .y = self.y + other.y };
    }

    fn move(self: *Point, by: i32) void {
        self.x += by;
        self.y -= by;
    }

    fn dist(self: *const Point) i64 {
        const x: i64 = self.x;
        const y: i64 = self.y;
        return x * x + y * y;
    }
};

const Stack = struct {
    data: [8]u32 = @splat(0),
    len: usize = 0,

    /// Refuses when full.
    fn push(self: *Stack, v: u32) bool {
        if (self.len == self.data.len) return false;
        self.data[self.len] = v;
        self.len += 1;
        return true;
    }

    fn pop(self: *Stack) ?u32 {
        if (self.len == 0) return null;
        self.len -= 1;
        return self.data[self.len];
    }
};

const Line = struct { a: Point, b: Point };

pub fn run() i64 {
    var p = Point.init(4);
    p.move(2);
    const q = p.add(.origin).add(.{ .x = 1 });
    const line: Line = .{ .a = p, .b = q };
    var s: Stack = .{};
    for (0..10) |i| {
        if (!s.push(@intCast(i * i))) break;
    }
    var total: i64 = line.a.dist() * 100 + line.b.dist();
    while (s.pop()) |v| total = total * 3 + v;
    return total;
}
