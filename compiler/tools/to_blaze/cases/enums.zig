//! Enums and tagged unions: switches, payloads, backing integers, names.
const Color = enum(u8) {
    red = 1,
    green,
    dark_blue = 10,

    fn warm(self: Color) bool {
        return self == .red;
    }
};

const Id = enum(u32) { none = 0, first = 7, _ };

const Shape = union(enum) {
    circle: u32,
    rect: struct { w: u32, h: u32 },
    nothing,

    fn area(self: Shape) u32 {
        return switch (self) {
            .circle => |r| 3 * r * r,
            .rect => |r| r.w * r.h,
            .nothing => 0,
        };
    }
};

fn class(c: u8) u32 {
    return switch (c) {
        '0'...'9' => c - '0',
        'a', 'e', 'i' => 100,
        else => 1000,
    };
}

fn next(c: Color) Color {
    switch (c) {
        .red => return .green,
        .green => return .dark_blue,
        .dark_blue => return .red,
    }
}

pub fn run() i64 {
    var total: u32 = 0;
    var c: Color = .red;
    for (0..4) |_| {
        total = total * 5 + @backingInt(c);
        if (c.warm()) total += 1;
        c = next(c);
    }
    const back: Color = @fromBackingInt(10);
    if (back == .dark_blue) total += 3;
    total += @intCast(@tagName(back).len);
    const shapes = [_]Shape{ .{ .circle = 2 }, .{ .rect = .{ .w = 3, .h = 4 } }, .nothing };
    for (shapes) |s| total += s.area();
    var grown = shapes[1];
    switch (grown) {
        .rect => |*r| r.w += 10,
        else => {},
    }
    total += grown.area() + grown.rect.h;
    if (shapes[2] == .nothing) total += 9;
    const id: Id = @fromBackingInt(41);
    total += @backingInt(id) + @backingInt(Id.first);
    if (id != .none) total += 1;
    return total + class('7') + class('e') + class('!');
}
