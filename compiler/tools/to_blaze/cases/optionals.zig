//! Optionals: capture, `orelse`, `.?`, loops that yield values.
fn half(x: u32) ?u32 {
    if (x % 2 != 0) return null;
    return x / 2;
}

fn quarter(x: u32) ?u32 {
    const h = half(x) orelse return null;
    return half(h);
}

fn first(xs: []const ?u32) u32 {
    return for (xs) |x| {
        if (x) |v| break v;
    } else 99;
}

fn clamp(x: ?u32) u32 {
    const v = x orelse 5;
    return if (v > 10) 10 else v;
}

pub fn run() i64 {
    var total: u32 = 0;
    for (0..12) |i| {
        const n: u32 = @intCast(i);
        total += quarter(n) orelse 1;
        if (half(n)) |h| total += h else total += 100;
    }
    total += half(8).?;
    total += first(&.{ null, null, 6 }) + first(&.{null});
    total += clamp(null) * clamp(3) + clamp(70);
    const found = blk: {
        if (total > 3) break :blk total * 2;
        break :blk 0;
    };
    return found;
}
