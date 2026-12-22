//! Packed structs, odd widths, bit casts, floats.
const Head = packed struct(u32) {
    kind: u4,
    size: u12,
    tag: u16,
};

fn encode(kind: u4, size: u12) u32 {
    const h: Head = .{ .kind = kind, .size = size, .tag = 0xbeef };
    return @bitCast(h);
}

fn sign(x: i32) u32 {
    return @bitCast(x);
}

fn byte(x: u64, i: u3) u8 {
    return @truncate(x >> (@as(u6, i) * 8));
}

fn area(r: f64) f64 {
    return r * r * 3.25;
}

pub fn run() i64 {
    const h: Head = @bitCast(encode(5, 1000));
    var total: i64 = encode(3, 77);
    total += h.size;
    total += h.kind;
    total += sign(-2) >> 3;
    total += byte(0x1122334455667788, 2);
    if (area(2) == 13.0) total += 1;
    const bits: u32 = @bitCast(@as(f32, 1.5));
    return total + bits;
}
