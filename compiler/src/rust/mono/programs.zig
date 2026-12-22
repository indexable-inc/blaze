//! Programs over the real library, smallest first. The run rung builds each
//! with the pinned sources and with rustc and compares every output.
const Program = struct { name: []const u8, body: []const u8 };

/// Std is linked, but only what `main` reaches becomes code.
pub const head = "#![no_main]\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { run() }\n";
pub const all = [_]Program{
    .{ .name = "unwrap_or", .body = "fn get(x: Option<i32>) -> i32 { x.unwrap_or(3) } fn run() -> i32 { get(Some(40)) - get(None) }" },
    .{ .name = "wrapping", .body = "fn run() -> i32 { (u32::MAX.wrapping_add(8).wrapping_mul(3) ^ 5u32.wrapping_sub(6)) as i32 & 127 }" },
    .{ .name = "swap", .body = "fn run() -> i32 { let mut a = 9; let mut b = 4; core::mem::swap(&mut a, &mut b); core::mem::replace(&mut a, 70) * 10 + b + a - 70 }" },
    .{ .name = "checked", .body = "fn get(x: Option<u32>) -> i32 { match x { Some(v) => v as i32, None => 50 } } fn run() -> i32 { get(7u32.checked_add(8)) + get(u32::MAX.checked_add(1)) }" },
    .{ .name = "str_len", .body = "fn run() -> i32 { \"twelve bytes\".len() as i32 }" },
    .{ .name = "size_of", .body = "fn run() -> i32 { (size_of::<Option<Box<u8>>>() + size_of::<Result<u32, u8>>() * 2 + size_of::<Option<core::num::NonZeroI32>>() * 4 + size_of::<Option<core::time::Duration>>()) as i32 }" },
    .{ .name = "bits", .body =
    \\macro_rules! mix { ($h:ident: $($t:ty),*) => { $({
    \\    let mut x = 1 as $t;
    \\    let mut n = 0u32;
    \\    while n < 40 {
    \\        $h = $h.wrapping_mul(31).wrapping_add(x.count_ones() | x.leading_zeros() << 8 | x.trailing_zeros() << 16);
    \\        $h = $h.wrapping_mul(31) ^ x.swap_bytes() as u32 ^ x.reverse_bits() as u32;
    \\        $h = $h.wrapping_mul(31) ^ x.rotate_left(n) as u32 ^ x.rotate_right(n * 3) as u32;
    \\        $h = $h.wrapping_mul(31) ^ x.saturating_add(x) as u32 ^ (x ^ 77).saturating_sub(x) as u32;
    \\        x = x.wrapping_mul(-59i8 as $t).wrapping_add(7);
    \\        n += 1;
    \\    }
    \\    $h = $h.wrapping_mul(31) ^ (0 as $t).leading_zeros() ^ (0 as $t).trailing_zeros() << 9;
    \\})* } }
    \\const fn hash() -> u32 { let mut h = 7u32; mix!(h: u8, i8, u16, i16, u32, i32, u64, i64, usize); h }
    \\const EVALUATED: u32 = hash();
    \\fn run() -> i32 { let h = hash(); if h != EVALUATED { return 1; } ((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255) as i32 }
    },
};
