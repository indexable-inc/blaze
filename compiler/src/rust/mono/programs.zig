//! Programs over the real library, smallest first. The run rung builds each
//! with the pinned sources and with rustc and compares every output.
const Program = struct { name: []const u8, body: []const u8 };

/// Programs that call a published crate. Its code is not ours, so both
/// executables run confined, print what they find and exit with zero. Printing
/// avoids checked arithmetic, whose panics need the caller's location.
pub const Packaged = struct { package: []const u8, extern_name: []const u8, body: []const u8 };
pub const put =
    \\unsafe extern "C" { fn putchar(c: i32) -> i32; }
    \\fn digit(n: &mut i32, unit: i32) { let mut c = 48; while *n >= unit { *n = n.wrapping_sub(unit); c = 1i32.wrapping_add(c); } unsafe { putchar(c); } }
    \\fn put(mut n: i32) { digit(&mut n, 100); digit(&mut n, 10); digit(&mut n, 1); unsafe { putchar(10); } }
    \\
;
pub const packaged = [_]Packaged{
    .{ .package = "equivalent-1.0.3", .extern_name = "equivalent", .body =
    \\use equivalent::Equivalent;
    \\struct Id(u32);
    \\struct Row { id: u32, size: i32 }
    \\impl Equivalent<Row> for Id { fn equivalent(&self, row: &Row) -> bool { self.0 == row.id } }
    \\fn size<Q: ?Sized + Equivalent<Row>>(q: &Q, a: &Row, b: &Row) -> i32 { if q.equivalent(a) { a.size } else if q.equivalent(b) { b.size } else { 0 } }
    \\fn same<Q: ?Sized + Equivalent<K>, K: ?Sized>(q: &Q, k: &K) -> i32 { q.equivalent(k) as i32 }
    \\fn run() -> i32 {
    \\    let (a, b) = (Row { id: 4, size: 10 }, Row { id: 9, size: 254 });
    \\    put(size(&Id(4), &a, &b));
    \\    put(size(&Id(9), &a, &b));
    \\    put(size(&Id(5), &a, &b));
    \\    put(same(&7, &7)); put(same(&7, &8));
    \\    put(same("key", "key")); put(same("key", "kez")); put(same("key", "keys"));
    \\    0
    \\}
    },
};

/// Std is linked, but only what `main` reaches becomes code.
pub const head = "#![no_main]\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { run() }\n";
pub const all = [_]Program{
    .{ .name = "unwrap_or", .body = "fn get(x: Option<i32>) -> i32 { x.unwrap_or(3) } fn run() -> i32 { get(Some(40)) - get(None) }" },
    .{ .name = "wrapping", .body = "fn run() -> i32 { (u32::MAX.wrapping_add(8).wrapping_mul(3) ^ 5u32.wrapping_sub(6)) as i32 & 127 }" },
    .{ .name = "swap", .body = "fn run() -> i32 { let mut a = 9; let mut b = 4; core::mem::swap(&mut a, &mut b); core::mem::replace(&mut a, 70) * 10 + b + a - 70 }" },
    .{ .name = "checked", .body = "fn get(x: Option<u32>) -> i32 { match x { Some(v) => v as i32, None => 50 } } fn run() -> i32 { get(7u32.checked_add(8)) + get(u32::MAX.checked_add(1)) }" },
    .{ .name = "str_len", .body = "fn run() -> i32 { \"twelve bytes\".len() as i32 }" },
    .{ .name = "size_of", .body = "fn run() -> i32 { (size_of::<Option<Box<u8>>>() + size_of::<Result<u32, u8>>() * 2 + size_of::<Option<core::num::NonZeroI32>>() * 4 + size_of::<Option<core::time::Duration>>()) as i32 }" },
    .{ .name = "caller", .body =
    \\use core::panic::Location;
    \\#[track_caller] fn line() -> &'static Location<'static> { Location::caller() }
    \\#[track_caller] fn through() -> &'static Location<'static> { line() }
    \\struct Unit;
    \\impl Unit { #[track_caller] fn at(&self) -> &'static Location<'static> { Location::caller() } }
    \\macro_rules! here { () => { line() } }
    \\fn hash(l: &Location<'static>) -> u32 { l.line().wrapping_mul(31) ^ l.column() }
    \\fn call(f: fn() -> &'static Location<'static>) -> u32 { hash(f()) }
    \\fn run() -> i32 {
    \\    let mut h = hash(line());
    \\    h = h.wrapping_mul(7) ^ hash(/* é */ through());
    \\    h = h.wrapping_mul(7) ^ hash(Unit
    \\        .at());
    \\    h = h.wrapping_mul(7) ^ hash(here!());
    \\    h = h.wrapping_mul(7) ^ call(line);
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "caller_dyn", .body =
    \\use core::panic::Location;
    \\fn hash(l: &Location<'static>) -> u32 { l.line().wrapping_mul(31) ^ l.column() }
    \\trait Declared { #[track_caller] fn at(&self) -> u32; #[track_caller] fn default(&self) -> u32 { hash(Location::caller()) } }
    \\impl Declared for u8 { fn at(&self) -> u32 { hash(Location::caller()) } }
    \\trait Plain { fn at(&self) -> u32; }
    \\impl Plain for u16 {
    \\    #[track_caller]
    \\    fn at(&self) -> u32 { hash(Location::caller()) }
    \\}
    \\#[track_caller] fn item(x: u32) -> u32 { x ^ hash(Location::caller()) }
    \\fn run() -> i32 {
    \\    let (a, b): (&dyn Declared, &dyn Plain) = (&5u8, &5u16);
    \\    let mut h = a.at();
    \\    h = h.wrapping_mul(7) ^ a.default();
    \\    h = h.wrapping_mul(7) ^ b.at();
    \\    h = h.wrapping_mul(7) ^ 5u8.at() ^ 5u16.at().rotate_left(9);
    \\    h = h.wrapping_mul(7) ^ { let f = item; f(9) };
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "caller_generic", .body =
    \\use core::panic::Location;
    \\#[track_caller] fn item(x: u32) -> u32 { let l = Location::caller(); x ^ l.line().wrapping_mul(31) ^ l.column() }
    \\struct S(u32);
    \\impl From<u32> for S { #[track_caller] fn from(x: u32) -> S { S(item2(x)) } }
    \\#[track_caller] fn item2(x: u32) -> u32 { item(x) }
    \\fn once<F: FnOnce(u32) -> u32>(f: F) -> u32 { f(9) }
    \\fn many<F: FnMut(u32) -> u32>(mut f: F) -> u32 { f(9) ^ f(4) << 3 }
    \\fn by<F: Fn(u32) -> u32>(f: &F) -> u32 { f(9) ^ f(2) << 5 }
    \\fn run() -> i32 {
    \\    let mut h = once(item);
    \\    h = h.wrapping_mul(7) ^ many(item);
    \\    h = h.wrapping_mul(7) ^ by(&item);
    \\    h = h.wrapping_mul(7) ^ once(item as fn(u32) -> u32);
    \\    h = h.wrapping_mul(7) ^ match Some(9u32).map(item) { Some(x) => x, None => 0 };
    \\    let s: Option<S> = Some(8u32).map(S::from);
    \\    h = h.wrapping_mul(7) ^ match s { Some(S(x)) => x, None => 0 };
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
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
