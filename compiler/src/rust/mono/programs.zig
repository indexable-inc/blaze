//! Programs over the real library, smallest first. The run rung builds each
//! with the pinned sources and with rustc and compares every output.
const Program = struct { name: []const u8, body: []const u8 };

/// Programs that call a published crate. Its code is not ours, so both
/// executables run confined, print what they find and exit with zero. Printing
/// avoids checked arithmetic, whose panics need the caller's location.
pub const Packaged = struct { package: []const u8, extern_name: []const u8, body: []const u8 };
pub const put =
    \\unsafe extern "C" { fn putchar(c: i32) -> i32; }
    \\fn digit(n: i32) { let d = n & 15; unsafe { putchar(if d < 10 { 48i32.wrapping_add(d) } else { 87i32.wrapping_add(d) }); } }
    \\fn put(mut n: i32) { let mut i = 8; while i != 0 { i = i32::wrapping_sub(i, 1); n = n.rotate_left(4); digit(n); } unsafe { putchar(10); } }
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
pub const head = "#![no_main]\n#![feature(specialization)]\n#![allow(incomplete_features)]\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { run() }\n";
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
    .{ .name = "special", .body =
    \\trait Rank { const N: i32 = 1; fn own(&self) -> i32 { 2 } fn general(&self) -> i32 { 4 } fn base(&self) -> i32 { 8 } }
    \\impl<T> Rank for T { const N: i32 = 16; default fn own(&self) -> i32 { 32 } fn general(&self) -> i32 { 64 } }
    \\impl Rank for u8 { fn own(&self) -> i32 { 1 } }
    \\struct Both;
    \\impl Both { fn pick(&self) -> i32 { 2 } }
    \\trait Pick { fn pick(&self) -> i32; }
    \\impl Pick for Both { fn pick(&self) -> i32 { 100 } }
    \\fn run() -> i32 { let b = &Both; 3u8.own() + 3u8.general() + 3u8.base() + <u8 as Rank>::N + b.pick() + (3u16.own() >> 1) }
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
    .{ .name = "callable", .body =
    \\fn item(x: u32) -> u32 { x ^ 5 }
    \\fn two(x: u32, y: u64) -> u64 { x as u64 ^ y << 3 }
    \\fn seven() -> u32 { 7 }
    \\fn wide(x: u128, y: u8) -> u128 { x ^ (y as u128) << 90 }
    \\struct W(u32);
    \\struct Bump<'a>(&'a mut u32, u32);
    \\impl Drop for Bump<'_> { fn drop(&mut self) { *self.0 = *self.0 * 3 + self.1; } }
    \\fn once<F: FnOnce(u32) -> u32>(f: F) -> u32 { f(9) }
    \\fn many<F: FnMut(u32) -> u32>(mut f: F) -> u32 { f(9) ^ f(4) << 3 }
    \\fn by<F: Fn(u32) -> u32>(f: F) -> u32 { f(9) ^ f(2) << 5 }
    \\fn by2<F: Fn(u32, u64) -> u64>(f: F) -> u64 { f(9, 70) }
    \\fn zero<F: Fn() -> u32>(f: &F) -> u32 { f() }
    \\fn big<F: Fn(u128, u8) -> u128>(f: F) -> u128 { f(1 << 91 | 5, 3) }
    \\fn object(d: &dyn Fn(u32) -> u32) -> u32 { d(8) ^ by(d) << 2 }
    \\fn run() -> i32 {
    \\    let mut h = by(item);
    \\    let mut mix = |x: u32| h = h.wrapping_mul(31) ^ x;
    \\    mix(many(item)); mix(by2(two) as u32); mix(zero(&seven)); mix(by(&item)); mix(once(&item));
    \\    let p = item as fn(u32) -> u32;
    \\    mix(once(p)); mix(by(p)); mix(by(&p)); mix(by2(two as fn(u32, u64) -> u64) as u32);
    \\    let k = 6u32;
    \\    let c = |x: u32| x ^ k;
    \\    mix(by(&c)); mix(once(&c)); mix(many(c)); mix(object(&c)); mix(object(&item)); mix(object(&p));
    \\    let d: &dyn Fn(u32) -> u32 = &item;
    \\    mix(d(3));
    \\    let mut n = 3u32;
    \\    let mut add = |x: u32| { n = n.wrapping_add(x); n };
    \\    mix(many(&mut add));
    \\    let e: &mut dyn FnMut(u32) -> u32 = &mut add;
    \\    mix(e(4)); mix(many(&mut *e));
    \\    mix(n);
    \\    let mut dropped = 1u32;
    \\    { let b = Bump(&mut dropped, 5); mix(once(move |x| x ^ b.1)); }
    \\    { let b = Bump(&mut dropped, 9); let f = move |x: u32| x ^ b.1; mix(object(&f)); }
    \\    mix(dropped);
    \\    mix(match Some(9u32).map(W) { Some(x) => x.0, None => 0 });
    \\    let v = big(wide);
    \\    mix((v >> 90) as u32 ^ v as u32);
    \\    ((h ^ h >> 8 ^ h >> 16) & 255) as i32
    \\}
    },
    .{ .name = "variadic", .body =
    \\use core::ffi::{c_char, c_double, c_int};
    \\unsafe extern "C" {
    \\    fn snprintf(b: *mut c_char, n: usize, f: *const c_char, ...) -> c_int;
    \\    fn sscanf(b: *const c_char, f: *const c_char, ...) -> c_int;
    \\    fn strcmp(a: *const c_char, b: *const c_char) -> c_int;
    \\    fn abs(x: c_int) -> c_int;
    \\}
    \\type Print = unsafe extern "C" fn(*mut c_char, usize, *const c_char, ...) -> c_int;
    \\fn text<const N: usize>(b: &'static [u8; N]) -> *const c_char { b as *const [u8; N] as *const c_char }
    \\fn run() -> i32 {
    \\    let mut a = [0u8; 64];
    \\    let to: *mut c_char = a.as_mut_ptr().cast();
    \\    let print: Print = snprintf;
    \\    let magnitude: unsafe extern "C" fn(c_int) -> c_int = abs;
    \\    let half: c_double = 0.5;
    \\    let (mut x, mut y) = (0i32, 0f64);
    \\    unsafe {
    \\        let n = snprintf(to, 64, text(b"%d %s %.3f %lld %d %d %d %d %.1f\0"), -5, text(b"ab\0"), 2.5, 1i64 << 40, 1, 2, 3, 4, 9.5);
    \\        let first = strcmp(to, text(b"-5 ab 2.500 1099511627776 1 2 3 4 9.5\0")) == 0;
    \\        let m = print(to, 64, text(b"%x-%.1f\0"), 77u32, half);
    \\        let second = strcmp(to, text(b"4d-0.5\0")) == 0;
    \\        let read = sscanf(to, text(b"%x-%lf\0"), &mut x, &mut y);
    \\        (n ^ m << 1 ^ (first as i32) << 5 ^ (second as i32) << 6 ^ magnitude(-x) ^ read << 3 ^ ((y == 0.5) as i32) << 7) & 255
    \\    }
    \\}
    },
    .{ .name = "library_file", .body =
    \\use core::panic::Location;
    \\/// The part below the library's root: rustc names the root by its own installation.
    \\fn below(f: &str) -> u32 {
    \\    let (p, n) = (f.as_ptr(), f.len());
    \\    let (mut i, mut last, mut h) = (0usize, 0u64, 0u32);
    \\    while i < n {
    \\        let c = unsafe { *p.wrapping_add(i) };
    \\        h = h.wrapping_mul(31) ^ c as u32;
    \\        last = last << 8 | c as u64;
    \\        if last == u64::from_be_bytes(*b"library/") { h = 0; }
    \\        i = i.wrapping_add(1);
    \\    }
    \\    h ^ h >> 9 ^ h >> 18
    \\}
    \\#[track_caller] fn seen(_: u32) -> u32 { below(Location::caller().file()) }
    \\fn once<F: FnOnce(u32) -> u32>(f: F) -> u32 { f(9) }
    \\fn run() -> i32 { (once(seen) ^ match Some(9u32).map(seen) { Some(x) => x << 1, None => 0 }) as i32 & 127 }
    },
    .{ .name = "wide_flag", .body =
    \\fn hash(x: u128) -> u32 { (x ^ x >> 64) as u32 ^ (x >> 32 ^ x >> 96) as u32 }
    \\fn both(r: (u128, bool)) -> u32 { hash(r.0) ^ if r.1 { 77 } else { 5 } }
    \\fn twice<F: Fn(u128, u128) -> (u128, bool)>(f: F, x: u128, y: u128) -> (u128, bool) { let (v, c) = f(x, y); let (w, d) = f(v, y); (w, c != d) }
    \\struct Held { small: u8, sum: (u128, bool) }
    \\fn run() -> i32 {
    \\    let big = u128::MAX - 9;
    \\    let mut h = both(twice(u128::overflowing_add, big, 7));
    \\    h = h.wrapping_mul(7) ^ both(twice(u128::overflowing_mul, 1 << 70, 1 << 40));
    \\    h = h.wrapping_mul(7) ^ both(u128::overflowing_sub(3, 4));
    \\    let s = (i128::MIN).overflowing_sub(1);
    \\    h = h.wrapping_mul(7) ^ hash(s.0 as u128) ^ s.1 as u32;
    \\    let mut held = Held { small: 3, sum: big.overflowing_add(12) };
    \\    held.sum.0 ^= 1 << 90;
    \\    h = h.wrapping_mul(7) ^ both(held.sum) ^ held.small as u32;
    \\    h = h.wrapping_mul(7) ^ match big.checked_add(10) { Some(x) => hash(x), None => 9 };
    \\    h = h.wrapping_mul(7) ^ match big.checked_mul(1) { Some(x) => hash(x), None => 9 };
    \\    (h ^ h >> 7 ^ h >> 14 ^ h >> 21) as i32 & 127
    \\}
    },
    .{ .name = "c_literal", .body =
    \\use core::ffi::{CStr, c_char};
    \\unsafe extern "C" { fn strlen(s: *const c_char) -> usize; }
    \\const HELD: &CStr = c"held";
    \\fn at(s: &CStr, i: usize) -> u32 { unsafe { *s.as_ptr().wrapping_add(i) as u8 as u32 } }
    \\fn size(s: &CStr) -> u32 { (s as *const CStr as *const [u8]).len() as u32 }
    \\fn run() -> i32 {
    \\    let short = c"ab\xffd";
    \\    let n = unsafe { strlen(short.as_ptr()) + strlen(c"".as_ptr()) * 3 + strlen(HELD.as_ptr()) } as u32;
    \\    (at(short, 2) ^ at(short, 4) ^ at(HELD, 3) << 1 ^ n << 2 ^ size(short) << 3 ^ size(c"") << 5 ^ size(HELD)) as i32 & 127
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
    \\const fn hash() -> u32 { let mut h = 7u32; mix!(h: u8, i8, u16, i16, u32, i32, u64, i64, usize, u128, i128); h }
    \\const EVALUATED: u32 = hash();
    \\fn run() -> i32 { let h = hash(); if h != EVALUATED { return 1; } ((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255) as i32 }
    },
};
