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
    .{ .package = "either-1.15.0", .extern_name = "either", .body =
    \\use either::Either;
    \\fn run() -> i32 { let a: Either<i32, u8> = Either::Left(4); let b: Either<i32, u8> = Either::Right(9); put(a.is_left() as i32); put(a.either(|x| x, |y| y as i32 * 2)); put(b.either(|x| x, |y| y as i32 * 2)); put(b.flip().left_or(0) as i32); 0 }
    },
};

/// Std is linked, but only what `main` reaches becomes code.
pub const head = "#![no_main]\n#![feature(specialization, core_intrinsics)]\n#![allow(incomplete_features, internal_features)]\n#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { run() }\n";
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
    .{ .name = "atomics", .body =
    \\use core::intrinsics::{self as raw, AtomicOrdering as AO};
    \\trait Word: Copy { fn of(n: i32) -> Self; fn bits(self) -> u32; }
    \\macro_rules! words { ($($t:ty),*) => { $(impl Word for $t { fn of(n: i32) -> $t { n as $t } fn bits(self) -> u32 { self as u32 } })* } }
    \\words!(u8, i8, u16, i16, u32, i32, u64, isize);
    \\fn mix<T: Word>(h: &mut u32) {
    \\    let mut x = T::of(100);
    \\    let p = &raw mut x;
    \\    unsafe {
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xadd::<T, T, { AO::Relaxed }>(p, T::of(90)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xsub::<T, T, { AO::Acquire }>(p, T::of(7)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xor::<T, T, { AO::Release }>(p, T::of(93)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_or::<T, T, { AO::AcqRel }>(p, T::of(8)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_and::<T, T, { AO::SeqCst }>(p, T::of(125)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_nand::<T, T, { AO::SeqCst }>(p, T::of(27)).bits();
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_load::<T, { AO::SeqCst }, false>(p).bits();
    \\        raw::atomic_store::<T, { AO::Release }, false>(p, T::of(33));
    \\        let (old, hit) = raw::atomic_cxchg::<T, { AO::SeqCst }, { AO::Relaxed }>(p, T::of(33), T::of(34));
    \\        *h = h.wrapping_mul(31) ^ old.bits() ^ (hit as u32) << 9;
    \\        let (old, hit) = raw::atomic_cxchg::<T, { AO::AcqRel }, { AO::Acquire }>(p, T::of(33), T::of(35));
    \\        *h = h.wrapping_mul(31) ^ old.bits() ^ (hit as u32) << 9;
    \\        while !raw::atomic_cxchgweak::<T, { AO::Relaxed }, { AO::Relaxed }>(p, T::of(34), T::of(-36)).1 {}
    \\        *h = h.wrapping_mul(31) ^ raw::atomic_xchg::<T, { AO::SeqCst }>(p, T::of(37)).bits();
    \\    }
    \\    *h = h.wrapping_mul(31) ^ x.bits();
    \\}
    \\fn run() -> i32 {
    \\    let mut h = 7u32;
    \\    mix::<u8>(&mut h); mix::<i8>(&mut h);
    \\    mix::<u16>(&mut h); mix::<i16>(&mut h);
    \\    mix::<u32>(&mut h); mix::<i32>(&mut h);
    \\    mix::<u64>(&mut h); mix::<isize>(&mut h);
    \\    let (mut small, mut wide) = (-3i8, 250u8);
    \\    unsafe {
    \\        raw::atomic_max::<i8, { AO::Relaxed }>(&raw mut small, -2); raw::atomic_min::<i8, { AO::AcqRel }>(&raw mut small, 4);
    \\        raw::atomic_umin::<u8, { AO::Relaxed }>(&raw mut wide, 240); raw::atomic_umax::<u8, { AO::SeqCst }>(&raw mut wide, 9);
    \\    }
    \\    h = h.wrapping_mul(31) ^ small as u32 ^ (wide as u32) << 8;
    \\    let row = [3u32, 5, 9];
    \\    let mut at = &raw const row as *const u32;
    \\    unsafe {
    \\        raw::atomic_xadd::<*const u32, usize, { AO::AcqRel }>(&raw mut at, 8);
    \\        h = h.wrapping_mul(31) ^ *raw::atomic_load::<*const u32, { AO::Acquire }, false>(&raw const at);
    \\        let (old, hit) = raw::atomic_cxchg::<*const u32, { AO::AcqRel }, { AO::Acquire }>(&raw mut at, at, &raw const row as *const u32);
    \\        h = h.wrapping_mul(31) ^ *old ^ *at << 8 ^ (hit as u32) << 16;
    \\        raw::atomic_fence::<{ AO::SeqCst }>();
    \\        raw::atomic_singlethreadfence::<{ AO::Acquire }>();
    \\    }
    \\    ((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255) as i32
    \\}
    },
    .{ .name = "supertraits", .body =
    \\trait Root { fn root(&self) -> i32; fn twice(&self) -> i32 { self.root() * 2 } }
    \\trait Left: Root { fn left(&self) -> i32 { self.root() + 1 } }
    \\trait Pick<T> { fn pick(&self, x: T) -> T; }
    \\trait Leaf: Left + Pick<u8> + Pick<i32> + Root { fn leaf(&self) -> i32; }
    \\impl Root for i32 { fn root(&self) -> i32 { *self } }
    \\impl Left for i32 {}
    \\impl Pick<u8> for i32 { fn pick(&self, x: u8) -> u8 { x ^ *self as u8 } }
    \\impl Pick<i32> for i32 { fn pick(&self, x: i32) -> i32 { x - *self } }
    \\impl Leaf for i32 { fn leaf(&self) -> i32 { *self ^ 21 } }
    \\impl Root for u8 { fn root(&self) -> i32 { 7 } fn twice(&self) -> i32 { *self as i32 } }
    \\impl Left for u8 { fn left(&self) -> i32 { 3 } }
    \\impl Pick<u8> for u8 { fn pick(&self, x: u8) -> u8 { x & *self } }
    \\impl Pick<i32> for u8 { fn pick(&self, x: i32) -> i32 { x | *self as i32 } }
    \\impl Leaf for u8 { fn leaf(&self) -> i32 { 11 } }
    \\fn sum(x: &dyn Leaf) -> i32 { x.root() + x.twice() * 3 + x.left() * 5 + x.leaf() * 7 + Pick::<u8>::pick(x, 90) as i32 * 9 + Pick::<i32>::pick(x, 60) * 11 }
    \\fn run() -> i32 { (sum(&9i32) * 13 + sum(&6u8)) & 255 }
    },
};
