const root = @import("../lower.zig");
const std = root.std;
const jit = @import("../../codegen/jit.zig");
const arm = @import("../../codegen/aarch64.zig");
const opt = @import("../../ir/opt.zig");

fn check(source: []const u8) !void {
    return checkCrate("swarm3", source);
}

fn checkCrate(crate_name: []const u8, source: []const u8) !void {
    const gpa = std.testing.allocator;
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, crate_name, source, .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try root.lowerWorkspace(gpa, &ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = "check",
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    try @import("../../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    try std.testing.expect(try arena.callTestWithTimeout(out.test_fns.items[0].fn_id, 5000) == .passed);
}

test "swarm3 associated mask method as an inferred callable" {
    try check(
        \\trait Bits { fn first_offset(self) -> usize; }
        \\struct Mask(usize);
        \\impl Bits for Mask { fn first_offset(self) -> usize { self.0 + 2 } }
        \\trait Vector { type Mask: Bits; }
        \\struct Word;
        \\impl Vector for Word { type Mask = Mask; }
        \\fn apply<M, F: Fn(M) -> usize>(x: M, f: F) -> usize { f(x) }
        \\fn search<V: Vector>(mask: V::Mask) -> usize {
        \\    let f = V::Mask::first_offset;
        \\    apply(mask, f)
        \\}
        \\#[test] fn check() { assert_eq!(search::<Word>(Mask(40)), 42usize); }
    );
}

test "swarm3 extend a vector from bounded repeat" {
    try check(
        \\struct Buffer(Vec<u8>);
        \\impl Buffer { fn pad(&mut self) { self.0.extend(core::iter::repeat(0).take(4)); } }
        \\fn grow(dst: &mut Vec<u8>, n: usize) { dst.extend(core::iter::repeat(0u8).take(n)); }
        \\#[test] fn check() {
        \\    let mut v = vec![7u8];
        \\    grow(&mut v, 3);
        \\    assert_eq!(v.len(), 4usize);
        \\    assert_eq!(v[0], 7u8);
        \\    assert_eq!(v[3], 0u8);
        \\    v.extend(core::iter::repeat(0).take(v.len()));
        \\    assert_eq!(v.len(), 8usize);
        \\    assert_eq!(v[7], 0u8);
        \\    let mut b = Buffer(v);
        \\    b.pad();
        \\    assert_eq!(b.0.len(), 12usize);
        \\}
    );
}

test "swarm3 deferred array with prefix copy" {
    try check(
        \\fn pad(bytes: &[u8]) -> u8 {
        \\    let len = bytes.len();
        \\    let mut padded;
        \\    padded = [0; 64];
        \\    padded[..len].copy_from_slice(bytes);
        \\    padded[len - 1] + padded[len]
        \\}
        \\#[test] fn check() { assert_eq!(pad(&[3u8, 19u8]), 19u8); }
    );
}

test "swarm3 nested aggregate places" {
    try check(
        \\#[derive(Clone, Copy)] struct Entry { xy2d: i32 }
        \\fn set(slot: &mut Entry, entry: Entry) { *slot = entry; }
        \\fn read(rows: &[[Entry; 8]], i: usize) -> i32 { rows[i / 8][i % 8].xy2d }
        \\#[test] fn check() {
        \\    let mut radix = [[Entry { xy2d: 0 }; 8]; 2];
        \\    let i = 13usize;
        \\    let mut q = Entry { xy2d: 5 };
        \\    q.xy2d = -q.xy2d;
        \\    radix[i / 8][i % 8] = q;
        \\    set(&mut radix[0][5], Entry { xy2d: 7 });
        \\    radix[0][5].xy2d += 3;
        \\    assert_eq!(read(&radix, i), -5i32);
        \\    assert_eq!(radix[0][5].xy2d, 10i32);
        \\}
    );
}

test "swarm3 const tuple table projections and copy isolation" {
    try check(
        \\#[derive(Clone, Copy)] struct AffineNiels { x: u32 }
        \\type Radix = [[AffineNiels; 8]; 32];
        \\type Odd = [AffineNiels; 8];
        \\const ZERO: AffineNiels = AffineNiels { x: 0 };
        \\const fn build_tables() -> (Radix, Odd) {
        \\    let mut base = [[ZERO; 8]; 32];
        \\    let mut odd = [ZERO; 8];
        \\    base[31][6] = AffineNiels { x: 35 };
        \\    odd[4] = AffineNiels { x: 7 };
        \\    (base, odd)
        \\}
        \\const TABLES: (Radix, Odd) = build_tables();
        \\const BASE: Radix = TABLES.0;
        \\const ODD: Odd = TABLES.1;
        \\#[test] fn check() {
        \\    let mut copy = BASE;
        \\    copy[31][6].x = 9;
        \\    assert_eq!(copy[31][6].x, 9u32);
        \\    assert_eq!(BASE[31][6].x + ODD[4].x, 42u32);
        \\}
    );
}

test "swarm3 explicit grouped and glob variant imports" {
    try check(
        \\enum MyErr { Other, SilentDrop }
        \\enum NetErr { Overflow, ConservationViolation }
        \\enum Status { Idle, Ready(usize) }
        \\use MyErr::SilentDrop;
        \\use self::NetErr::{Overflow, ConservationViolation};
        \\use Status::*;
        \\fn fail() -> Result<usize, MyErr> { Err(SilentDrop) }
        \\#[test] fn check() {
        \\    let none: Option<usize> = None;
        \\    let a = none.ok_or(Overflow);
        \\    let b = fail().map_err(|_| ConservationViolation);
        \\    assert_eq!(match a { Err(NetErr::Overflow) => 2, _ => 0 }, 2);
        \\    assert_eq!(match b { Err(NetErr::ConservationViolation) => 3, _ => 0 }, 3);
        \\    assert_eq!(match Ready(37) { Ready(x) => x, Idle => 0 }, 37usize);
        \\}
    );
}

test "swarm3 reborrow an advancing slice and unary widths" {
    try check(
        \\fn advance(r: &mut &[u8], n: usize) { *r = &(*r)[n..]; }
        \\#[test] fn check() {
        \\    let bytes = [1u8, 5u8, 9u8];
        \\    let mut s: &[u8] = &bytes;
        \\    advance(&mut s, 1);
        \\    assert_eq!(s.len(), 2usize);
        \\    assert_eq!(s[0], 5u8);
        \\    assert_eq!(!254u8, 1u8);
        \\    assert_eq!(!0usize & 7usize, 7usize);
        \\    assert_eq!(!0u128 & 9u128, 9u128);
        \\    let x = 7i128;
        \\    assert_eq!(-x + 10i128, 3i128);
        \\    let y = 2i16;
        \\    assert_eq!(-y + 5i16, 3i16);
        \\}
    );
}

test "swarm3 opaque closure factory feeds method impl Fn input" {
    try check(
        \\fn plus<T>(x: T) -> impl Fn(i32) -> T where T: Copy { move |_| x }
        \\struct Probe;
        \\impl Probe { fn run(&self, f: impl Fn(i32) -> i32) -> i32 { f(3) } }
        \\#[test] fn check() { let p = Probe; assert_eq!(p.run(plus(17)), 17); }
    );
}

test "swarm3 map array construction and imported range bounds" {
    try check(
        \\use std::ops::Bound::{Included as Start, Excluded};
        \\use std::collections::BTreeMap;
        \\fn includes<R: core::ops::RangeBounds<u8>>(r: R, x: u8) -> bool { r.contains(&x) }
        \\#[test] fn check() {
        \\    let m = BTreeMap::from([(2, 7), (1, 8), (2, 9)]);
        \\    assert_eq!(m.len(), 2);
        \\    assert_eq!(m.get(&2), Some(&9));
        \\    assert_eq!(m.first_key_value(), Some((&1, &8)));
        \\    assert_eq!(m.last_key_value(), Some((&2, &9)));
        \\    assert!(includes((Start(1u8), Excluded(2u8)), 1));
        \\}
    );
}

test "swarm3 octal ascii boundaries" {
    try check(
        \\#[test] fn check() {
        \\    assert!(b'7'.is_ascii_octdigit());
        \\    assert!(!'8'.is_ascii_octdigit());
        \\}
    );
}

test "swarm3 generic slice width follows previous argument or turbofish" {
    try check(
        \\fn take<T: Copy>(first: T, rest: &[T]) -> T { rest[1] }
        \\#[test] fn check() {
        \\    assert_eq!(take(1i16, &[5, -17]), -17i16);
        \\    assert_eq!(take::<u8>(1, &[5, 219]), 219u8);
        \\}
    );
}

test "swarm3 indirect call through block function alias" {
    try check(
        \\#[test] fn check() {
        \\    type P = *mut ();
        \\    fn bump_local(x: u8) -> u8 { x + 1 }
        \\    type F = unsafe fn(u8) -> u8;
        \\    let f = bump_local as F;
        \\    unsafe { assert_eq!(f(6), 7); }
        \\    let p = bump_local as *mut ();
        \\    unsafe { assert_eq!(core::mem::transmute::<P, F>(p)(41), 42); }
        \\}
    );
}

test "swarm3 raw handles preserve high bits" {
    try check(
        \\use std::fs::File;
        \\#[test] fn check() {
        \\    let h = 0x100000042usize;
        \\    let f = unsafe { File::from_raw_handle(h as *mut core::ffi::c_void) };
        \\    assert_eq!(f.as_raw_handle() as usize, h);
        \\    assert_eq!(f.into_raw_handle() as usize, h);
        \\    assert_eq!('𐀀'.len_utf16(), 2);
        \\}
    );
}

test "swarm3 SSE2 low lane and signed byte mask" {
    try check(
        \\#[test] fn check() {
        \\    let x = _mm_set_epi64x(-1i64, 7i64);
        \\    let y = _mm_setzero_si128();
        \\    assert_eq!(_mm_cvtsi128_si64(x), 7);
        \\    assert_eq!(_mm_movemask_epi8(_mm_cmpgt_epi8(y, x)), 65280);
        \\}
    );
}

test "swarm3 wide pairs and lone surrogate" {
    try check(
        \\#[test] fn check() {
        \\    let mut it = "𐀀".encode_utf16();
        \\    assert_eq!(it.next(), Some(0xd800u16));
        \\    assert_eq!(it.next(), Some(0xdc00u16));
        \\    let units = [0xd800u16, 0xdc00u16, 0xd800u16];
        \\    assert_eq!(String::from_utf16_lossy(&units), "𐀀�");
        \\}
    );
}

test "swarm3 generic SIMD splat preserves the vector owner and lane count" {
    try check(
        \\use core::arch::x86_64::*;
        \\trait Vector { fn splat(byte: u8) -> Self; }
        \\impl Vector for __m128i {
        \\    fn splat(byte: u8) -> Self { unsafe { _mm_set1_epi8(byte as i8) } }
        \\}
        \\impl Vector for __m256i {
        \\    fn splat(byte: u8) -> Self { unsafe { _mm256_set1_epi8(byte as i8) } }
        \\}
        \\fn repeat<V: Vector>(byte: u8) -> V { V::splat(byte) }
        \\#[test] fn check() {
        \\    unsafe {
        \\        let x = repeat::<__m128i>(42);
        \\        assert_eq!(_mm_cvtsi128_si64(x), 0x2a2a2a2a2a2a2a2ai64);
        \\        let y = repeat::<__m256i>(255);
        \\        assert_eq!(_mm256_movemask_epi8(y) as u32, 0xffffffffu32);
        \\    }
        \\}
    );
}

test "swarm3 Windows console flags respect grouped imports and aliases" {
    try checkCrate("windows_sys",
        \\pub mod Win32;
        \\use crate::Win32::System::Console::{
        \\    ENABLE_VIRTUAL_TERMINAL_PROCESSING, FOREGROUND_BLUE as BLUE,
        \\    FOREGROUND_GREEN, FOREGROUND_RED, FOREGROUND_INTENSITY,
        \\};
        \\#[test] fn check() {
        \\    let mode = 3u32 | ENABLE_VIRTUAL_TERMINAL_PROCESSING;
        \\    assert_eq!(mode, 7u32);
        \\    assert_eq!(BLUE | FOREGROUND_GREEN | FOREGROUND_RED | FOREGROUND_INTENSITY, 15u16);
        \\}
    );
}

test "swarm3 named unsafe function pointer in Option" {
    try check(
        \\struct Ops { lift: Option<unsafe fn(value: u32) -> u32> }
        \\unsafe fn inc(x: u32) -> u32 { x + 1 }
        \\fn run(ops: &Ops) -> u32 { unsafe { (ops.lift.unwrap())(41) } }
        \\#[test] fn check() { assert_eq!(run(&Ops { lift: Some(inc) }), 42); }
    );
}

test "swarm3 qualified default and primitive type identity" {
    try check(
        \\use core::any::TypeId;
        \\fn zero<T: Default>() -> T { <T as Default>::default() }
        \\#[test] fn check() {
        \\    type Word = u32;
        \\    assert_eq!(zero::<u32>(), 0);
        \\    assert_eq!(TypeId::of::<Word>(), TypeId::of::<u32>());
        \\    assert_ne!(TypeId::of::<i32>(), TypeId::of::<u32>());
        \\}
    );
}

test "swarm3 layout dangling pointer follows runtime alignment" {
    try check(
        \\use core::alloc::Layout;
        \\fn addr(a: usize) -> usize {
        \\    Layout::from_size_align(0, a).unwrap().dangling_ptr().as_ptr() as usize
        \\}
        \\#[test] fn check() { assert_eq!(addr(128), 128); assert_eq!(addr(1), 1); }
    );
}

test "swarm3 callable bound supplies optional vector layout" {
    try check(
        \\fn reversed<F>(mut f: F) -> usize where F: FnMut(bool) -> Option<Vec<usize>> {
        \\    let mut xs = match f(true) { Some(xs) => xs, None => return 0 };
        \\    xs.reverse();
        \\    xs[0]
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(reversed(|yes| if yes { Some(vec![1usize, 42]) } else { None }), 42);
        \\}
    );
}

test "swarm3 pointer cast inferred by explicit tuple return" {
    try check(
        \\fn bytes(x: *const u32) -> (usize, *const u8) {
        \\    let ptr = unsafe { x.cast() };
        \\    let len = 4usize;
        \\    return (len, ptr);
        \\}
        \\#[test] fn check() {
        \\    let word = 42u32;
        \\    let (n, p) = bytes(&word as *const u32);
        \\    assert_eq!(n, 4);
        \\    assert_eq!(unsafe { *p }, 42u8);
        \\}
    );
}

test "swarm3 CString validates and terminates borrowed and owned bytes" {
    try check(
        \\use std::ffi::CString;
        \\#[test] fn check() {
        \\    let c = CString::new("abc").unwrap();
        \\    assert_eq!(c.as_bytes(), b"abc");
        \\    assert_eq!(c.as_bytes_with_nul(), b"abc\0");
        \\    assert_eq!(unsafe { *c.as_ptr().add(3) }, 0);
        \\    let e = CString::new(vec![97u8, 0, 98]).unwrap_err();
        \\    assert_eq!(e.nul_position(), 1);
        \\    assert_eq!(e.into_vec(), vec![97u8, 0, 98]);
        \\}
    );
}

test "swarm3 result comparison constrains generic method parse" {
    try check(
        \\struct Input { text: String }
        \\impl Input {
        \\    fn value<T: std::str::FromStr>(&self) -> Result<Option<T>, T::Err> {
        \\        Ok(Some(self.text.parse()?))
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let flag = Input { text: String::from("true") };
        \\    let parsed = flag.value();
        \\    assert_eq!(parsed, Ok(Some(true)));
        \\}
    );
}

test "swarm3 fold tuple retains inferred borrowed element" {
    try check(
        \\trait Size { fn size(&self) -> usize; }
        \\impl Size for str { fn size(&self) -> usize { self.len() } }
        \\#[test] fn check() {
        \\    let words = ["ab", "c"].iter().fold((Vec::new(), 0), |(mut words, n), word| {
        \\        words.push(*word);
        \\        (words, n + 1)
        \\    }).0;
        \\    let mut sum = 0;
        \\    let mut joined = String::new();
        \\    for word in words.iter() { sum += word.size(); joined.push_str(word); }
        \\    assert_eq!(joined, "abc");
        \\    assert_eq!(Some("abc").map(Size::size), Some(3));
        \\    assert_eq!(sum, 3);
        \\}
    );
}

test "lower uneven waves preserve serial function IDs and call targets" {
    const driver = @import("core/driver/mod.zig");
    const gpa = std.heap.smp_allocator;
    // Each caller discovers a distinct leaf. Publishing in completion order
    // would permute the second wave's IDs and the calls into that wave.
    const source = comptime blk: {
        @setEvalBranchQuota(10000);
        var text: []const u8 =
            \\fn main() -> i32 { a()+b()+c()+d()+e()+f()+g()+h()+i()+j()+k()+l()+m()+n()+o()+p() }
        ;
        for ("abcdefghijklmnop", 0..) |letter, i| {
            const name = &[_]u8{letter};
            text = text ++ "\nfn " ++ name ++ "() -> i32 { leaf_" ++ name ++ "(1)";
            for (0..i) |_| text = text ++ " + 1";
            text = text ++ " }" ++
                "\nfn leaf_" ++ name ++ "(x: i32) -> i32 { x + " ++ std.fmt.comptimePrint("{d}", .{i}) ++ " }";
        }
        break :blk text;
    };
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "wave_order", source, .{});
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var serial = try root.lowerWorkspace(gpa, &ws, &res, &tc, .{ .jobs = 1 });
    defer serial.deinit(gpa);
    var profile = driver.Profile{ .io = std.testing.io };
    var parallel = try driver.lowerWithRoots(gpa, &ws, &res, &tc, .{ .jobs = 4 }, null, &profile);
    defer parallel.deinit(gpa);
    try std.testing.expect(profile.waves >= 2);
    try std.testing.expectEqual(0, profile.retries);
    try std.testing.expectEqual(serial.module.functions.items.len, parallel.module.functions.items.len);
    for (serial.module.functions.items, parallel.module.functions.items) |expected, actual| {
        try std.testing.expectEqualStrings(expected.name, actual.name);
        try std.testing.expectEqual(expected.insts.len, actual.insts.len);
        for (0..expected.insts.len) |i| {
            try std.testing.expectEqualDeep(expected.insts.get(i), actual.insts.get(i));
        }
        try std.testing.expectEqualSlices(root.ValueId, expected.call_args.items, actual.call_args.items);
    }
}
