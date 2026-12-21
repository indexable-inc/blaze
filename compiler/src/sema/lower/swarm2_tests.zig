const root = @import("../lower.zig");
const std = root.std;

fn run(source: []const u8) !void {
    const jit = @import("../../codegen/jit.zig");
    const arm = @import("../../codegen/aarch64.zig");
    const opt = @import("../../ir/opt.zig");
    const gpa = std.testing.allocator;
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm2", source, .{ .include_tests = true });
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

test "swarm2 extend consumes bounded repeats and maps" {
    try run(
        \\#[test] fn check() {
        \\    let mut v: Vec<u8> = vec![9u8];
        \\    v.extend(core::iter::repeat(0).take(3));
        \\    v.extend((1u8..4u8).map(|x| x + 5));
        \\    assert_eq!(v.len(), 7);
        \\    assert_eq!(v[0], 9);
        \\    assert_eq!(v[3], 0);
        \\    assert_eq!(v[6], 8);
        \\}
    );
}

test "swarm2 tuple of cloned iterators has independent cursors" {
    try run(
        \\#[test] fn check() {
        \\    let a = vec![3, 5];
        \\    let b = vec![7, 9];
        \\    let (mut x, mut y) = (a.iter().cloned(), b.iter().cloned());
        \\    assert_eq!(x.size_hint().0, 2);
        \\    let (p, q) = (x.next().unwrap(), y.next().unwrap());
        \\    assert_eq!(p + q, 10);
        \\    assert_eq!(x.next().unwrap(), 5);
        \\    assert_eq!(y.next().unwrap(), 9);
        \\}
    );
}

test "swarm2 inclusive endpoints borrow the bounds" {
    try run(
        \\use core::ops::RangeInclusive;
        \\struct Bounds { start: u8, end: u8 }
        \\#[test] fn check() {
        \\    let width = |r: RangeInclusive<u8>| Bounds { start: *r.start(), end: *r.end() };
        \\    let b = width(3u8..=11u8);
        \\    assert_eq!(b.start, 3);
        \\    assert_eq!(b.end, 11);
        \\}
    );
}

test "swarm2 unsized Serialize dispatch" {
    try run(
        \\trait Serialize { fn serialize(&self, dst: &mut usize); }
        \\impl Serialize for str { fn serialize(&self, dst: &mut usize) { *dst = self.len(); } }
        \\impl Serialize for u8 { fn serialize(&self, dst: &mut usize) { *dst = *self as usize; } }
        \\fn send<T: ?Sized + Serialize>(value: &T, dst: &mut usize) { value.serialize(dst); }
        \\#[test] fn check() {
        \\    let mut n = 0usize;
        \\    send("hello", &mut n);
        \\    assert_eq!(n, 5);
        \\    send(&9u8, &mut n);
        \\    assert_eq!(n, 9);
        \\}
    );
}

test "swarm2 exact chunk tails alias source" {
    try run(
        \\#[test] fn check() {
        \\    let mut a = [1u16, 2, 3, 4, 5];
        \\    let mut it = a.chunks_exact(2);
        \\    assert_eq!(it.remainder().len(), 1);
        \\    while let Some(chunk) = it.next() { assert_eq!(chunk.len(), 2); }
        \\    assert_eq!(it.remainder()[0], 5);
        \\    let m = a.chunks_exact_mut(3);
        \\    m.into_remainder()[0] = 7;
        \\    assert_eq!(a[3], 7);
        \\}
    );
}

test "swarm2 FatVector generic calls preserve lane order" {
    try run(
        \\trait FatVector: Sized {
        \\    fn swap_halves(self) -> Self;
        \\    fn interleave_low_8bit_lanes(self, b: Self) -> Self;
        \\    fn interleave_high_8bit_lanes(self, b: Self) -> Self;
        \\}
        \\struct Pair { lo: u8, hi: u8 }
        \\impl FatVector for Pair {
        \\    fn swap_halves(self) -> Self { Pair { lo: self.hi, hi: self.lo } }
        \\    fn interleave_low_8bit_lanes(self, b: Self) -> Self { Pair { lo: self.lo, hi: b.lo } }
        \\    fn interleave_high_8bit_lanes(self, b: Self) -> Self { Pair { lo: self.hi, hi: b.hi } }
        \\}
        \\fn verify<V: FatVector + Copy>(v: V) -> (V, V) {
        \\    let s = v.swap_halves();
        \\    (v.interleave_low_8bit_lanes(s), v.interleave_high_8bit_lanes(s))
        \\}
        \\impl Copy for Pair {}
        \\impl Clone for Pair { fn clone(&self) -> Self { *self } }
        \\#[test] fn check() {
        \\    let (a,b) = verify(Pair { lo: 4, hi: 9 });
        \\    assert_eq!(a.hi, 9);
        \\    assert_eq!(b.hi, 4);
        \\}
    );
}

test "swarm2 reverse and mixed direction iteration" {
    try run(
        \\#[test] fn check() {
        \\    let mut a = [1u64, 2, 3, 4];
        \\    a.reverse();
        \\    assert_eq!(a[0], 4);
        \\    let mut it = a.iter().copied().rev();
        \\    assert_eq!(it.next(), Some(1));
        \\    assert_eq!(it.next_back(), Some(4));
        \\    assert_eq!(it.next(), Some(2));
        \\}
    );
}

test "swarm2 flattened slice shares memory" {
    try run(
        \\#[test] fn check() {
        \\    let mut a = [[1u16, 2], [3, 4]];
        \\    a.as_flattened_mut()[2] = 11;
        \\    assert_eq!(a[1][0], 11);
        \\    assert_eq!(a.as_flattened().len(), 4);
        \\}
    );
}

test "swarm2 method ordering" {
    try run(
        \\#[test] fn check() {
        \\    assert!((-3i32).lt(&1));
        \\    assert!(2u32.le(&2));
        \\    assert!(3.5f64.gt(&3.0));
        \\    assert!("beta".ge("alpha"));
        \\}
    );
}

test "swarm2 read exact advances through EOF" {
    try run(
        \\use std::io::Read;
        \\#[test] fn check() {
        \\    let mut input: &[u8] = b"abc";
        \\    let mut buf = [0u8; 2];
        \\    assert!(input.read_exact(&mut buf).is_ok());
        \\    assert_eq!(buf[1], b'b');
        \\    assert_eq!(input.len(), 1);
        \\    assert!(input.read_exact(&mut buf).is_err());
        \\}
    );
}

test "swarm2 split once direction and missing pattern" {
    try run(
        \\#[test] fn check() {
        \\    let s = "a::b::c";
        \\    let (x,y) = s.split_once(':').unwrap();
        \\    assert_eq!(x, "a");
        \\    assert_eq!(y, ":b::c");
        \\    let (p,q) = s.rsplit_once("::").unwrap();
        \\    assert_eq!(p, "a::b");
        \\    assert_eq!(q, "c");
        \\    assert!(s.split_once("xy").is_none());
        \\}
    );
}

test "swarm2 step by retains stride through reverse" {
    try run(
        \\#[test] fn check() {
        \\    let mut sum = 0usize;
        \\    for i in (1usize..9).step_by(3) { sum += i; }
        \\    assert_eq!(sum, 12);
        \\    let v: Vec<usize> = (0usize..=7).step_by(3).rev().collect();
        \\    assert_eq!(v.len(), 3);
        \\    assert_eq!(v[0], 6);
        \\    assert_eq!(v[2], 0);
        \\}
    );
}

test "swarm2 exact read loops on short reads and dyn readers" {
    try run(
        \\use std::io::{self, Read};
        \\struct Reader { left: usize }
        \\impl Read for Reader {
        \\    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        \\        if self.left == 0 || buf.is_empty() { return Ok(0); }
        \\        buf[0] = self.left as u8;
        \\        self.left -= 1;
        \\        Ok(1)
        \\    }
        \\}
        \\fn pair(r: &mut dyn Read) -> u8 {
        \\    let mut buf = [0u8; 2];
        \\    r.read_exact(&mut buf).unwrap();
        \\    buf[0] + buf[1]
        \\}
        \\#[test] fn check() {
        \\    let mut r = Reader { left: 3 };
        \\    assert_eq!(pair(&mut r), 5);
        \\    assert_eq!(r.left, 1);
        \\    let mut src = std::io::BufReader::new(b"ab".as_slice());
        \\    let mut dst = [0u8; 2];
        \\    src.read_exact(&mut dst).unwrap();
        \\    assert_eq!(dst[1], b'b');
        \\}
    );
}

test "swarm2 reversed zip chain and chunks preserve alignment" {
    try run(
        \\#[test] fn check() {
        \\    let mut z = (1usize..6).zip(7usize..9).rev();
        \\    let (a,b) = z.next().unwrap();
        \\    assert_eq!(a, 2);
        \\    assert_eq!(b, 8);
        \\    let mut c = (1usize..3).chain(4usize..6).rev();
        \\    assert_eq!(c.next(), Some(5));
        \\    assert_eq!(c.next_back(), Some(1));
        \\    let data = [1u8,2,3,4,5];
        \\    let tail = data.chunks_exact(2).rev().next().unwrap();
        \\    assert_eq!(tail[0], 3);
        \\    let mut s = data.iter().copied().step_by(3);
        \\    assert_eq!(s.next_back(), Some(4));
        \\    assert_eq!(s.next(), Some(1));
        \\}
    );
}

test "swarm2 PartialOrd delegates to custom partial_cmp" {
    try run(
        \\use std::cmp::Ordering;
        \\#[derive(PartialEq)] struct Desc { n: usize }
        \\impl PartialOrd for Desc {
        \\    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        \\        other.n.partial_cmp(&self.n)
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let a = Desc { n: 4 };
        \\    let b = Desc { n: 1 };
        \\    assert!(a.lt(&b));
        \\    assert!(!a.ge(&b));
        \\}
    );
}

test "swarm2 reverse wide elements and unicode scalars" {
    try run(
        \\fn flip(a: &mut [(u64,u64)]) { a.reverse(); }
        \\#[test] fn check() {
        \\    let mut a = [(1u64, 2u64), (3,4), (5,6)];
        \\    flip(&mut a);
        \\    assert_eq!(a[0].1, 6);
        \\    assert_eq!(a[2].0, 1);
        \\    let mut v = vec![1u16, 2, 3];
        \\    v.reverse();
        \\    assert_eq!(v[2], 1);
        \\    let mut chars = "aβ".chars().rev();
        \\    assert_eq!(chars.next(), Some('β'));
        \\    assert_eq!(chars.next_back(), Some('a'));
        \\    let mut bytes = "xyz".bytes().rev();
        \\    assert_eq!(bytes.next(), Some(b'z'));
        \\}
    );
}

test "swarm2 selects the const specialized impl" {
    try run(
        \\struct Lanes<const N: usize> { value: usize }
        \\impl Lanes<8> { fn verify(&self) -> usize { self.value + 8 } }
        \\impl Lanes<16> { fn verify(&self) -> usize { self.value + 16 } }
        \\fn thin(v: &Lanes<8>) -> usize { v.verify() }
        \\fn fat(v: &Lanes<16>) -> usize { v.verify() }
        \\#[test] fn check() {
        \\    assert_eq!(thin(&Lanes::<8> { value: 1 }), 9);
        \\    assert_eq!(fat(&Lanes::<16> { value: 2 }), 18);
        \\}
    );
}

test "swarm2 env glob preserves local functions and joins Unix paths" {
    try run(
        \\use std::env::*;
        \\fn current_dir() -> u32 { 42 }
        \\#[test] fn check() {
        \\    assert_eq!(current_dir(), 42);
        \\    assert!(join_paths(["a:b"].iter().cloned()).is_err());
        \\    assert_eq!(join_paths(["a", "", "b"].iter().cloned()).unwrap().len(), 4);
        \\}
    );
}

test "swarm2 env glob mutates guest environment and snapshots variables" {
    try run(
        \\use std::env::*;
        \\#[test] fn check() {
        \\    unsafe { set_var("BLAZE_TEST_KEY", "first"); }
        \\    assert_eq!(var("BLAZE_TEST_KEY").unwrap(), "first");
        \\    let snapshot = vars_os();
        \\    unsafe { set_var("BLAZE_TEST_KEY", "next"); }
        \\    assert_eq!(var("BLAZE_TEST_KEY").unwrap(), "next");
        \\    unsafe { remove_var("BLAZE_TEST_KEY"); }
        \\    assert!(var_os("BLAZE_TEST_KEY").is_none());
        \\    assert!(snapshot.count() > 0);
        \\}
    );
}
