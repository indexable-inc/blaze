const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

pub fn run(src: []const u8) !void {
    const gpa = std.testing.allocator;
    var loaded = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm21f", src, .{ .include_tests = true });
    defer loaded.deinit(gpa);
    const ws = &loaded;
    const jit = @import("../../../codegen/jit.zig");
    const arm = @import("../../../codegen/aarch64.zig");
    const opt = @import("../../../ir/opt.zig");
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = "",
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    try @import("../../../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    for (out.test_fns.items) |entry| {
        const result = try arena.callTestWithTimeout(entry.fn_id, 5000);
        errdefer std.debug.print("failed {s}\n", .{entry.name});
        try std.testing.expect(result == .passed);
    }
}

test {
    _ = @import("io.zig");
    _ = @import("iterators.zig");
    _ = @import("collections.zig");
}

test "swarm21f dispatch through nested trait object references" {
    try run(
        \\trait ReadValue { fn value(&self) -> u32; }
        \\struct Number { n: u32 }
        \\impl ReadValue for Number { fn value(&self) -> u32 { self.n } }
        \\fn read(x: &&&dyn ReadValue) -> u32 { x.value() }
        \\fn read_box(x: &&Box<dyn ReadValue>) -> u32 { x.value() }
        \\#[test] fn check() {
        \\    let number = Number { n: 13 };
        \\    let view: &dyn ReadValue = &number;
        \\    let boxed: Box<dyn ReadValue> = Box::new(Number { n: 27 });
        \\    assert_eq!(read(&&view), 13);
        \\    assert_eq!(read_box(&&boxed), 27);
        \\}
    );
}

test "swarm21f generic error conversion and borrowed option adapters" {
    try run(
        \\use std::fmt::Display;
        \\use std::sync::Arc;
        \\fn err<E: Display>(e: E) -> String { e.to_string() }
        \\#[test] fn check() {
        \\    let result: Result<u32, u32> = Err(42);
        \\    assert_eq!(result.map_err(err).unwrap_err(), "42");
        \\    let value = Arc::new(9u32);
        \\    let default = &3u32;
        \\    assert_eq!(*Some(&value).map_or(default, Arc::as_ref), 9);
        \\    let absent: Option<&Arc<u32>> = None;
        \\    assert_eq!(*absent.map_or(default, Arc::as_ref), 3);
        \\    assert_eq!(Some("owned").map(str::to_owned).unwrap(), "owned");
        \\}
    );
}

test "swarm21f ASCII, character patterns and string replacement" {
    try run(
        \\#[test] fn check() {
        \\    let bytes: &[u8] = &[65u8, 128];
        \\    assert!(!bytes.is_ascii());
        \\    assert!("fizz".is_ascii());
        \\    assert!("fizz".contains(&['a', 'z']));
        \\    assert!(!"foo".contains(&['a', 'z']));
        \\    let mut s = String::from("abcd");
        \\    s.replace_range(1..3, "xyz");
        \\    assert_eq!(s.as_str(), "axyzd");
        \\}
    );
}

test "swarm21f checked multiples and transposing nested results" {
    try run(
        \\#[test] fn check() {
        \\    assert_eq!(13u32.checked_next_multiple_of(5).unwrap(), 15);
        \\    assert!(255u8.checked_next_multiple_of(2).is_none());
        \\    let a: Option<Result<u32, u32>> = Some(Err(17));
        \\    assert_eq!(a.transpose().unwrap_err(), 17);
        \\    let b: Result<Option<u32>, u32> = Ok(Some(23));
        \\    assert_eq!(b.transpose().unwrap().unwrap(), 23);
        \\}
    );
}

test "swarm21f exact slice pattern binds both words of a slice" {
    try run(
        \\fn read(parts: &[&[u8]]) -> usize {
        \\    if let [part] = parts { return part.len() + part[1] as usize; }
        \\    0
        \\}
        \\#[test] fn check() {
        \\    let a: &[u8] = &[3u8, 7];
        \\    assert_eq!(read(&[a, a]), 0);
        \\    assert_eq!(read(&[a]), 9);
        \\}
    );
}

test "swarm21f slice rest checks both ends and binds suffix" {
    try run(
        \\fn read(values: &[u8]) -> u8 {
        \\    if let [2, .., x, 8] = values { return x; }
        \\    0
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(read(&[2, 8]), 0);
        \\    assert_eq!(read(&[2, 4, 8]), 4);
        \\    assert_eq!(read(&[2, 4, 6, 8]), 6);
        \\    assert_eq!(read(&[2, 4, 6, 9]), 0);
        \\    assert_eq!(read(&[1, 4, 6, 8]), 0);
        \\}
    );
}

test "swarm21f range pattern evaluates named constants" {
    try run(
        \\const LOW: usize = 3;
        \\const HIGH: usize = 4 * 3;
        \\fn inside(n: usize) -> bool {
        \\    match n { LOW..=HIGH => true, _ => false }
        \\}
        \\#[test] fn check() {
        \\    assert!(!inside(2));
        \\    assert!(inside(3));
        \\    assert!(inside(12));
        \\    assert!(!inside(13));
        \\}
    );
}

test "swarm21f reference operands use the integer value" {
    try run(
        \\fn split(value: &u8) {
        \\    assert_eq!(value & 15, 11);
        \\    assert_eq!(value >> 4, 10);
        \\}
        \\#[test] fn check() { split(&171u8); }
    );
}

test "swarm21f qualified tuple constructor" {
    try run(
        \\mod items { pub mod units { pub struct Count(pub u32); } }
        \\#[test] fn check() {
        \\    let n = items::units::Count(37u32);
        \\    assert_eq!(n.0, 37);
        \\}
    );
}

test "swarm21f imported unit and Self tuple constructors" {
    try run(
        \\enum State { Empty, Full(u32) }
        \\use State::Empty;
        \\impl State {
        \\    fn make(n: u32) -> Self { Self::Full(n) }
        \\}
        \\fn read(s: State) -> u32 {
        \\    match s { State::Empty => 0, State::Full(n) => n }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(read(Empty), 0);
        \\    assert_eq!(read(State::make(17)), 17);
        \\}
    );
}

test "swarm21f continued format captures a constant alongside thirteen arguments" {
    try run(
        \\const COUNT: usize = 13;
        \\#[test] fn check() {
        \\    let text = format!(
        \\        "{COUNT}: {} {} {} {} {} {} \
        \\         {} {} {} {} {} {} {}",
        \\        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13
        \\    );
        \\    assert_eq!(text, "13: 1 2 3 4 5 6 7 8 9 10 11 12 13");
        \\}
    );
}

test "swarm21f result map drop preserves errors" {
    try run(
        \\fn value(ok: bool) -> Result<u32, u8> {
        \\    if ok { Ok(42u32) } else { Err(3u8) }
        \\}
        \\fn discard(ok: bool) -> Result<(), u8> {
        \\    value(ok).map(drop)
        \\}
        \\#[test] fn check() {
        \\    assert!(discard(true).is_ok());
        \\    assert_eq!(discard(false).unwrap_err(), 3u8);
        \\}
    );
}

test "swarm21f argument errors convert to boxed errors" {
    try run(
        \\fn value(item: Option<String>) -> Result<String, Box<dyn std::error::Error>> {
        \\    let v = item.ok_or_else(|| format!("missing"))?;
        \\    Ok(v)
        \\}
        \\#[test] fn check() {
        \\    assert!(value(None).is_err());
        \\    assert!(value(Some(String::new())).is_ok());
        \\}
    );
}

test "swarm21f debug builder formats nested floats" {
    try run(
        \\use std::fmt;
        \\#[derive(Debug)]
        \\struct Point { x: f64 }
        \\struct Line { start: Point }
        \\impl fmt::Debug for Line {
        \\    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        \\        f.debug_struct("Line").field("start", &self.start).finish()
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let line = Line { start: Point { x: 1.25 } };
        \\    let text = format!("{:?}", line);
        \\    assert!(text.contains("1.25"));
        \\}
    );
}

test "swarm21f binding captures every nested or pattern alternative" {
    try run(
        \\fn escape(ch: char) -> char {
        \\    match ch { c @ ('"' | '\\' | '/') => c, _ => 'x' }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(escape('"'), '"');
        \\    assert_eq!(escape('\\'), '\\');
        \\    assert_eq!(escape('/'), '/');
        \\    assert_eq!(escape('q'), 'x');
        \\}
    );
}

test "swarm21f offset_of includes padding and nested field offsets" {
    try run(
        \\use core::mem::offset_of;
        \\#[repr(C)] struct Pair { first: u8, second: u64 }
        \\#[repr(C)] struct Outer { tag: u32, inner: Pair }
        \\#[test] fn check() {
        \\    assert_eq!(core::mem::offset_of!(Pair, first), 0);
        \\    assert_eq!(offset_of!(Pair, second), 8);
        \\    assert_eq!(offset_of!(Outer, inner.second), 16);
        \\}
    );
}

test "swarm21f null pointers and cloned Arc pointer identity" {
    try run(
        \\use core::ptr::{null, null_mut};
        \\use std::sync::Arc;
        \\#[test] fn check() {
        \\    assert!(null::<u8>().is_null());
        \\    assert!(null_mut::<u32>().is_null());
        \\    let a = Arc::new(7u32);
        \\    let b = Arc::clone(&a);
        \\    assert!(!Arc::as_ptr(&a).is_null());
        \\    assert!(Arc::as_ptr(&a) == Arc::as_ptr(&b));
        \\}
    );
}

test "swarm21f catch_unwind returns the closure value" {
    try run(
        \\#[test] fn check() {
        \\    assert_eq!(std::panic::catch_unwind(|| 42u32).unwrap(), 42);
        \\}
    );
}

test "swarm21f byte string pattern matches the full slice" {
    try run(
        \\fn hello(bytes: &[u8]) -> bool {
        \\    match bytes { b"hello" => true, _ => false }
        \\}
        \\#[test] fn check() {
        \\    assert!(hello(b"hello"));
        \\    assert!(!hello(b"hellx"));
        \\    assert!(!hello(b"hell"));
        \\}
    );
}

test "swarm21f alternate lowercase hex includes the prefix" {
    try run(
        \\#[test] fn check() {
        \\    assert_eq!(format!("{:#x}", 42u32), "0x2a");
        \\}
    );
}

test "swarm21f downstream struct and call infer distinct const array lengths" {
    try run(
        \\struct Header { bytes: [u8; 4] }
        \\fn field<const N: usize>(byte: u8) -> Result<[u8; N], ()> { Ok([byte; N]) }
        \\fn pair(bytes: [u8; 2]) -> u8 { bytes[1] }
        \\#[test] fn check() {
        \\    let bytes = field(7).unwrap();
        \\    let header = Header { bytes };
        \\    assert_eq!(header.bytes[3], 7);
        \\    let other = field(9).unwrap();
        \\    assert_eq!(pair(other), 9);
        \\}
    );
}

test "swarm21f nested struct variant checks the inner discriminant" {
    try run(
        \\enum Event { Skip, Change { old: u32, new: u32 } }
        \\fn delta(event: Option<Event>) -> u32 {
        \\    if let Some(Event::Change { old, new }) = event { return new - old; }
        \\    0
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(delta(Some(Event::Change { old: 4, new: 9 })), 5);
        \\    assert_eq!(delta(Some(Event::Skip)), 0);
        \\    assert_eq!(delta(None), 0);
        \\}
    );
}

test "swarm21f expected success type selects associated trait function" {
    try run(
        \\trait Make { fn make() -> Result<Self, u8>; }
        \\impl Make for u16 { fn make() -> Result<Self, u8> { Ok(7) } }
        \\fn build() -> Result<u16, u8> {
        \\    let value: u16 = Make::make()?;
        \\    Ok(value)
        \\}
        \\#[test] fn check() { assert_eq!(build().unwrap(), 7); }
    );
}

test "swarm21f references compare record values across allocations" {
    try run(
        \\#[derive(PartialEq)] struct Key([u8; 2]);
        \\#[test] fn check() {
        \\    let a = Key([1, 2]);
        \\    let b = Key([1, 2]);
        \\    assert!(&a == &b);
        \\    assert!(&a != &Key([1, 3]));
        \\}
    );
}

test "swarm21f chained bitwise operators call record trait implementations" {
    try run(
        \\use std::ops::{BitOr, BitAnd};
        \\#[derive(Clone, Copy)] struct Bits(u8);
        \\impl BitOr for Bits {
        \\    type Output = Self;
        \\    fn bitor(self, rhs: Self) -> Self { Bits(self.0 | rhs.0) }
        \\}
        \\impl BitAnd for Bits {
        \\    type Output = Self;
        \\    fn bitand(self, rhs: Self) -> Self { Bits(self.0 & rhs.0) }
        \\}
        \\#[test] fn check() { assert_eq!(((Bits(3) | Bits(4)) & Bits(6)).0, 6); }
    );
}

test "scalar patterns inspect borrowed option payloads in tuples" {
    try run(
        \\fn classify(data: &[u8]) -> u8 {
        \\    match (data.get(0), data.len()) {
        \\        (Some(4), 1) => 1,
        \\        (Some(5..=8), 1) => 2,
        \\        _ => 0,
        \\    }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(classify(&[4]), 1);
        \\    assert_eq!(classify(&[7]), 2);
        \\    assert_eq!(classify(&[9]), 0);
        \\    assert_eq!(classify(&[]), 0);
        \\}
    );
}

test "swarm21f empty leading variant keeps subsequent integer width" {
    try run(
        \\#[test] fn check() {
        \\    let values = [None, Some(5u16)];
        \\    assert_eq!(values[1].unwrap().to_be_bytes().len(), 2);
        \\}
    );
}

test "swarm21f initially empty option retains a later vector payload" {
    try run(
        \\#[test] fn check() {
        \\    let mut opt = None;
        \\    for n in [7u8] { opt = Some(vec![n, 2]); }
        \\    assert_eq!(opt, Some(vec![7u8, 2]));
        \\}
    );
}

test "swarm21f constant enum slices outlive the producing call" {
    try run(
        \\enum E { A, B(u8), C }
        \\fn values() -> &'static [E] { &[E::A, E::C] }
        \\#[test] fn check() {
        \\    let items = values();
        \\    assert!(matches!(items[1], E::C));
        \\}
    );
}

test "nested option equality honors user-defined equality" {
    try run(
        \\struct Entry { id: u32, cached: u32 }
        \\impl PartialEq for Entry {
        \\    fn eq(&self, other: &Self) -> bool { self.id == other.id }
        \\}
        \\#[test] fn check() {
        \\    let a = Some(Entry { id: 1, cached: 2 });
        \\    assert!(a == Some(Entry { id: 1, cached: 3 }));
        \\    assert!(a != Some(Entry { id: 2, cached: 2 }));
        \\}
    );
}

test "volatile pointer operations preserve neighboring bytes" {
    try run(
        \\#[test] fn check() {
        \\    let mut bytes = [1u8, 2, 3];
        \\    let ptr = &mut bytes[1] as *mut u8;
        \\    unsafe {
        \\        ptr.write_volatile(9);
        \\        assert_eq!(ptr.read_volatile(), 9);
        \\    }
        \\    assert_eq!(bytes, [1u8, 9, 3]);
        \\}
    );
}

test "zero-sized drop guards run once on scope exit and early drop" {
    try run(
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\struct Guard;
        \\impl Drop for Guard {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\fn enter(early: bool) {
        \\    let _g = Guard;
        \\    if early {
        \\        return;
        \\    }
        \\}
        \\#[test] fn check() {
        \\    enter(false);
        \\    enter(true);
        \\    {
        \\        let g = Guard;
        \\        std::mem::drop(g);
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\}
    );
}

test "sk3 5+ generic parameters compile and run without OOB panic" {
    try run(
        \\struct Five<A, B, C, D, E> { a: A, b: B, c: C, d: D, e: E }
        \\impl<A, B, C, D, E> Five<A, B, C, D, E> {
        \\    fn first(&self) -> &A { &self.a }
        \\    fn last(&self) -> &E { &self.e }
        \\}
        \\#[test] fn check() {
        \\    let five = Five { a: 1u32, b: 2u32, c: 3u32, d: 4u32, e: 5u64 };
        \\    assert_eq!(*five.first(), 1);
        \\    assert_eq!(*five.last(), 5);
        \\}
    );
}

test "sk3 const aggregate rvalue mutation does not SIGSEGV and const int width validation" {
    try run(
        \\const ARR: [u32; 8] = [8, 7, 6, 5, 4, 3, 2, 1];
        \\#[derive(Clone, Copy)]
        \\struct Boxed { a: u64, b: u64 }
        \\impl Boxed {
        \\    fn bump(&mut self) -> u64 { self.a += 10; self.a + self.b }
        \\}
        \\const BOXED: Boxed = Boxed { a: 1, b: 2 };
        \\const OK_MIN: i8 = -128;
        \\const OK_CAST: i8 = 200 as i8;
        \\enum E1 { A = 1 }
        \\enum E2 { A = 2 }
        \\const C: E1 = E1::A;
        \\const D: E2 = E2::A;
        \\#[test] fn check() {
        \\    ARR.sort();
        \\    assert_eq!(ARR[0], 8);
        \\    assert_eq!(ARR[7], 1);
        \\    let r = BOXED.bump();
        \\    assert_eq!(r, 13);
        \\    assert_eq!(BOXED.a, 1);
        \\    assert_eq!(OK_MIN, -128);
        \\    assert_eq!(OK_CAST, -56);
        \\    assert_eq!(C as u32, 1);
        \\    assert_eq!(D as u32, 2);
        \\}
    );

    const gpa = std.testing.allocator;
    for ([_][]const u8{
        "const X: i8 = 200; #[test] fn check() { let _ = X; }",
        "const A: [i8; 2] = [1, 200]; #[test] fn check() { let _ = A[0]; }",
        "enum E1 { A = 1 } enum E2 { A = 2 } const C: E1 = E2::A; #[test] fn check() { let _ = C; }",
    }) |src| {
        var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm21f", src, .{ .include_tests = true });
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tc = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tc.deinit(gpa);
        if (lowerWorkspace(gpa, &ws, &res, &tc, .{ .test_mode = true })) |result| {
            var out = result;
            defer out.deinit(gpa);
            std.debug.print("unexpectedly lowered {s}\n", .{src});
            return error.TestExpectedError;
        } else |err| {
            try std.testing.expectEqual(error.InvalidLiteral, err);
        }
    }
}
