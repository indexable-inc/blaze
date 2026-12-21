const root = @import("../../lower.zig");
const std = root.std;

test "generic Borrow collects references from slices of references and boxes" {
    const source =
        \\use std::borrow::Borrow;
        \\struct S { x: i32, y: i32 }
        \\fn addr(h: &&S) -> usize {
        \\    let borrowed: &S = h.borrow();
        \\    borrowed as *const S as usize
        \\}
        \\#[inline(never)]
        \\fn sum_refs(items: &[&S]) -> i32 { items[0].x + items[1].y }
        \\fn read<H: Borrow<S>>(slice: &[H]) -> i32 {
        \\    let v = slice.iter().map(|h| h.borrow()).collect::<Vec<&S>>();
        \\    sum_refs(&v)
        \\}
        \\#[test] fn check() {
        \\    let a = S { x: 11, y: 17 };
        \\    let b = S { x: 23, y: 31 };
        \\    let refs = [&a, &b];
        \\    assert_eq!(addr(&refs[0]), &a as *const S as usize);
        \\    assert_eq!(read(&refs), 42);
        \\    let boxes = [Box::new(b), Box::new(a)];
        \\    assert_eq!(read(&boxes), 40);
        \\}
    ;
    try runCheck("borrow_slice", source);
}

test "raw pointers compare addresses before metadata without reading pointees" {
    try runCheck("raw_pointer_comparison",
        \\#[test] fn check() {
        \\    let bytes = [97u8, 0, 97];
        \\    let start = bytes.as_ptr();
        \\    let end = unsafe { start.add(1) };
        \\    assert!(start < end);
        \\    assert!(start <= end);
        \\    assert!(end > start);
        \\    assert!(!(start >= end));
        \\    assert!(start == start);
        \\    assert!(start != end);
        \\    let first = &bytes[0..1] as *const [u8];
        \\    let last = &bytes[2..3] as *const [u8];
        \\    let both = &bytes[0..2] as *const [u8];
        \\    assert!(first != last);
        \\    assert!(!(first == last));
        \\    assert!(first < both);
        \\    assert!(first != both);
        \\    assert!(both < last);
        \\}
    );
}

test "labeled continue from inner while rechecks outer while condition" {
    try runCheck("labeled_continue",
        \\#[test] fn check() {
        \\    let mut i = 0;
        \\    let mut visits = 0;
        \\    'outer: while i < 3 {
        \\        i += 1;
        \\        let mut j = 0;
        \\        while j < 2 {
        \\            j += 1;
        \\            visits += 1;
        \\            continue 'outer;
        \\        }
        \\        visits += 10;
        \\    }
        \\    assert_eq!(visits, 3);
        \\}
    );
}

test "labeled continue from nested slice iterators" {
    try runCheck("labeled_iter_continue",
        \\#[test] fn check() {
        \\    let slice: &[i32] = &[1, 2, 3];
        \\    let inner: &[i32] = &[1, 3];
        \\    let mut sum = 0;
        \\    'outer: for x in slice.iter() {
        \\        for y in inner.iter() {
        \\            if *x == *y { continue 'outer; }
        \\        }
        \\        sum += *x;
        \\    }
        \\    assert_eq!(sum, 2);
        \\}
    );
}

fn runCheck(name: []const u8, source: []const u8) !void {
    const jit = @import("../../../codegen/jit.zig");
    const arm = @import("../../../codegen/aarch64.zig");
    const opt = @import("../../../ir/opt.zig");
    const gpa = std.testing.allocator;
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, name, source, .{ .include_tests = true });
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
    try @import("../../../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    try std.testing.expect(try arena.callTestWithTimeout(out.test_fns.items[0].fn_id, 5000) == .passed);
}

test "live regression Arc<dyn SubTrait> default method borrows the original descriptor" {
    try runCheck("arc_iter_borrow",
        \\use std::sync::Arc;
        \\struct Iter<'a, T> { owner: &'a T }
        \\trait Base {
        \\    fn value(&self) -> usize;
        \\    fn iter(&self) -> Result<Iter<'_, Self>, usize> where Self: Sized {
        \\        Ok(Iter { owner: self })
        \\    }
        \\}
        \\trait SubTrait: Base {}
        \\struct Source { n: usize }
        \\impl Base for Source { fn value(&self) -> usize { self.n } }
        \\impl SubTrait for Source {}
        \\impl Base for Arc<dyn SubTrait> {
        \\    fn value(&self) -> usize { (**self).value() }
        \\}
        \\impl<'a, T: Base> Iter<'a, T> {
        \\    fn next(&mut self) -> Option<usize> { Some(self.owner.value()) }
        \\}
        \\struct Outer<'a>(Iter<'a, Arc<dyn SubTrait>>);
        \\struct Core { source: Arc<dyn SubTrait> }
        \\fn make(core: &Core) -> Outer<'_> { Outer(core.source.iter().unwrap()) }
        \\fn dirty_stack(i: usize) -> u64 {
        \\    let words = [0x5555555555555555u64; 128];
        \\    words[i]
        \\}
        \\#[test] fn check() {
        \\    let source: Arc<dyn SubTrait> = Arc::new(Source { n: 42 });
        \\    let core = Core { source };
        \\    let mut outer = make(&core);
        \\    assert_eq!(dirty_stack(17), 0x5555555555555555u64);
        \\    assert_eq!(outer.0.next().unwrap(), 42usize);
        \\}
    );
}

test "live regression Option<u64> field receives a clean inferred Some payload" {
    try runCheck("option_payload",
        \\struct Core { line_number: Option<u64> }
        \\fn dirty_stack(i: usize) -> u64 {
        \\    let words = [0x5555555555555555u64; 128];
        \\    words[i]
        \\}
        \\fn make(flag: bool) -> Core {
        \\    let n = if flag { Some(1) } else { None };
        \\    Core { line_number: n }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(dirty_stack(17), 0x5555555555555555u64);
        \\    let core = make(true);
        \\    assert_eq!(core.line_number.unwrap(), 1u64);
        \\}
    );
}

test "live regression tuple field into Vec preserves length and first byte" {
    try runCheck("tuple_into_vec",
        \\use std::ops::Deref;
        \\struct Inner(Vec<u8>);
        \\impl Deref for Inner {
        \\    type Target = Vec<u8>;
        \\    fn deref(&self) -> &Self::Target { &self.0 }
        \\}
        \\impl From<Inner> for Vec<u8> {
        \\    fn from(inner: Inner) -> Self { inner.0 }
        \\}
        \\struct Separator(Inner);
        \\impl Separator {
        \\    fn into_bytes(self) -> Vec<u8> { self.0.into() }
        \\}
        \\#[test] fn check() {
        \\    let v = Separator(Inner(vec![b':'])).into_bytes();
        \\    assert_eq!(v.len(), 1usize);
        \\    assert_eq!(v[0], b':');
        \\}
    );
}

test "comparison operators and assertions borrow scalar RHS for overloaded traits" {
    try runCheck("mixed_comparison",
        \\struct Flag(u8);
        \\impl PartialEq for Flag {
        \\    fn eq(&self, other: &Flag) -> bool { (self.0 != 0) == (other.0 != 0) }
        \\}
        \\impl PartialEq<bool> for Flag {
        \\    fn eq(&self, other: &bool) -> bool { (self.0 != 0) == *other }
        \\}
        \\impl PartialOrd<bool> for Flag {
        \\    fn partial_cmp(&self, other: &bool) -> Option<core::cmp::Ordering> {
        \\        (self.0 != 0).partial_cmp(other)
        \\    }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(Flag(0), false);
        \\    assert_ne!(Flag(2), false);
        \\    assert_eq!(Flag(2), Flag(1));
        \\    assert!(Flag(2) == true);
        \\    assert!(Flag(0) < true);
        \\    assert!(Flag(2) >= true);
        \\}
    );
}

test "slice trait defaults resolve both sibling defaults and required methods" {
    try runCheck("slice_default_self",
        \\trait Decode {
        \\    fn unit() -> u8;
        \\    fn one() -> u8 { Self::unit() }
        \\    fn read() -> u8 { Self::one() }
        \\}
        \\impl Decode for [u8] {
        \\    fn unit() -> u8 { 42 }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(<[u8]>::read(), 42u8);
        \\}
    );
}

test "block constant loop carries mutable bindings independently of its caller" {
    try runCheck("const_loop",
        \\fn bits(c: u8) -> bool {
        \\    const MASK: u128 = {
        \\        let mut c = 0u8;
        \\        let mut mask = 0u128;
        \\        while c < 4 {
        \\            mask |= 1u128 << c;
        \\            c += 1;
        \\        }
        \\        mask
        \\    };
        \\    ((MASK >> c) & 1) != 0
        \\}
        \\#[test] fn check() {
        \\    assert!(bits(3));
        \\    assert!(!bits(4));
        \\}
    );
}

test "Display flags survive reborrows and nested default formatting" {
    try runCheck("display_flags",
        \\use std::fmt;
        \\struct Label(u8);
        \\impl fmt::Display for Label {
        \\    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        \\        if self.0 == 0 { return f.write_str(if f.alternate() { "alt" } else { "plain" }); }
        \\        write!(f, "{}", Label(0))?;
        \\        let mut writer = Some(f);
        \\        if let Some(out) = &mut writer {
        \\            if out.alternate() { out.write_str("!")?; }
        \\        }
        \\        Ok(())
        \\    }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(Label(1).to_string(), "plain");
        \\    assert_eq!(format!("{:#}", Label(1)), "plain!");
        \\    assert_eq!(format!("{:#}", Label(0)), "alt");
        \\}
    );
}

test "borrowed Result slice constrains Vec element before closure capture" {
    try runCheck("result_vec_capture",
        \\fn collect(expected: &[u8]) {
        \\    let mut result = Ok(Vec::with_capacity(expected.len()));
        \\    let mut append = |item: Result<u8, u32>| {
        \\        if let Ok(buf) = &mut result {
        \\            match item {
        \\                Ok(b) => buf.push(b),
        \\                Err(e) => result = Err(e),
        \\            }
        \\        }
        \\    };
        \\    append(Ok(97));
        \\    append(Ok(98));
        \\    assert_eq!(result.as_deref(), Ok(expected));
        \\}
        \\#[test] fn check() { collect(b"ab"); }
    );
}

test "front integration block macro declares local items visible to later statements" {
    try runCheck("block_macro_items",
        \\#[test] fn check() {
        \\    macro_rules! declare {
        \\        ($name:ident, $base:ident, $read:ident) => {
        \\            struct $name { value: i32 }
        \\            static $base: i32 = 40;
        \\            fn $read(x: $name) -> i32 { x.value + $base }
        \\        };
        \\    }
        \\    declare!(Elem, BASE, read);
        \\    let item = Elem { value: 2 };
        \\    assert_eq!(read(item), 42);
        \\    assert_eq!(BASE, 40);
        \\}
    );
}

test "front integration local enum variants resolve by path, glob and alias" {
    try runCheck("block_enum",
        \\#[test] fn check() {
        \\    enum State { A, B }
        \\    use State::*;
        \\    use State::B as End;
        \\    assert_eq!(State::B as usize, 1);
        \\    assert_eq!(A as usize, 0);
        \\    assert_eq!(End as usize, 1);
        \\}
    );
}

test "front integration assertion macros accept messages and typed preconditions" {
    try runCheck("assert_utilities",
        \\#[test] fn check() {
        \\    assert_matches!(42, 42, "m");
        \\    assert_unsafe_precondition!(check_library_ub, "m", (x: usize = 2, y: usize = 3) => x < y);
        \\}
    );
}

test "front integration nested call preserves inner error and independent sibling" {
    const gpa = std.testing.allocator;
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "nested_error",
        \\enum E { V { x: i32 } }
        \\fn take(_: E) {}
        \\#[test] fn check() {
        \\    let bad = take(E::V { x: missing() });
        \\    another();
        \\    assert_eq!(format!("{bad}"), "");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try root.lowerWorkspace(gpa, &ws, &res, &tc, .{ .test_mode = true, .collect_errors = 200 });
    defer out.deinit(gpa);
    try std.testing.expectEqual(2, out.diagnostics.items.len);
    for (out.diagnostics.items, [_][]const u8{ "missing", "another" }, 4..) |diag, symbol, line| {
        try std.testing.expectEqualStrings("UnknownFunction", diag.kind);
        try std.testing.expectEqualStrings(symbol, diag.symbol);
        try std.testing.expectEqual(line, diag.line);
    }
}

test "front integration C strings retain the NUL through borrowed function arguments" {
    try runCheck("c_string_literal",
        \\use core::ffi::CStr;
        \\fn inspect(name: &CStr) {
        \\    assert_eq!(name.to_bytes().len(), 2);
        \\    assert_eq!(name.to_bytes_with_nul().len(), 3);
        \\    assert_eq!(unsafe { *name.as_ptr().add(2) }, 0);
        \\}
        \\#[test] fn check() {
        \\    inspect(c"ab");
        \\    inspect(cr"\n");
        \\    let raw = cr#""""#;
        \\    assert_eq!(raw.to_bytes()[0], 34u8);
        \\    inspect(raw);
        \\}
    );
}

test "loop dispatch reloads a mutable unit enum after labelled continue" {
    try runCheck("enum_dispatch",
        \\mod core {
        \\    #[derive(Copy, Clone)] pub enum Step { Start, Next, Done }
        \\    use self::Step::*;
        \\    pub struct Machine { pub state: core::Step }
        \\    pub fn run(m: &mut Machine) -> u32 {
        \\        let mut state = m.state;
        \\        let mut visits = 0u32;
        \\        'dispatch: loop {
        \\            visits += 1;
        \\            assert!(visits <= 3);
        \\            match state {
        \\                Start => loop { state = Next; continue 'dispatch; },
        \\                Next => { state = Done; },
        \\                Done => break,
        \\            }
        \\        }
        \\        m.state = state;
        \\        visits
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let mut m = core::Machine { state: core::Step::Start };
        \\    assert_eq!(core::run(&mut m), 3);
        \\    assert_eq!(core::run(&mut m), 1);
        \\}
    );
}

test "byte slice pattern preserves reference array stride across maps" {
    try runCheck("slice_pattern_stride",
        \\fn decode(input: &[u8]) -> u32 {
        \\    input.chunks_exact(2)
        \\        .map(|pair| match pair { [a, b] => [a, b], _ => unreachable!() })
        \\        .map(|[&a, &b]| (a as u32) * 256 + b as u32)
        \\        .sum::<u32>()
        \\}
        \\#[test] fn check() {
        \\    let pair = [1u8, 2];
        \\    let bytes = [1u8, 2, 3, 4, 5];
        \\    assert_eq!(decode(&pair), 258);
        \\    assert_eq!(decode(&bytes[..4]), 1030);
        \\    assert_eq!(bytes[4], 5);
        \\}
    );
}

test "slice views preserve byte width through conversions and closure capture" {
    try runCheck("slice_views",
        \\use core::cell::Cell;
        \\fn read(bytes: &[u8]) -> u16 {
        \\    let pair = bytes.iter().as_slice().try_into().unwrap_or_default();
        \\    u16::from_le_bytes(pair)
        \\}
        \\fn update(bytes: &mut [u8]) {
        \\    let cells = Cell::from_mut(bytes).as_slice_of_cells();
        \\    cells[1].set(cells[0].get());
        \\}
        \\#[test] fn check() {
        \\    let mut data = [7u8, 3];
        \\    assert_eq!(read(&data), 775);
        \\    assert_eq!(read(&data[..1]), 0);
        \\    update(&mut data);
        \\    let mut out = vec![];
        \\    let mut append = |part: &[u8]| out.extend_from_slice(part);
        \\    append(&data);
        \\    assert_eq!(out.as_slice(), &[7u8, 7]);
        \\}
    );
}

test "fmt writer failure stops a nested Display before the next write" {
    try runCheck("fmt_stop",
        \\use std::fmt::{self, Write};
        \\struct Reject { calls: usize }
        \\impl Write for Reject {
        \\    fn write_str(&mut self, s: &str) -> fmt::Result {
        \\        self.calls += 1;
        \\        assert_eq!(s, "first");
        \\        Err(fmt::Error)
        \\    }
        \\}
        \\struct Stream { n: usize }
        \\impl fmt::Display for Stream {
        \\    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        \\        f.write_str("first")?;
        \\        assert_eq!(self.n, 0);
        \\        f.write_char('x')
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let mut out = Reject { calls: 0 };
        \\    assert!(write!(out, "{}tail", Stream { n: 1 }).is_err());
        \\    assert_eq!(out.calls, 1);
        \\}
    );
}

test "library collision generic Vec keeps its own trait implementation" {
    try runCheck("local_vec",
        \\struct Vec<T> { value: T }
        \\trait Score { fn score(&self) -> i32; }
        \\impl<T> Score for Vec<T> { fn score(&self) -> i32 { 42 } }
        \\#[test] fn check() {
        \\    let v = Vec { value: 7i32 };
        \\    assert_eq!(v.score(), 42);
        \\}
    );
}

test "library collision Option uses the declared discriminant" {
    try runCheck("local_option",
        \\enum Option { Some(i32), Other, None }
        \\fn score(x: Option) -> i32 {
        \\    match x { Option::Some(n) => n, Option::Other => 1, Option::None => 42 }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(score(Option::None), 42);
        \\    assert_eq!(score(Option::Some(17)), 17);
        \\}
    );
}

test "library collision trait collect on an array" {
    try runCheck("local_collect",
        \\trait Score { fn collect(&self) -> i32; }
        \\impl Score for [i32; 2] { fn collect(&self) -> i32 { self[0] + self[1] } }
        \\#[test] fn check() { assert_eq!([17i32, 25].collect(), 42); }
    );
}

test "library collision Vec constructor infers the declared return type" {
    try runCheck("local_vec_new",
        \\struct Vec { value: i32 }
        \\impl Vec { fn new() -> Self { Self { value: 42 } } }
        \\fn identity<T>(x: T) -> T { x }
        \\#[test] fn check() { assert_eq!(identity(Vec::new()).value, 42); }
    );
}

test "library collision Vec with next and collect is not an iterator" {
    try runCheck("local_vec_trait",
        \\struct Vec { value: i32 }
        \\trait Score {
        \\    fn next(&self) -> Option<i32>;
        \\    fn collect(&self) -> i32;
        \\}
        \\impl Score for Vec {
        \\    fn next(&self) -> Option<i32> { None }
        \\    fn collect(&self) -> i32 { self.value }
        \\}
        \\#[test] fn check() {
        \\    let v = Vec { value: 42 };
        \\    assert!(v.next().is_none());
        \\    assert_eq!(v.collect(), 42);
        \\}
    );
}

test "library collision Vec constructor inside a closure returns a scalar" {
    try runCheck("local_vec_scalar",
        \\struct Vec;
        \\impl Vec { fn new() -> i32 { 42 } }
        \\fn apply<T, F: FnOnce() -> T>(f: F) -> T { f() }
        \\#[test] fn check() { assert_eq!(apply(|| Vec::new()), 42); }
    );
}

test "library collision a user Receiver owns its iter method" {
    try runCheck("local_receiver",
        \\struct Receiver { value: i32 }
        \\impl Receiver { fn iter(&self) -> i32 { self.value } }
        \\#[test] fn check() {
        \\    let receiver = Receiver { value: 42 };
        \\    assert_eq!(receiver.iter(), 42);
        \\}
    );
}
