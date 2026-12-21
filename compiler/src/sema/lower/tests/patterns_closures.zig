const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "mutable enum patterns borrow the original payload through a dereference" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "payload_borrow",
        \\enum Printer { Standard(usize), Summary(usize) }
        \\fn advance(printer: &mut Printer) {
        \\    match *printer {
        \\        Printer::Standard(ref mut p) => { *p += 1usize; }
        \\        Printer::Summary(ref mut p) => { *p += 2usize; }
        \\    }
        \\}
        \\#[test] fn check_borrow() {
        \\    let mut printer = Printer::Summary(3usize);
        \\    advance(&mut printer);
        \\    match printer {
        \\        Printer::Standard(_) => assert!(false),
        \\        Printer::Summary(n) => assert_eq!(n, 5usize),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "clone visits active payloads and calls custom Clone inside a vector" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "nested_clone",
        \\struct Number { n: usize }
        \\impl Clone for Number {
        \\    fn clone(&self) -> Self { Number { n: self.n + 1 } }
        \\}
        \\#[derive(Clone)]
        \\enum Entry { Empty, Values(Vec<Number>) }
        \\#[derive(Clone)]
        \\struct Config { value: Option<Result<Entry, Number>> }
        \\#[test] fn check_nested() {
        \\    let cfg = Config { value: Some(Ok(Entry::Values(vec![Number { n: 4usize }]))) };
        \\    let copy = cfg.clone();
        \\    match copy.value.unwrap().unwrap() {
        \\        Entry::Values(items) => assert_eq!(items[0].n, 5usize),
        \\        Entry::Empty => assert!(false),
        \\    }
        \\    let err: Result<Entry, Number> = Err(Number { n: 7usize });
        \\    match err.clone() {
        \\        Err(number) => assert_eq!(number.n, 8usize),
        \\        Ok(_) => assert!(false),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "structural ordering compares active variants and lexicographic prefixes" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "structural_order",
        \\use std::cmp::Ordering;
        \\#[test] fn check_depth() {
        \\    let none: Option<usize> = None;
        \\    let lo = Some(2usize);
        \\    let hi = Some(3usize);
        \\    assert!(none < lo && none <= none && hi > lo && lo >= lo);
        \\    assert!(hi.is_some() && lo.is_some() && lo < hi);
        \\    assert_eq!(none.cmp(&none), Ordering::Equal);
        \\    assert_eq!(hi.partial_cmp(&lo).unwrap(), Ordering::Greater);
        \\}
        \\#[test] fn check_lexical() {
        \\    let a = (1usize, "z");
        \\    let b = (2usize, "a");
        \\    let c = (2usize, "ab");
        \\    assert!(a < b && b <= b && c > b && c >= c);
        \\    assert!("a" < "ab" && "z" <= "z" && "b" > "aa" && "ab" >= "ab");
        \\    assert_eq!(b.cmp(&c), Ordering::Less);
        \\    let short = String::from("a");
        \\    let long = String::from("ab");
        \\    assert!(short < long);
        \\}
        \\#[test] fn check_result() {
        \\    let ok: Result<usize, usize> = Ok(9usize);
        \\    let err: Result<usize, usize> = Err(1usize);
        \\    assert!(ok < err && err < Err(2usize) && ok > Ok(8usize));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "lower regression patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "patterns",
        \\use std::borrow::Cow;
        \\fn classify(c: Cow<'_, str>) -> usize {
        \\    match c {
        \\        Cow::Borrowed("") => 0,
        \\        Cow::Borrowed(_) => 1,
        \\        Cow::Owned(s) => s.len(),
        \\    }
        \\}
        \\#[test] fn check_cow() {
        \\    assert_eq!(classify(Cow::Borrowed("")), 0);
        \\    assert_eq!(classify(Cow::Borrowed("hi")), 1);
        \\    assert_eq!(classify(Cow::Owned(String::from("hi"))), 2);
        \\    let mut lines: Vec<Cow<'_, str>> = Vec::new();
        \\    let line = "hello world";
        \\    let mut result = if line.is_empty() { Cow::Owned(String::new()) } else { Cow::from("") };
        \\    result += &line[0..5];
        \\    result += &line[5..];
        \\    lines.push(result);
        \\    let mut out = String::new();
        \\    for part in lines.iter() { out.push_str(part); }
        \\    assert_eq!(out, line);
        \\}
        \\#[test] fn check_result() {
        \\    let e: Result<&u32, usize> = Err(0);
        \\    assert_eq!(match e { Ok(&7) => 1, Err(1) => 2, Err(0) => 3, _ => 4 }, 3);
        \\    let v: Result<usize, &u32> = Ok(0);
        \\    assert_eq!(match v { Err(&7) => 1, Ok(1) => 2, Ok(0) => 3, _ => 4 }, 3);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "closure deduplicates strings with an inferred captured HashSet and Vec" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "captured_patterns",
        \\#[test] fn check_patterns() {
        \\    let mut seen = std::collections::HashSet::new();
        \\    let mut patterns = Vec::with_capacity(4usize);
        \\    let mut add = |pat: String| {
        \\        if !seen.contains(&pat) {
        \\            seen.insert(pat.clone());
        \\            patterns.push(pat);
        \\        }
        \\    };
        \\    add(String::from("a"));
        \\    add(String::from("a"));
        \\    add(String::from("b"));
        \\    assert_eq!(patterns.len(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "structural equality and clone recurse through token alternates" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "recursive_tokens",
        \\#[derive(Clone, Debug, Eq, PartialEq)]
        \\struct Tokens(Vec<Token>);
        \\#[derive(Clone, Debug, Eq, PartialEq)]
        \\enum Token { Literal(char), Alternates(Vec<Tokens>) }
        \\#[test] fn check_tokens() {
        \\    let token = Token::Alternates(vec![Tokens(vec![Token::Literal('a')])]);
        \\    let copy = token.clone();
        \\    assert_eq!(format!("{:?}", copy).as_str(), "Alternates([Tokens([Literal('a')])])");
        \\    assert!(token == copy);
        \\    assert!(copy != Token::Alternates(vec![Tokens(vec![Token::Literal('b')])]));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "closure resolves a module imported by a grouped block use" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "block_module",
        \\mod sub { pub struct Config; }
        \\mod outer {
        \\    pub mod a {
        \\        pub struct A;
        \\        impl A { pub fn value() -> usize { 2 } }
        \\    }
        \\    pub mod b { pub mod sub {
        \\        pub struct Config(pub usize);
        \\        impl Config { pub fn new() -> Self { Config(40) } }
        \\    } }
        \\}
        \\#[test] fn check_grouped_use() {
        \\    use outer::{a::A, b::sub};
        \\    let g = || sub::Config::new();
        \\    assert_eq!(g().0 + A::value(), 42);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "closure local static unsizes an included array with a zero-sized alignment field" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "payload.bin", .data = "\x00\xff\x42" });
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\struct Block<B: ?Sized, A> { marker: [A; 0], data: B }
        \\#[test] fn check_local() {
        \\    let read = || {
        \\        static VALUE: &Block<[u8], u64> = &Block {
        \\            marker: [],
        \\            #[cfg(target_endian = "big")]
        \\            data: [0u8],
        \\            #[cfg(target_endian = "little")]
        \\            data: *include_bytes!("payload.bin"),
        \\        };
        \\        let bytes: &[u8] = &VALUE.data;
        \\        bytes
        \\    };
        \\    let bytes = read();
        \\    assert_eq!(bytes.len(), 3usize);
        \\    assert_eq!(bytes[1], 255u8);
        \\    assert_eq!((bytes.as_ptr() as usize) % 8usize, 0usize);
        \\    assert_eq!(read().as_ptr() as usize, bytes.as_ptr() as usize);
        \\    static VALUE: &[u8] = include_bytes!("payload.bin");
        \\    assert_eq!(VALUE[2], 66u8);
        \\}
    });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_local", 1);
}

test "inferred remap closure preserves nested ordered newtypes from repeated constants" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "state_remap",
        \\#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        \\pub struct SmallIndex(u32);
        \\#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        \\pub struct StateID(SmallIndex);
        \\impl StateID {
        \\    pub const ZERO: StateID = StateID(SmallIndex(0));
        \\}
        \\mod dfa {
        \\    pub const DEAD: crate::StateID = crate::StateID::ZERO;
        \\}
        \\mod other {
        \\    pub struct StateID(pub u32);
        \\    impl StateID {
        \\        pub const ZERO: StateID = StateID(99);
        \\    }
        \\}
        \\use crate::dfa::DEAD;
        \\struct Special { min_match: StateID, max_match: StateID }
        \\fn update(target: &mut Special) {
        \\    let as_index = |id: StateID| -> usize { (id.0).0 as usize };
        \\    let mut parts = vec![DEAD; 4];
        \\    let mut ids = vec![DEAD; 4];
        \\    parts[1] = StateID(SmallIndex(2));
        \\    ids[2] = StateID(SmallIndex(3));
        \\    let remap = |old| ids[as_index(parts[as_index(old)])];
        \\    let id = StateID(SmallIndex(1));
        \\    let x = remap(id);
        \\    if x < target.min_match { target.min_match = x; }
        \\    if x > target.max_match { target.max_match = x; }
        \\}
        \\#[test] fn check_remap() {
        \\    assert_eq!((other::StateID::ZERO).0, 99u32);
        \\    assert_eq!((DEAD.0).0, 0u32);
        \\    let mut target = Special { min_match: StateID(SmallIndex(4)), max_match: DEAD };
        \\    update(&mut target);
        \\    assert_eq!((target.min_match.0).0, 3u32);
        \\    assert_eq!((target.max_match.0).0, 3u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_remap", 1);
}

test "if and while let chains short circuit and scope bindings to the success path" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "let_chains",
        \\fn decode(flag: bool, count: usize, be: bool) -> usize {
        \\    let read = 7usize;
        \\    let mut calls = 0usize;
        \\    if flag && count == 0 && let Some((read, written)) = if be {
        \\        calls += 1;
        \\        Some((1usize, 2usize))
        \\    } else {
        \\        calls += 1;
        \\        Some((3usize, 4usize))
        \\    } {
        \\        assert_eq!(calls, 1usize);
        \\        read * 10 + written
        \\    } else {
        \\        assert_eq!(calls, 0usize);
        \\        read
        \\    }
        \\}
        \\#[test] fn check_decode() {
        \\    assert_eq!(decode(true, 0, true), 12usize);
        \\    assert_eq!(decode(true, 0, false), 34usize);
        \\    assert_eq!(decode(false, 0, true), 7usize);
        \\    assert_eq!(decode(true, 1, false), 7usize);
        \\}
        \\fn sum(opt1: Option<usize>, opt2: Option<usize>) -> usize {
        \\    if let Some(a) = opt1 && a > 5 && let Some(b) = opt2 { a + b } else { 0 }
        \\}
        \\#[test] fn check_sum() {
        \\    assert_eq!(sum(Some(6usize), Some(2usize)), 8usize);
        \\    assert_eq!(sum(Some(5usize), Some(2usize)), 0usize);
        \\    assert_eq!(sum(None, Some(2usize)), 0usize);
        \\    assert_eq!(sum(Some(6usize), None), 0usize);
        \\}
        \\#[test] fn check_capture() {
        \\    let a = 9usize;
        \\    let mut result = 0usize;
        \\    if let Some(a) = Some(2usize) && let Some(b) = Some(a + 1usize) && b > a {
        \\        let add = || a + b;
        \\        result = add();
        \\    }
        \\    assert_eq!(result, 5usize);
        \\    assert_eq!(a, 9usize);
        \\}
        \\fn take(mut limit: usize) -> usize {
        \\    let mut iter = vec![2usize, 3usize, 4usize].into_iter();
        \\    let mut total = 0usize;
        \\    let v = 10usize;
        \\    while limit > 0 && let Some(v) = iter.next() {
        \\        total += v;
        \\        limit -= 1;
        \\    }
        \\    total * v + iter.next().unwrap_or(0usize)
        \\}
        \\#[test] fn check_take() {
        \\    assert_eq!(take(0), 2usize);
        \\    assert_eq!(take(2), 54usize);
        \\    assert_eq!(take(5), 90usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "lowered semantics break pair" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "break_pair",
        \\#[test] fn check_break_pair() {
        \\    let text = loop { break "hello"; };
        \\    assert_eq!(text, "hello");
        \\    let a = [1u8, 2u8, 3u8];
        \\    let part = loop { break &a[1..]; };
        \\    assert_eq!(part.len(), 2usize);
        \\    let wide = loop { break 0x1_0000_0000_0000_0000u128; };
        \\    assert_eq!(wide >> 64, 1u128);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics drop move" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "drop_move",
        \\use std::cell::Cell;
        \\thread_local! { static DROPS: Cell<u32> = const { Cell::new(0) }; }
        \\struct Marker;
        \\impl Drop for Marker {
        \\    fn drop(&mut self) { DROPS.with(|c| c.set(c.get() + 1)); }
        \\}
        \\fn take_marker(x: Marker) {}
        \\fn return_marker() -> Marker { let x = Marker; return x; }
        \\#[test] fn check_drop_move() {
        \\    { let a = Marker; std::mem::forget(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 0));
        \\    { let a = Marker; let b = a; }
        \\    DROPS.with(|c| assert_eq!(c.get(), 1));
        \\    { let a = Marker; std::mem::drop(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 2));
        \\    { let a = return_marker(); take_marker(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\    { let b = loop { let a = Marker; break a; }; }
        \\    DROPS.with(|c| assert_eq!(c.get(), 4));
        \\    { let a = Marker; let take = |x: Marker| {}; take(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 5));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
