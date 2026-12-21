const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "generic FnMut byte lines support slice and Vec membership and byte array equality" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "byte_lines",
        \\fn visit<F: FnMut(&[u8]) -> Result<bool, std::io::Error>>(mut f: F) {
        \\    assert!(f(&[b'-']).unwrap());
        \\    assert!(!f(b"--").unwrap());
        \\    assert!(!f(b"x").unwrap());
        \\    assert!(f(b"x\x00").is_err());
        \\}
        \\#[test] fn check_lines() {
        \\    let ints: &[i32] = &[-3, 7];
        \\    assert!(ints.contains(&-3));
        \\    assert!(["abc", "def"].contains(&"def"));
        \\    assert!(![String::from("abc")].contains(&String::from("ab")));
        \\    visit(|slice| {
        \\        if slice.contains(&b'\x00') {
        \\            return Err(std::io::Error::other("NUL"));
        \\        }
        \\        let vec = vec![7u32, 42u32];
        \\        assert!(vec.contains(&42u32));
        \\        assert!(!vec.contains(&2u32));
        \\        Ok(slice == b"-")
        \\    });
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic parser callbacks accept qualified FromStr and closures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "callbacks",
        \\use std::str::FromStr;
        \\fn apply<F, T, E>(text: &str, f: F) -> Result<T, E>
        \\where F: FnOnce(&str) -> Result<T, E> { f(text) }
        \\#[test] fn check_callbacks() {
        \\    assert_eq!(apply("-1.25e1", <f32 as FromStr>::from_str).unwrap(), -12.5f32);
        \\    assert_eq!(apply("+.25", <f64 as FromStr>::from_str).unwrap(), 0.25f64);
        \\    let err = apply("1e-", <f64 as FromStr>::from_str).unwrap_err();
        \\    assert_eq!(err.to_string(), "invalid float literal");
        \\    let bad = apply("-10", |s| match s { "11" => Ok(0_i32), _ => Err("bad") });
        \\    assert_eq!(bad.unwrap_err(), "bad");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "closure path results specialize generic arguments and unit parameters stay bound" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "closure_path",
        \\fn wrap<P: AsRef<std::path::Path>>(p: P) -> std::path::PathBuf {
        \\    p.as_ref().to_path_buf()
        \\}
        \\fn after_unit(unit: (), n: usize) -> usize { let _ = unit; n }
        \\#[test] fn check_closure_path() {
        \\    let dir = std::path::Path::new("/tmp");
        \\    let make_git = || dir.join(".git");
        \\    assert_eq!(wrap(make_git()).to_str().unwrap(), "/tmp/.git");
        \\    assert_eq!(after_unit((), 7usize), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic method retains a concrete slice hint alongside a borrowed path" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_hint",
        \\use std::fs;
        \\use std::path::Path;
        \\struct Scan { ready: bool }
        \\impl Scan {
        \\    fn inspect<P: AsRef<Path>>(&self, path: P, entries: &[fs::DirEntry]) -> (Scan, Option<usize>) {
        \\        let _dir: &Path = path.as_ref();
        \\        (Scan { ready: self.ready }, Some(entries.len()))
        \\    }
        \\}
        \\fn allowed(scan: Option<&Scan>) -> bool {
        \\    scan.is_none_or(|s| s.ready)
        \\}
        \\#[test] fn check_slice_hint() {
        \\    let scan = Scan { ready: false };
        \\    let (next, count) = scan.inspect(Path::new("."), &[]);
        \\    assert_eq!(count.unwrap(), 0usize);
        \\    assert!(!allowed(Some(&next)));
        \\    assert!(allowed(None));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic slice calls infer elements from borrowed vectors, arrays and slices" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "generic_slice",
        \\fn join_all<P: AsRef<str>>(items: &[P]) -> usize {
        \\    items.len()
        \\}
        \\#[test] fn check_join_all() {
        \\    assert_eq!(join_all(&vec![String::from("a"), String::from("b")]), 2usize);
        \\    assert_eq!(join_all(&["x", "y"]), 2usize);
        \\    assert_eq!(join_all(&[String::from("z")][..]), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic struct variant through Self associated result and field inference" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "compound_map",
        \\struct Ser<W, F> { writer: W, fmt: F }
        \\enum Compound<'a, W: 'a, F: 'a> {
        \\    Map { ser: &'a mut Ser<W, F>, flag: bool },
        \\}
        \\trait Serializer {
        \\    type SerializeMap;
        \\    fn make(self) -> Result<Self::SerializeMap, ()>;
        \\}
        \\impl<'a, W, F> Serializer for &'a mut Ser<W, F> {
        \\    type SerializeMap = Compound<'a, W, F>;
        \\    fn make(self) -> Result<Self::SerializeMap, ()> {
        \\        Ok(Compound::Map { ser: self, flag: true })
        \\    }
        \\}
        \\trait SerializeMap<W> { fn write(self, value: W) -> bool; }
        \\impl<'a, W, F> SerializeMap<W> for Compound<'a, W, F> {
        \\    fn write(self, value: W) -> bool {
        \\        match self {
        \\            Compound::Map { ser, flag } => { ser.writer = value; flag }
        \\        }
        \\    }
        \\}
        \\#[test] fn check_map() {
        \\    let writer = 0u32;
        \\    let fmt = 1u8;
        \\    let mut s = Ser { writer, fmt };
        \\    if let Ok(map) = (&mut s).make() { assert!(map.write(42u32)); }
        \\    assert_eq!(s.writer, 42u32);
        \\    let inferred = Compound::Map { flag: false, ser: &mut s };
        \\    assert!(!inferred.write(7u32));
        \\    assert_eq!(s.writer, 7u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "struct inference follows a dereferenced mutable match binding" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "projected_field",
        \\struct Buffer<T> { value: T }
        \\struct View<'a, T> { buf: &'a mut Buffer<T> }
        \\enum Slot<'a, T> { Full { buf: &'a mut Buffer<T> } }
        \\fn update(slot: &mut Slot<u64>) {
        \\    match slot {
        \\        Slot::Full { buf } => {
        \\            let view = View { buf: *buf };
        \\            view.buf.value = 40;
        \\            buf.value += 2;
        \\        }
        \\    }
        \\}
        \\#[test] fn check_reborrow() {
        \\    let mut buf: Buffer<u64> = Buffer { value: 0u64 };
        \\    let mut slot: Slot<u64> = Slot::Full { buf: &mut buf };
        \\    update(&mut slot);
        \\    assert_eq!(buf.value, 42);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "builtin associated defaults use the concrete impl target" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "builtin_default",
        \\use std::{borrow::Cow, ffi::OsStr, path::Path, vec::Vec};
        \\trait ByteVec: Sized + Default {
        \\    fn from_path_lossy(path: &Path) -> Cow<'_, [u8]> {
        \\        Vec::from_os_str_lossy(path.as_os_str())
        \\    }
        \\    fn from_os_str_lossy(s: &OsStr) -> Cow<'_, [u8]> {
        \\        #[cfg(unix)]
        \\        fn imp(s: &OsStr) -> Cow<'_, [u8]> {
        \\            use std::os::unix::ffi::OsStrExt;
        \\            Cow::Borrowed(s.as_bytes())
        \\        }
        \\        imp(s)
        \\    }
        \\    fn make() -> Self { Self::default() }
        \\}
        \\impl ByteVec for Vec<u8> {}
        \\#[test] fn check_bytes() {
        \\    assert_eq!(Vec::make().len(), 0usize);
        \\    match Vec::from_path_lossy(Path::new("abc")) {
        \\        Cow::Borrowed(bytes) => assert_eq!(bytes, b"abc".as_slice()),
        \\        Cow::Owned(_) => assert!(false),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "qualified From infers the Formatter specialization from a borrowed source" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "formatter_from",
        \\struct AK { a: usize }
        \\struct BK { b: usize }
        \\struct A(AK);
        \\struct B(BK);
        \\mod error {
        \\    use crate::{A, B, AK, BK};
        \\    pub struct Formatter<'e, E> { kind: &'e E }
        \\    impl<'e> From<&'e A> for Formatter<'e, AK> {
        \\        fn from(x: &'e A) -> Self { Self { kind: &x.0 } }
        \\    }
        \\    impl<'e> From<&'e B> for Formatter<'e, BK> {
        \\        fn from(x: &'e B) -> Self { Self { kind: &x.0 } }
        \\    }
        \\    pub trait Kind { fn number(&self) -> usize; }
        \\    impl Kind for AK { fn number(&self) -> usize { self.a + 1 } }
        \\    impl Kind for BK { fn number(&self) -> usize { self.b + 2 } }
        \\    impl<'e, E: Kind> Formatter<'e, E> {
        \\        pub fn fmt(&self, f: usize) -> usize { self.kind.number() + f }
        \\    }
        \\}
        \\impl A { fn fmt(&self, f: usize) -> usize { crate::error::Formatter::from(self).fmt(f) } }
        \\impl B { fn fmt(&self, f: usize) -> usize { crate::error::Formatter::from(self).fmt(f) } }
        \\#[test] fn check_formatter() {
        \\    assert_eq!(A(AK { a: 10 }).fmt(3), 14);
        \\    assert_eq!(B(BK { b: 20 }).fmt(4), 26);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "chained into resolves a lifetime bound and infers borrowed From sources" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "into_view",
        \\struct View<'h> { bytes: &'h [u8], flag: bool }
        \\impl<'h> View<'h> {
        \\    fn new<H: ?Sized + AsRef<[u8]>>(h: &'h H) -> View<'h> {
        \\        View { bytes: h.as_ref(), flag: false }
        \\    }
        \\    fn earliest(mut self, yes: bool) -> View<'h> {
        \\        self.flag = yes;
        \\        self
        \\    }
        \\}
        \\impl<'h, H: ?Sized + AsRef<[u8]>> From<&'h H> for View<'h> {
        \\    fn from(h: &'h H) -> View<'h> { View::new(h) }
        \\}
        \\fn check_view<'h, I: Into<View<'h>>>(input: I) -> usize {
        \\    let v = input.into().earliest(true);
        \\    assert!(v.flag);
        \\    v.bytes.len()
        \\}
        \\#[test] fn convert_borrowed() {
        \\    assert_eq!(check_view(b"hello".as_slice()), 5usize);
        \\    assert_eq!(check_view("world"), 5usize);
        \\    assert_eq!(check_view(b"abc"), 3usize);
        \\}
        \\#[test] fn convert_identity() {
        \\    assert_eq!(check_view(View::new("xy")), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "convert_", 2);
}

test "unannotated as_ref selects the target from where and inline bounds" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "as_ref_bounds",
        \\struct Buffer<P> { data: P }
        \\impl<P> Buffer<P> where P: AsRef<[u8]> {
        \\    fn first(&self) -> u8 {
        \\        let bytes = self.data.as_ref();
        \\        bytes[0]
        \\    }
        \\}
        \\fn change<P: AsMut<[u8]>>(p: &mut P) {
        \\    let bytes = p.as_mut();
        \\    bytes[0] = 7u8;
        \\}
        \\fn count_bytes<I, P>(items: I) -> usize
        \\where I: IntoIterator<Item = P>, P: AsRef<[u8]> {
        \\    let mut count = 0usize;
        \\    for (i, pat) in items.into_iter().enumerate() {
        \\        let pat = pat.as_ref();
        \\        for (depth, &b) in pat.iter().enumerate() {
        \\            count += 1usize;
        \\        }
        \\    }
        \\    count
        \\}
        \\fn as_str_len<P: AsRef<str>>(p: P) -> usize {
        \\    let s = p.as_ref();
        \\    s.len()
        \\}
        \\fn as_path_check<P: AsRef<std::path::Path>>(p: P) -> bool {
        \\    let path = p.as_ref();
        \\    path.is_absolute()
        \\}
        \\#[test] fn check_bytes() {
        \\    assert_eq!(count_bytes(["é", "abc"]), 5usize);
        \\    let text = "abc";
        \\    assert_eq!(count_bytes([&text, &text]), 6usize);
        \\    let owned = vec![String::from("ab"), String::from("c")];
        \\    assert_eq!(count_bytes(owned), 3usize);
        \\    let bytes: [&[u8]; 2] = [b"a".as_slice(), b"bc".as_slice()];
        \\    assert_eq!(count_bytes(bytes), 3usize);
        \\    let buffer = Buffer { data: "abc" };
        \\    assert_eq!(buffer.first(), b'a');
        \\    let mut data = [0u8, 1u8];
        \\    change(&mut data);
        \\    assert_eq!(data[0], 7u8);
        \\}
        \\#[test] fn check_str() {
        \\    assert_eq!(as_str_len(String::from("abc")), 3usize);
        \\    assert_eq!(as_str_len("é"), 2usize);
        \\}
        \\#[test] fn check_path() {
        \\    assert!(as_path_check("/abc"));
        \\    assert!(!as_path_check(String::from("abc")));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "AsRef byte target for an associated item inferred from a borrowed Vec" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "as_ref_borrowed_vec",
        \\fn generic_as_ref<I, P>(items: I) -> usize
        \\where I: IntoIterator<Item = P>, P: AsRef<[u8]> {
        \\    let mut n = 0usize;
        \\    for item in items.into_iter() {
        \\        let bytes = item.as_ref();
        \\        for &byte in bytes.iter() { n += byte as usize; }
        \\    }
        \\    n
        \\}
        \\#[test] fn check_borrowed() {
        \\    let items = vec![String::from("ab"), String::from("c")];
        \\    assert_eq!(generic_as_ref(&items), 294usize);
        \\    assert_eq!(items.len(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "nested argument impl Trait specializes borrowed receivers, callbacks and containers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "nested_apit",
        \\trait Counter {
        \\    fn read(&self) -> usize;
        \\    fn apply(&mut self, f: impl Fn(usize) -> usize);
        \\}
        \\struct A { value: usize }
        \\struct B { value: usize }
        \\impl Counter for A {
        \\    fn read(&self) -> usize { self.value }
        \\    fn apply(&mut self, f: impl Fn(usize) -> usize) { self.value = f(self.value); }
        \\}
        \\impl Counter for B {
        \\    fn read(&self) -> usize { self.value * 10usize }
        \\    fn apply(&mut self, f: impl Fn(usize) -> usize) { self.value = f(self.value) + 2usize; }
        \\}
        \\fn count(r: &impl Counter) -> usize { r.read() }
        \\fn bump(r: &mut impl Counter) { r.apply(|x| x + 1usize); }
        \\fn add(r: &mut impl Counter, amount: usize) { r.apply(|x| x + amount); }
        \\fn first(rs: &[impl Counter]) -> usize { rs[0usize].read() }
        \\fn both<T>(pair: (&impl Counter, &impl Counter), extra: T) -> usize {
        \\    pair.0.read() + pair.1.read()
        \\}
        \\fn optional(r: Option<impl Counter>) -> usize {
        \\    match r { Some(v) => v.read(), None => 0usize }
        \\}
        \\#[test] fn check_receivers() {
        \\    let mut a = A { value: 4usize };
        \\    let mut b = B { value: 4usize };
        \\    bump(&mut a);
        \\    bump(&mut b);
        \\    assert_eq!(a.value, 5usize);
        \\    assert_eq!(b.value, 7usize);
        \\    assert_eq!(count(&a), 5usize);
        \\    assert_eq!(count(&b), 70usize);
        \\    assert_eq!(both((&a, &b), 0usize), 75usize);
        \\    add(&mut a, 3usize);
        \\    assert_eq!(a.value, 8usize);
        \\}
        \\#[test] fn check_containers() {
        \\    let items = [B { value: 3usize }];
        \\    assert_eq!(first(&items), 30usize);
        \\    assert_eq!(optional(Some(A { value: 6usize })), 6usize);
        \\    assert_eq!(optional(Some(B { value: 6usize })), 60usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "variant turbofish preserves payload types without an expected type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "variant_turbofish",
        \\fn f<P, G, N>(p: P) -> usize
        \\where P: IntoIterator<Item = G>, G: IntoIterator<Item = Option<N>>, N: AsRef<str> {
        \\    let mut total = 0usize;
        \\    for group in p.into_iter() {
        \\        for item in group.into_iter() {
        \\            if let Some(name) = item {
        \\                let text = name.as_ref();
        \\                total += text.len();
        \\            }
        \\        }
        \\    }
        \\    total
        \\}
        \\#[test] fn check_nested() {
        \\    assert_eq!(f([[None::<&str>]]), 0usize);
        \\    assert_eq!(f([[Some::<&str>("abc")]]), 3usize);
        \\}
        \\#[test] fn check_option() {
        \\    let a = Option::<u32>::None;
        \\    let b = Option::None::<u32>;
        \\    assert_eq!(a.unwrap_or(1u32), 1u32);
        \\    assert_eq!(b.unwrap_or(2u32), 2u32);
        \\    assert!(core::option::Option::<u32>::None.is_none());
        \\    assert!(std::option::Option::<u32>::None.is_none());
        \\    assert_eq!(Option::<u32>::Some(3).unwrap(), 3u32);
        \\    assert_eq!(Some::<_>("abc").unwrap().len(), 3usize);
        \\}
        \\#[test] fn check_result() {
        \\    let ok = Ok::<u32, &str>(5);
        \\    let err = Err::<u32, &str>("e");
        \\    assert_eq!(match ok { Ok(n) => n, Err(s) => s.len() as u32 }, 5u32);
        \\    assert_eq!(err.unwrap_or(7u32), 7u32);
        \\    assert_eq!(Result::<u32, &str>::Ok(8).unwrap(), 8u32);
        \\    assert_eq!(Result::<u32, &str>::Err("e").unwrap_err(), "e");
        \\    assert_eq!(Ok::<_, &str>(9u32).unwrap(), 9u32);
        \\    assert_eq!(Err::<usize, _>("e").unwrap_err().len(), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "seven argument call projects matcher references through nested FnMut bounds" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "matcher_callback",
        \\trait MyMatcher {
        \\    type Captures;
        \\    type Error;
        \\    fn capture_index(&self, name: &str) -> Option<usize>;
        \\}
        \\impl<'a, M: MyMatcher + ?Sized> MyMatcher for &'a M {
        \\    type Captures = M::Captures;
        \\    type Error = M::Error;
        \\    fn capture_index(&self, name: &str) -> Option<usize> {
        \\        (**self).capture_index(name)
        \\    }
        \\}
        \\struct ConcreteMatcher { offset: usize }
        \\struct Groups { byte: u8 }
        \\impl MyMatcher for ConcreteMatcher {
        \\    type Captures = Groups;
        \\    type Error = u32;
        \\    fn capture_index(&self, name: &str) -> Option<usize> {
        \\        Some(self.offset + name.len())
        \\    }
        \\}
        \\impl Groups {
        \\    fn interpolate<N>(&self, mut lookup: N, dst: &mut Vec<u8>)
        \\    where N: FnMut(&str) -> Option<usize> {
        \\        if lookup("id") == Some(5usize) { dst.push(self.byte); }
        \\    }
        \\}
        \\fn run_with<M, F>(
        \\    m: M, a: &[u8], b: &[u8], r: std::ops::Range<usize>,
        \\    caps: &mut M::Captures, dst: &mut Vec<u8>, mut f: F,
        \\) -> Result<(), M::Error>
        \\where M: MyMatcher, F: FnMut(&M::Captures, &mut Vec<u8>) -> bool {
        \\    dst.extend(&a[r.start..r.end]);
        \\    if f(caps, dst) { dst.extend(b); }
        \\    Ok(())
        \\}
        \\struct Space { dst: Vec<u8>, caps: Groups, matches: Vec<usize> }
        \\fn replace(matcher: &ConcreteMatcher, space: &mut Space) -> Result<(), u32> {
        \\    let &mut Space { ref mut dst, ref mut caps, ref mut matches } = space;
        \\    let range = 1usize..2usize;
        \\    run_with(matcher, b"ab", b"!", range.clone(), caps, dst, |caps, dst| {
        \\        let start = dst.len();
        \\        caps.interpolate(|name| matcher.capture_index(name), dst);
        \\        matches.push(dst.len() - start);
        \\        true
        \\    })
        \\}
        \\#[test] fn check_replace() {
        \\    let matcher = ConcreteMatcher { offset: 3 };
        \\    let mut space = Space { dst: Vec::new(), caps: Groups { byte: 42 }, matches: Vec::new() };
        \\    assert!(replace(&matcher, &mut space).is_ok());
        \\    assert_eq!(space.matches[0], 1usize);
        \\    assert_eq!(space.dst.len(), 3usize);
        \\    assert_eq!(space.dst[0], b'b');
        \\    assert_eq!(space.dst[1], 42u8);
        \\    assert_eq!(space.dst[2], b'!');
        \\    let borrowed = &matcher;
        \\    let result: Result<(), u32> = run_with(
        \\        &borrowed, b"xy", b"!", 0usize..1usize, &mut space.caps, &mut space.dst,
        \\        |caps, dst| { dst.push(caps.byte); false },
        \\    );
        \\    assert!(result.is_ok());
        \\    assert_eq!(space.dst.len(), 5usize);
        \\    assert_eq!(space.dst[3], b'x');
        \\    assert_eq!(space.dst[4], 42u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_replace", 1);
}

test "generic From infers the target from an Option payload" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "option_from",
        \\struct Entry { v: u32 }
        \\struct Wrapper<'a, T> { value: Option<&'a T> }
        \\impl<'a, T> From<Option<&'a T>> for Wrapper<'a, T> {
        \\    fn from(value: Option<&'a T>) -> Self { Self { value } }
        \\}
        \\#[test] fn check_option() {
        \\    let e = Entry { v: 13 };
        \\    let w = Wrapper::from(Some(&e));
        \\    match w.value {
        \\        Some(r) => assert_eq!(r.v, 13u32),
        \\        None => assert!(false),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_option", 1);
}

test "memory and numeric calls use the concrete layout and bit width" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "memory_numeric",
        \\use core::mem;
        \\fn bytes<T>(value: &T) -> usize { mem::size_of_val(value) }
        \\#[test] fn check_memory_numeric() {
        \\    let words = [3u32, 4, 5];
        \\    let part: &[u32] = &words[1..];
        \\    assert_eq!(bytes(&words), 12usize);
        \\    assert_eq!(core::mem::size_of_val(part), 8usize);
        \\    assert_eq!(mem::size_of_val(&part), 16usize);
        \\    assert_eq!(usize::max_value(), usize::MAX);
        \\    assert_eq!(i16::min_value(), i16::MIN);
        \\    assert_eq!(u128::max_value(), u128::MAX);
        \\    assert_eq!(<f32>::from_bits(0x3f800000u32), 1.0f32);
        \\    assert_eq!(f64::from_bits(0x8000000000000000u64).to_bits(), 0x8000000000000000u64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "ffi imports dispatch to the nominal core impl and respect local owners" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "core",
        \\pub mod ffi {
        \\    pub struct CStr;
        \\    impl CStr { pub fn from_ptr(n: i32) -> i32 { n + 1 } }
        \\}
        \\use std::ffi::CStr as Borrowed;
        \\struct CStr;
        \\impl CStr { fn from_ptr(n: i32) -> i32 { n + 2 } }
        \\#[test] fn check_ffi() {
        \\    assert_eq!(Borrowed::from_ptr(41), 42);
        \\    assert_eq!(std::ffi::CStr::from_ptr(41), 42);
        \\    assert_eq!(CStr::from_ptr(41), 43);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "path calls prefer scoped functions and preserve pointer addresses" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "path_priority",
        \\mod thread { pub fn available_parallelism() -> usize { 47 } }
        \\mod mem { pub fn size_of<T>() -> usize { 41 } }
        \\use mem::size_of;
        \\use core::ptr::with_exposed_provenance_mut as exposed;
        \\#[test] fn check_paths() {
        \\    assert_eq!(thread::available_parallelism(), 47usize);
        \\    assert_eq!(size_of::<u8>(), 41usize);
        \\    let a: *const u32 = core::ptr::without_provenance(13usize);
        \\    let b = std::ptr::without_provenance_mut::<u32>(17usize);
        \\    let c = core::ptr::with_exposed_provenance::<u16>(23usize);
        \\    let d: *mut u8 = exposed(29usize);
        \\    assert_eq!(a as usize + b as usize + c as usize + d as usize, 82usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "reflexive From inside a nested iterator result" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "reflexive_from",
        \\struct Failure(u32);
        \\impl From<u32> for Failure { fn from(n: u32) -> Self { Failure(n + 1) } }
        \\fn next(input: Result<u32, Failure>) -> Option<Result<u32, Failure>> {
        \\    match input {
        \\        Ok(n) => Some(Ok(n)),
        \\        Err(err) => return Some(Err(From::from(err))),
        \\    }
        \\}
        \\#[test] fn check_identity() {
        \\    match next(Err(Failure(41))) {
        \\        Some(Err(e)) => assert_eq!(e.0, 41),
        \\        _ => panic!(),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
