const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "boxed generic iterators poll only on demand" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\use std::cell::Cell;
        \\fn passthrough<'a, I: Iterator<Item = usize> + 'a>(it: I)
        \\    -> Box<dyn Iterator<Item = usize> + 'a> { Box::new(it) }
        \\#[test] fn check_stream() {
        \\    let polls = Cell::new(0usize);
        \\    let source = (1usize..6usize).filter_map(|n| {
        \\        polls.set(polls.get() + 1usize);
        \\        if n == 2usize { None } else { Some(n) }
        \\    });
        \\    let mut it = passthrough(source);
        \\    // Catch eager collection before running the unbounded case.
        \\    assert_eq!(polls.get(), 0usize);
        \\    assert_eq!(it.next(), Some(1usize));
        \\    assert_eq!(polls.get(), 1usize);
        \\    assert_eq!(it.next(), Some(3usize));
        \\    assert_eq!(polls.get(), 3usize);
        \\    let infinite = std::iter::repeat(7usize).map(|x| x + 1);
        \\    let mut stream = passthrough(infinite);
        \\    assert_eq!(stream.next(), Some(8usize));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "owned vector cursor persists across calls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cursor",
        \\type Cursor = std::vec::IntoIter<usize>;
        \\fn make(v: Vec<usize>) -> Cursor { v.into_iter() }
        \\fn boxed<'a>(v: Vec<usize>) -> Box<dyn Iterator<Item = usize> + 'a> {
        \\    Box::new(v.into_iter().map(|n| n + 1))
        \\}
        \\fn drain(it: impl Iterator<Item = usize>) -> Cursor {
        \\    it.collect::<Vec<_>>().into_iter()
        \\}
        \\fn forward<I: IntoIterator<Item = usize>>(it: I) -> Cursor {
        \\    drain(it.into_iter().map(Into::into))
        \\}
        \\fn project(v: Vec<usize>, first: bool) -> Box<dyn Iterator<Item = usize>> {
        \\    fn attach(it: impl Iterator<Item = usize>, f: impl Fn(usize) -> usize)
        \\        -> impl Iterator<Item = (usize, usize)> {
        \\        it.map(move |n| (n, f(n)))
        \\    }
        \\    let rows: Vec<_> = match first {
        \\        true => attach(v.into_iter(), |n| n + 1usize).collect(),
        \\        false => attach(v.into_iter(), |n| n + 2usize).collect(),
        \\    };
        \\    Box::new(rows.into_iter().map(|(_, key)| key))
        \\}
        \\#[test] fn check_cursor() -> Result<(), usize> {
        \\    let mut projected = 0usize;
        \\    for key in project(vec![2usize, 3usize], false) { projected += key; }
        \\    assert_eq!(projected, 9usize);
        \\    let mut sum = 0usize;
        \\    for n in boxed(vec![1usize, 2usize]) { sum += n; }
        \\    assert_eq!(sum, 5usize);
        \\    let mut forwarded = forward((1usize..4usize).map(|n| n + 1));
        \\    assert_eq!(forwarded.next(), Some(2usize));
        \\    assert_eq!(forwarded.count(), 2usize);
        \\    let mut it = make(vec![2usize, 4usize, 6usize, 8usize]);
        \\    assert_eq!(it.next(), Some(2usize));
        \\    assert_eq!(it.as_slice().len(), 3usize);
        \\    assert_eq!(it.clone().count(), 3usize);
        \\    assert_eq!(it.size_hint().0, 3usize);
        \\    let rest: Vec<usize> = it.clone().collect();
        \\    assert_eq!(rest.iter().position(|&n| n == 6usize), Some(1usize));
        \\    let mut total = 0usize;
        \\    for n in it.clone() { total += n; }
        \\    assert_eq!(total, 18usize);
        \\    assert_eq!(it.nth(1), Some(6usize));
        \\    let tail = &mut it;
        \\    assert_eq!(tail.len(), 1usize);
        \\    assert_eq!(tail.next_back(), Some(8usize));
        \\    assert_eq!(it.as_slice().len(), 0usize);
        \\    assert!(it.next().is_none());
        \\    Ok(())
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "iterator closure preserves a qualified Result alias and lazy Option fallback" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_iter",
        \\struct Error { other: bool }
        \\mod events {
        \\    pub struct Error { pub level: usize }
        \\    impl Error { pub fn depth(&self) -> usize { self.level } }
        \\    pub type Result<T> = ::std::result::Result<T, Error>;
        \\}
        \\struct Cursor { pending: Option<events::Result<usize>> }
        \\impl Iterator for Cursor {
        \\    type Item = events::Result<usize>;
        \\    fn next(&mut self) -> Option<events::Result<usize>> {
        \\        self.pending.take().or_else(|| Some(Ok(7usize)))
        \\    }
        \\}
        \\#[test] fn check_alias() {
        \\    let mut it = Some(Cursor { pending: Some(Err(events::Error { level: 3 })) });
        \\    let ev = match it.as_mut().and_then(|c| c.next()) {
        \\        Some(ev) => ev,
        \\        None => panic!("missing event"),
        \\    };
        \\    let depth = match ev { Err(e) => e.depth(), Ok(n) => n };
        \\    assert_eq!(depth, 3usize);
        \\    assert_eq!(it.as_mut().and_then(|c| c.next()).unwrap().unwrap(), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "iterator map forwards borrowed Result payload to impl Fn inside and_then" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "metadata_callback",
        \\use std::fs::Metadata;
        \\use std::io;
        \\use std::path::PathBuf;
        \\use std::time::SystemTime;
        \\fn timestamps(
        \\    paths: impl Iterator<Item = PathBuf>,
        \\    get: impl Fn(&Metadata) -> io::Result<SystemTime>,
        \\) -> impl Iterator<Item = (PathBuf, Option<SystemTime>)> {
        \\    paths.map(move |path| {
        \\        let time = path.metadata().and_then(|m| get(&m)).ok();
        \\        (path, time)
        \\    })
        \\}
        \\#[test] fn check_timestamps() {
        \\    let paths = vec![PathBuf::from("."), PathBuf::from("build.zig/child")];
        \\    let rows: Vec<_> = timestamps(paths.into_iter(), |md| md.modified()).collect();
        \\    assert_eq!(rows.len(), 2usize);
        \\    assert!(rows[0].1.is_some());
        \\    assert!(rows[1].1.is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "any on split clones leaves the original iterator intact" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "split_clone",
        \\#[test] fn check_split_clone() {
        \\    let s = "a,b,c";
        \\    let parts = s.split(',');
        \\    assert!(parts.clone().any(|t| t == "b"));
        \\    assert!(!parts.clone().any(|t| t == "z"));
        \\    let mut out = Vec::<&str>::new();
        \\    for p in parts { out.push(p); }
        \\    assert_eq!(out.len(), 3usize);
        \\    assert_eq!(out[0], "a");
        \\    assert_eq!(out[2], "c");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "iterator clones advance independently from a partially consumed cursor" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "iterator_clone",
        \\#[derive(Clone)]
        \\struct Cursor<'a> { chars: std::str::Chars<'a> }
        \\impl<'a> Iterator for Cursor<'a> {
        \\    type Item = char;
        \\    fn next(&mut self) -> Option<char> { self.chars.next() }
        \\}
        \\#[test] fn check_nested_chars() {
        \\    let mut source = Cursor { chars: "aéb".chars() };
        \\    assert_eq!(source.next(), Some('a'));
        \\    let mut copy = source.clone();
        \\    assert_eq!(copy.next(), Some('é'));
        \\    assert_eq!(source.next(), Some('é'));
        \\    assert_eq!(source.next(), Some('b'));
        \\    assert_eq!(copy.next(), Some('b'));
        \\}
        \\#[test] fn check_slice() {
        \\    let values = [2u32, 3u32, 5u32];
        \\    let mut source = values.iter();
        \\    assert_eq!(source.next().copied(), Some(2u32));
        \\    let mut copy = source.clone();
        \\    assert_eq!(copy.next().copied(), Some(3u32));
        \\    assert_eq!(copy.next().copied(), Some(5u32));
        \\    assert_eq!(source.next().copied(), Some(3u32));
        \\}
        \\#[test] fn check_generator() {
        \\    let values = [1u32, 2, 3];
        \\    let mut input = values.iter().copied().map(|x| x + 1);
        \\    let mut source = core::iter::from_fn(move || input.next());
        \\    assert_eq!(source.next(), Some(2u32));
        \\    let mut copy = source.clone();
        \\    assert_eq!(copy.next(), Some(3u32));
        \\    assert_eq!(source.next(), Some(3u32));
        \\}
        \\#[test] fn check_split_limit() {
        \\    let mut source = "a,b,c,d".splitn(3, ',');
        \\    assert_eq!(source.next(), Some("a"));
        \\    let mut copy = source.clone();
        \\    assert_eq!(copy.next(), Some("b"));
        \\    assert_eq!(source.next(), Some("b"));
        \\    assert_eq!(copy.next(), Some("c,d"));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "stored Peekable<Chars> restores the cached character and cursor" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "peekable_chars",
        \\struct Parser<'a> {
        \\    chars: std::iter::Peekable<std::str::Chars<'a>>,
        \\}
        \\impl<'a> Parser<'a> {
        \\    fn parse(&mut self) {
        \\        assert_eq!(*self.chars.peek().unwrap(), 'é');
        \\        let saved = self.chars.clone();
        \\        assert_eq!(self.chars.peek().copied().unwrap(), 'é');
        \\        assert_eq!(self.chars.next().unwrap(), 'é');
        \\        assert_eq!(self.chars.peek().copied().unwrap(), 'x');
        \\        self.chars = saved;
        \\        assert_eq!(self.chars.next().unwrap(), 'é');
        \\        assert_eq!(self.chars.next().unwrap(), 'x');
        \\        assert!(self.chars.peek().is_none());
        \\        assert!(self.chars.next().is_none());
        \\    }
        \\}
        \\#[test] fn check_backtrack() {
        \\    let mut parser = Parser { chars: "éx".chars().peekable() };
        \\    parser.parse();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "enum iterator collects by mutable reference and by value" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "enum_iterator",
        \\enum Stream { Items(std::vec::IntoIter<u32>), Empty }
        \\impl Iterator for Stream {
        \\    type Item = u32;
        \\    fn next(&mut self) -> Option<u32> {
        \\        match *self {
        \\            Stream::Items(ref mut it) => it.next(),
        \\            Stream::Empty => None,
        \\        }
        \\    }
        \\}
        \\impl Stream {
        \\    fn drain(&mut self) -> Vec<u32> { self.collect::<Vec<_>>() }
        \\}
        \\#[test] fn check_stream() {
        \\    let mut stream = Stream::Items(vec![3u32, 7u32].into_iter());
        \\    let items = stream.drain();
        \\    assert_eq!(items.len(), 2);
        \\    assert_eq!(items[1], 7u32);
        \\    assert!(stream.next().is_none());
        \\    let stream = Stream::Items(items.into_iter());
        \\    let v: Vec<_> = stream.collect();
        \\    assert_eq!(v.len(), 2);
        \\    assert_eq!(v[0], 3u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "try_for_each and try_fold preserve the first failure and iterator position" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "try_iter",
        \\fn below_limit(n: u32, limit: u32) -> Result<(), u32> {
        \\    if n < limit { Ok(()) } else { Err(n) }
        \\}
        \\#[test] fn check_try_iter() {
        \\    let mut all = vec![1u32, 2, 3].into_iter();
        \\    assert!(all.try_for_each(|n| below_limit(n, 4)).is_ok());
        \\    assert!(all.next().is_none());
        \\    let mut it = vec![1u32, 2, 3].into_iter();
        \\    let failed = it.try_for_each(|n| below_limit(n, 2));
        \\    assert_eq!(failed.unwrap_err(), 2u32);
        \\    assert_eq!(it.next().unwrap(), 3u32);
        \\    let pairs = vec![(1u32, 2u32), (5u32, 3u32)];
        \\    assert_eq!(pairs.into_iter().try_for_each(|(k, v)| below_limit(k, v)).unwrap_err(), 5u32);
        \\    let sum = vec![1u32, 2, 3].into_iter().try_fold(10u32, |a, n| Some(a + n));
        \\    assert_eq!(sum.unwrap(), 16u32);
        \\    let mut rest = vec![1u32, 2, 3].into_iter();
        \\    assert!(rest.try_fold(0u32, |a, n| if n != 2 { Some(a + n) } else { None }).is_none());
        \\    assert_eq!(rest.next().unwrap(), 3u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "for chains a conditionally empty vector's iterator with a borrowed field" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "chain_field",
        \\struct Item { digit: usize }
        \\struct Builder { items: Vec<Item> }
        \\fn make_items() -> Vec<Item> { vec![Item { digit: 1usize }] }
        \\impl Builder {
        \\    fn build(&self, cond: bool) -> usize {
        \\        let defaults = if cond { vec![] } else { make_items() };
        \\        let mut result = 0usize;
        \\        for x in defaults.iter().chain(&self.items) {
        \\            result = result * 10usize + x.digit;
        \\        }
        \\        result
        \\    }
        \\}
        \\#[test] fn check_chain() {
        \\    let b = Builder { items: vec![Item { digit: 2usize }, Item { digit: 3usize }] };
        \\    assert_eq!(b.build(false), 123usize);
        \\    assert_eq!(b.build(true), 23usize);
        \\    let mut left = vec![1usize];
        \\    let mut right = vec![2usize];
        \\    for x in left.iter_mut().chain(&mut right) { *x += 1usize; }
        \\    assert_eq!(right[0], 3usize);
        \\    assert_eq!(left.into_iter().chain(right).chain(Some(4usize)).count(), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic iterator borrows share adapter cursors and generator captures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "borrowed_iterators",
        \\fn through<I: Iterator<Item = char>>(stop: char, chars: &mut I) -> bool {
        \\    if chars.next() != Some('é') { return false; }
        \\    for c in chars {
        \\        if c == stop { return true; }
        \\    }
        \\    false
        \\}
        \\#[test] fn check_map() {
        \\    let mut indices = "éab!".char_indices();
        \\    assert!(through('b', &mut indices.by_ref().map(|(_, ch)| ch)));
        \\    let (index, ch) = indices.next().unwrap();
        \\    assert_eq!(index, 4usize);
        \\    assert_eq!(ch, '!');
        \\}
        \\#[test] fn check_generator() {
        \\    let mut input = "éab!".chars();
        \\    let mut generated = core::iter::from_fn(move || input.next());
        \\    assert!(through('b', &mut generated));
        \\    assert_eq!(generated.next(), Some('!'));
        \\    assert!(generated.next().is_none());
        \\}
        \\#[test] fn check_chain() {
        \\    let mut input = "é_ab!".chars().filter(|c| *c != '_')
        \\        .enumerate().filter_map(|(_, c)| Some(c));
        \\    assert!(through('b', input.by_ref()));
        \\    assert_eq!(input.next(), Some('!'));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "collect slice owners with inferred and concrete elements and UTF-8 strings" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_owners",
        \\use std::sync::Arc;
        \\#[test] fn check_owners() {
        \\    let boxed = (0u32..3u32).collect::<Box<[u32]>>();
        \\    let inferred = (1u32..4u32).collect::<Arc<[_]>>();
        \\    let shared = (2u32..5u32).collect::<Arc<[u32]>>();
        \\    assert_eq!(boxed[1], 1u32);
        \\    assert_eq!(inferred[1], 2u32);
        \\    assert_eq!(shared[1], 3u32);
        \\    let text = "é".chars().collect::<Box<str>>();
        \\    let shared_text = "éa".chars().collect::<Arc<str>>();
        \\    assert_eq!(text.len(), 2usize);
        \\    assert_eq!(shared_text.len(), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "nested IntoIterator preserves optional names after polling a local enumerate" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "group_names",
        \\use std::sync::Arc;
        \\struct N { unrelated: usize }
        \\struct GroupInfo { total: usize }
        \\impl GroupInfo {
        \\    fn new<P, G, N>(pattern_groups: P) -> GroupInfo
        \\    where P: IntoIterator<Item = G>, G: IntoIterator<Item = Option<N>>, N: AsRef<str> {
        \\        let mut info = GroupInfo { total: 0usize };
        \\        for (_, groups) in pattern_groups.into_iter().enumerate() {
        \\            let mut it = groups.into_iter().enumerate();
        \\            it.next();
        \\            for (_, maybe_name) in it {
        \\                info.add_explicit_group(maybe_name);
        \\            }
        \\        }
        \\        info
        \\    }
        \\    fn add_explicit_group<N: AsRef<str>>(&mut self, maybe_name: Option<N>) {
        \\        if let Some(name) = maybe_name {
        \\            let name = Arc::<str>::from(name.as_ref());
        \\            self.total += name.len();
        \\        }
        \\    }
        \\}
        \\#[test] fn check_empty() {
        \\    let info = GroupInfo::new(core::iter::empty::<[Option<&str>; 0]>());
        \\    assert_eq!(info.total, 0usize);
        \\}
        \\#[test] fn check_array() {
        \\    let info = GroupInfo::new([[None::<&str>]]);
        \\    assert_eq!(info.total, 0usize);
        \\    let named = GroupInfo::new([[Some("skip"), Some("abc")]]);
        \\    assert_eq!(named.total, 3usize);
        \\}
        \\fn mapped(captures: &[Vec<Option<Arc<str>>>]) -> GroupInfo {
        \\    GroupInfo::new(captures.iter().map(|x| x.iter().map(|y| y.as_ref())))
        \\}
        \\#[test] fn check_mapped() {
        \\    let mut names: Vec<Option<Arc<str>>> = Vec::new();
        \\    names.push(Some(Arc::<str>::from("skip")));
        \\    names.push(None);
        \\    names.push(Some(Arc::<str>::from("alpha")));
        \\    let mut more: Vec<Option<Arc<str>>> = Vec::new();
        \\    more.push(None);
        \\    more.push(Some(Arc::<str>::from("xy")));
        \\    let data = [names, more];
        \\    let info = mapped(data.as_slice());
        \\    assert_eq!(info.total, 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "boxed concrete iterators retain range and receiver state" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\struct Counter { current: u32 }
        \\impl Iterator for Counter {
        \\    type Item = u32;
        \\    fn next(&mut self) -> Option<u32> {
        \\        self.current += 1u32;
        \\        Some(self.current)
        \\    }
        \\}
        \\#[test] fn check_concrete() {
        \\    let mut r: Box<dyn Iterator<Item = u32>> = Box::new(1u32..4u32);
        \\    assert_eq!(r.next(), Some(1u32));
        \\    assert_eq!(r.next(), Some(2u32));
        \\    assert_eq!(r.next(), Some(3u32));
        \\    assert!(r.next().is_none());
        \\    assert!(r.next().is_none());
        \\    let mut wide: Box<dyn Iterator<Item = u128>> = Box::new(18446744073709551615u128..18446744073709551617u128);
        \\    assert_eq!(wide.next(), Some(18446744073709551615u128));
        \\    assert_eq!(wide.next(), Some(18446744073709551616u128));
        \\    assert!(wide.next().is_none());
        \\    let mut counter: Box<dyn Iterator<Item = u32>> = Box::new(Counter { current: 10u32 });
        \\    assert_eq!(counter.next(), Some(11u32));
        \\    assert_eq!(counter.next(), Some(12u32));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics float reduce" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "float_reduce",
        \\#[test] fn check_float_reduce() {
        \\    let a0 = [1.5f32, 2.0f32];
        \\    assert_eq!(a0.iter().copied().sum::<f32>(), 3.5f32);
        \\    assert_eq!(a0.iter().copied().product::<f32>(), 3.0f32);
        \\    assert_eq!(a0.iter().copied().take(0).product::<f32>(), 1.0f32);
        \\    let a1 = [1.5f64, 2.0f64];
        \\    assert_eq!(a1.iter().copied().sum::<f64>(), 3.5f64);
        \\    assert_eq!(a1.iter().copied().product::<f64>(), 3.0f64);
        \\    assert_eq!(a1.iter().copied().take(0).product::<f64>(), 1.0f64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "returned nested flat_map keeps producer bindings and loop exits" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\struct Seed { start: usize }
        \\impl Seed {
        \\    fn generate(self) -> impl Iterator<Item = usize> {
        \\        let limit = self.start + 4usize;
        \\        (self.start..limit).flat_map(move |i| {
        \\            let base = i * 10usize;
        \\            (0usize..2usize).map(move |j| base + j + limit)
        \\        })
        \\    }
        \\}
        \\#[test] fn check_nested() {
        \\    let seed = Seed { start: 1usize };
        \\    let limit = 99usize;
        \\    let mut total = 0usize;
        \\    for n in seed.generate() {
        \\        if n == 16usize { continue; }
        \\        if n == 26usize { break; }
        \\        total += n;
        \\    }
        \\    assert_eq!(total, 40usize);
        \\    assert_eq!(limit, 99usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "for bindings release owned items on each loop edge" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\use std::cell::Cell;
        \\thread_local! { static DROPS: Cell<u32> = const { Cell::new(0) }; }
        \\struct Guard(u32);
        \\impl Drop for Guard {
        \\    fn drop(&mut self) { DROPS.with(|c| c.set(c.get() + self.0)); }
        \\}
        \\#[test] fn check_cleanup() {
        \\    for g in (1u32..5u32).map(|i| Guard(i)) {
        \\        if g.0 == 1 { continue; }
        \\        if g.0 == 3 { break; }
        \\        DROPS.with(|c| assert_eq!(c.get(), 1));
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 6));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "returned flat_map resumes the current buffer after next" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\struct Seed { start: usize }
        \\impl Seed {
        \\    fn pairs(self) -> impl Iterator<Item = usize> {
        \\        let first = self.start;
        \\        (0usize..2usize).flat_map(move |i| [first + i, first + i + 10usize])
        \\    }
        \\}
        \\#[test] fn check_resume() {
        \\    let seed = Seed { start: 1usize };
        \\    let mut pairs = seed.pairs();
        \\    assert_eq!(pairs.next(), Some(1usize));
        \\    let mut sum = 0usize;
        \\    for value in pairs { sum += value; }
        \\    assert_eq!(sum, 25usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "boxed returned iterator captures locals in its producer" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\struct Seed { start: usize }
        \\impl Seed {
        \\    fn values(self) -> impl Iterator<Item = usize> {
        \\        let offset = self.start + 1usize;
        \\        (0usize..2usize).map(move |i| i + offset)
        \\    }
        \\}
        \\fn boxed() -> Box<dyn Iterator<Item = usize>> {
        \\    let seed = Seed { start: 7usize };
        \\    Box::new(seed.values())
        \\}
        \\#[test] fn check_boxed() {
        \\    let mut it = boxed();
        \\    assert_eq!(it.next(), Some(8usize));
        \\    assert_eq!(it.next(), Some(9usize));
        \\    assert_eq!(it.next(), None);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "borrowed IntoIterator and lazy FromIterator share the caller cursor" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "borrowed",
        \\struct Batch<T> { data: [T; 3] }
        \\impl<'a, U> IntoIterator for &'a Batch<U> {
        \\    type Item = &'a U;
        \\    type IntoIter = std::slice::Iter<'a, U>;
        \\    fn into_iter(self) -> Self::IntoIter { self.data.iter() }
        \\}
        \\struct First { value: usize }
        \\impl FromIterator<usize> for First {
        \\    fn from_iter<I: IntoIterator<Item = usize>>(input: I) -> Self {
        \\        for item in input { return First { value: item }; }
        \\        First { value: 0usize }
        \\    }
        \\}
        \\#[test] fn check_borrow() {
        \\    let batch: Batch<usize> = Batch { data: [4usize, 5usize, 6usize] };
        \\    let (lo, hi) = (1usize..5usize).size_hint();
        \\    assert_eq!(lo, 4usize);
        \\    assert_eq!(hi, Some(4usize));
        \\    let mut total = 0usize;
        \\    for x in &batch { total += *x; }
        \\    assert_eq!(total, 15usize);
        \\    let first: First = (&batch).into_iter().copied().collect();
        \\    assert_eq!(first.value, 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "indexed IntoIterator distinguishes owned shared and mutable receivers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "indexed",
        \\struct Batch { data: [usize; 2] }
        \\impl<'a> IntoIterator for &'a Batch {
        \\    type Item = &'a usize;
        \\    type IntoIter = std::slice::Iter<'a, usize>;
        \\    fn into_iter(self) -> Self::IntoIter { self.data.iter() }
        \\}
        \\impl<'a> IntoIterator for &'a mut Batch {
        \\    type Item = &'a mut usize;
        \\    type IntoIter = std::slice::IterMut<'a, usize>;
        \\    fn into_iter(self) -> Self::IntoIter { self.data.iter_mut() }
        \\}
        \\impl IntoIterator for Batch {
        \\    type Item = usize;
        \\    type IntoIter = std::array::IntoIter<usize, 2>;
        \\    fn into_iter(self) -> Self::IntoIter { self.data.into_iter() }
        \\}
        \\fn total<I: IntoIterator<Item = usize>>(items: I) -> usize {
        \\    let mut n = 0usize;
        \\    for item in items { n += item; }
        \\    n
        \\}
        \\#[test] fn check_index() {
        \\    let mut b = Batch { data: [2usize, 4usize] };
        \\    for x in &mut b { *x += 1; }
        \\    for x in &b { assert!(*x > 2); }
        \\    assert_eq!(total(b), 8usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Iterator overrides precede builtins and blanket IntoIterator drives for" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "override",
        \\trait Iterator {
        \\    type Item;
        \\    fn next(&mut self) -> Option<Self::Item>;
        \\    fn count(self) -> usize { 9usize }
        \\}
        \\trait IntoIterator { type IntoIter; fn into_iter(self) -> Self::IntoIter; }
        \\impl<I: Iterator> IntoIterator for I {
        \\    type IntoIter = I;
        \\    fn into_iter(self) -> I { self }
        \\}
        \\struct Once { value: Option<usize> }
        \\impl Iterator for Once {
        \\    type Item = usize;
        \\    fn next(&mut self) -> Option<usize> { self.value.take() }
        \\    fn count(self) -> usize { 17usize }
        \\}
        \\#[test] fn check_override() {
        \\    let it = Once { value: Some(6usize) };
        \\    assert_eq!(it.count(), 17usize);
        \\    let mut n = 0usize;
        \\    let other = Once { value: Some(7usize) };
        \\    for x in other { n += x; }
        \\    assert_eq!(n, 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
