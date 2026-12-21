const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "custom hasher alias preserves entry values and borrowed byte keys" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "map_alias",
        \\type H = std::collections::hash_map::DefaultHasher;
        \\type MyMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<H>>;
        \\#[test] fn check_entry() {
        \\    let mut m: MyMap<Vec<u8>, Vec<usize>> = MyMap::default();
        \\    let slice: &[u8] = "abc".as_bytes();
        \\    m.entry(slice.to_vec()).or_insert(vec![]).push(7usize);
        \\    assert!(m.contains_key(slice));
        \\    m.entry(slice.to_vec()).or_insert_with(Vec::new).push(6usize);
        \\    m.entry(slice.to_vec()).and_modify(|v| v.push(8usize)).or_default();
        \\    m.get_mut(slice).unwrap().push(9usize);
        \\    assert_eq!(m.get(slice).unwrap().len(), 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "reserved byte keys and distinct set counts" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "collections",
        \\use std::collections::{HashMap, BTreeSet};
        \\use std::borrow::Cow;
        \\#[test] fn check_sets() {
        \\    let mut index = HashMap::with_capacity(2usize);
        \\    assert_eq!(index.insert(b"abc".to_vec(), 7usize), None);
        \\    assert_eq!(index.insert(vec![42u8], 8usize), None);
        \\    assert_eq!(index.get("abc".as_bytes()).copied(), Some(7usize));
        \\    let a = BTreeSet::from_iter("abab".as_bytes().windows(2).map(Cow::Borrowed));
        \\    let b = BTreeSet::from_iter(vec![Cow::Owned(b"ab".to_vec()), Cow::Owned(b"zz".to_vec())]);
        \\    assert_eq!(a.union(&b).count(), 3usize);
        \\    assert_eq!(a.intersection(&b).count(), 1usize);
        \\    assert_eq!(char::from(65u8), 'A');
        \\    assert_eq!(f64::from(17u32), 17.0);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Vec resize, resize_with, append and overlapping slice copy_within" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_resize",
        \\#[test] fn check_resize() {
        \\    let mut bytes = vec![1u8];
        \\    bytes.resize(4, 7);
        \\    assert_eq!(bytes, vec![1u8, 7, 7, 7]);
        \\    bytes.resize(2, 9);
        \\    assert_eq!(bytes, vec![1u8, 7]);
        \\    let mut next = 7u8;
        \\    bytes.resize_with(5, || { next += 1; next });
        \\    assert_eq!(bytes, vec![1u8, 7, 8, 9, 10]);
        \\    bytes.resize_with(1, || { next += 1; next });
        \\    assert_eq!(next, 10u8);
        \\    assert_eq!(bytes.len(), 1);
        \\}
        \\#[test] fn check_rows() {
        \\    let mut rows = vec![(1usize, 2usize)];
        \\    rows.resize(4, (3usize, 4usize));
        \\    assert_eq!(rows[3].1, 4usize);
        \\    rows.resize(2, (0usize, 0usize));
        \\    let mut tail = vec![(5usize, 6usize), (7usize, 8usize)];
        \\    rows.append(&mut tail);
        \\    assert_eq!(tail.len(), 0);
        \\    assert_eq!(rows.len(), 4);
        \\    assert_eq!(rows[1].0, 3usize);
        \\    assert_eq!(rows[2].1, 6usize);
        \\    assert_eq!(rows[3].0, 7usize);
        \\}
        \\#[test] fn check_capacity_and_fill() {
        \\    let mut v = vec![1usize, 2, 3];
        \\    v.reserve_exact(8);
        \\    assert!(v.capacity() >= 11);
        \\    v.shrink_to(5);
        \\    assert!(v.capacity() >= 5);
        \\    v.shrink_to_fit();
        \\    assert_eq!(v.capacity(), v.len());
        \\    assert_eq!(v, vec![1usize, 2, 3]);
        \\    v.fill(7);
        \\    assert_eq!(v, vec![7usize, 7, 7]);
        \\    let mut n = 0usize;
        \\    v.as_mut_slice().fill_with(|| { n += 1; n });
        \\    assert_eq!(v, vec![1usize, 2, 3]);
        \\}
        \\fn left(buf: &mut [usize]) { buf.copy_within(1..5, 0); }
        \\#[test] fn check_overlap() {
        \\    let mut v = vec![1usize, 2, 3, 4, 5];
        \\    v.copy_within(..=3, 1);
        \\    assert_eq!(v, vec![1usize, 1, 2, 3, 4]);
        \\    left(v.as_mut_slice());
        \\    assert_eq!(v, vec![1usize, 2, 3, 4, 4]);
        \\}
        \\#[test] #[should_panic] fn check_dest() {
        \\    let mut v = vec![1usize, 2];
        \\    v.copy_within(.., 1);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 5);
}

test "Vec split, compaction and splice preserve ownership and order" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_edits",
        \\#[test] fn check_split() {
        \\    let mut rows = vec![(1usize, 2usize), (3usize, 4usize), (5usize, 6usize)];
        \\    let tail = rows.split_off(1);
        \\    assert_eq!(rows.len(), 1);
        \\    rows.push((7usize, 8usize));
        \\    assert_eq!(tail.len(), 2);
        \\    assert_eq!(tail[0].0, 3usize);
        \\    assert_eq!(tail[1].1, 6usize);
        \\    let mut text = String::from("éabc");
        \\    let suffix = text.split_off(2);
        \\    assert_eq!(text.as_str(), "é");
        \\    assert_eq!(suffix.as_str(), "abc");
        \\}
        \\#[test] #[should_panic] fn check_bounds() {
        \\    let mut v = vec![1usize];
        \\    v.split_off(2);
        \\}
        \\#[test] #[should_panic] fn check_boundary() {
        \\    let mut text = String::from("é");
        \\    text.split_off(1);
        \\}
        \\#[test] fn check_compact() {
        \\    let mut v = vec![0usize, 1, 1, 2, 4, 1];
        \\    v.retain_mut(|x| { *x += 1; *x > 1 });
        \\    assert_eq!(v, vec![2usize, 2, 3, 5, 2]);
        \\    v.dedup();
        \\    assert_eq!(v, vec![2usize, 3, 5, 2]);
        \\    v.dedup_by(|later, earlier| {
        \\        if *later == 3 { *earlier += 10; true } else { false }
        \\    });
        \\    assert_eq!(v, vec![12usize, 5, 2]);
        \\}
        \\#[test] fn check_splice() {
        \\    let mut v = vec![1usize, 2, 3, 4];
        \\    let removed: Vec<usize> = v.splice(1..3, core::iter::once(7usize)).collect();
        \\    assert_eq!(removed, vec![2usize, 3]);
        \\    assert_eq!(v, vec![1usize, 7, 4]);
        \\    v.splice(1..1, vec![8usize, 9, 10]);
        \\    assert_eq!(v, vec![1usize, 8, 9, 10, 7, 4]);
        \\    let mut other = vec![5usize, 6, 7];
        \\    let range = 1usize..=3usize;
        \\    v.splice(range, other.drain(..2));
        \\    assert_eq!(v, vec![1usize, 5, 6, 7, 4]);
        \\    assert_eq!(other, vec![7usize]);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 5);
}

test "Vec sort_by moves whole tuples and preserves ties through borrowed patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sort_pairs",
        \\#[test] fn check_pairs() {
        \\    let mut rows: Vec<(usize, i64)> = Vec::new();
        \\    rows.push((10usize, 4i64));
        \\    rows.push((20usize, -1i64));
        \\    rows.push((30usize, 4i64));
        \\    rows.push((40usize, 2i64));
        \\    let descending = true;
        \\    rows.sort_by(|(_, a), (_, b)| {
        \\        let order = a.cmp(b);
        \\        if descending { order.reverse() } else { order }
        \\    });
        \\    assert_eq!(rows[0].0, 10usize);
        \\    assert_eq!(rows[1].0, 30usize);
        \\    assert_eq!(rows[2].0, 40usize);
        \\    assert_eq!(rows[3].0, 20usize);
        \\    assert_eq!(rows[3].1, -1i64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Vec sort_by compares paths in reverse through ref parameters" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sort_paths",
        \\use std::path::Path;
        \\use std::cmp::Ordering;
        \\struct Entry { path: &'static Path, id: usize }
        \\impl Entry { fn path(&self) -> &Path { self.path } }
        \\#[test] fn check_paths() {
        \\    let mut rows: Vec<Entry> = Vec::new();
        \\    rows.push(Entry { path: Path::new("dir/a"), id: 1usize });
        \\    rows.push(Entry { path: Path::new("dir/z"), id: 2usize });
        \\    rows.sort_by(|ref x, ref y| x.path().cmp(y.path()).reverse());
        \\    assert_eq!(rows[0].id, 2usize);
        \\    assert_eq!(rows[1].id, 1usize);
        \\    assert_eq!(rows[0].path().cmp(rows[1].path()), Ordering::Greater);
        \\}
        \\#[test] fn check_ordering_reverse() {
        \\    assert_eq!(Ordering::Equal.reverse(), Ordering::Equal);
        \\    assert_eq!(Ordering::Greater.reverse(), Ordering::Less);
        \\}
        \\#[test] fn check_path_normalization() {
        \\    assert_eq!(Path::new("a//./b").cmp(Path::new("a/b")), Ordering::Equal);
        \\}
        \\#[test] fn check_path_component_prefix() {
        \\    assert_eq!(Path::new("a/b").cmp(Path::new("a-")), Ordering::Less);
        \\    assert_eq!(Path::new("a-").cmp(Path::new("a/b")), Ordering::Greater);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "Vec sort_by orders optional metadata timestamps with missing times last" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sort_times",
        \\use std::cmp::Ordering;
        \\use std::time::SystemTime;
        \\#[test] fn check_times() {
        \\    let md = std::fs::metadata(".").unwrap();
        \\    let modified: SystemTime = md.modified().unwrap();
        \\    let accessed = md.accessed().unwrap();
        \\    let created = md.created().unwrap();
        \\    assert_eq!(modified.cmp(&modified), Ordering::Equal);
        \\    assert_eq!(accessed.cmp(&created), created.cmp(&accessed).reverse());
        \\    let mut rows: Vec<(usize, Option<SystemTime>)> = Vec::new();
        \\    rows.push((1usize, None));
        \\    rows.push((2usize, Some(modified)));
        \\    rows.push((3usize, Some(modified)));
        \\    rows.sort_by(|(_, a), (_, b)| match (*a, *b) {
        \\        (Some(x), Some(y)) => x.cmp(&y),
        \\        (Some(_), None) => Ordering::Less,
        \\        (None, Some(_)) => Ordering::Greater,
        \\        (None, None) => Ordering::Equal,
        \\    });
        \\    assert_eq!(rows[0].0, 2usize);
        \\    assert_eq!(rows[1].0, 3usize);
        \\    assert_eq!(rows[2].0, 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "vec! filters cfg elements and infers FromStr from the return type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_parse",
        \\use std::str::FromStr;
        \\struct MyType { byte: u8 }
        \\impl FromStr for MyType {
        \\    type Err = ();
        \\    fn from_str(s: &str) -> Result<Self, Self::Err> {
        \\        Ok(MyType { byte: s.as_bytes()[0] })
        \\    }
        \\}
        \\fn defaults() -> Vec<MyType> {
        \\    vec![
        \\        #[cfg(unix)] "a".parse().unwrap(),
        \\        #[cfg(windows)] "b".parse().unwrap(),
        \\        "c".parse().unwrap(),
        \\    ]
        \\}
        \\#[test] fn check_defaults() {
        \\    let values = defaults();
        \\    assert_eq!(values.len(), 2usize);
        \\    #[cfg(unix)] assert_eq!(values[0].byte, b'a');
        \\    #[cfg(windows)] assert_eq!(values[0].byte, b'b');
        \\    assert_eq!(values[1].byte, b'c');
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Vec extend infers items from owned vectors, arrays and options before push" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_extend",
        \\struct Item { value: u32 }
        \\#[test] fn check_extend() {
        \\    let mut out = Vec::with_capacity(2);
        \\    out.extend(vec![1u32, 2]);
        \\    out.extend([3u32, 4]);
        \\    out.extend(Some(5u32));
        \\    assert_eq!(out, vec![1u32, 2, 3, 4, 5]);
        \\    let source: Vec<Item> = vec![Item { value: 7 }];
        \\    let mut items = Vec::with_capacity(2);
        \\    items.extend(source);
        \\    items.push(Item { value: 9 });
        \\    assert_eq!(items.len(), 2);
        \\    assert_eq!(items[0].value, 7u32);
        \\    assert_eq!(items[1].value, 9u32);
        \\    let mut text = String::new();
        \\    text.extend("abc".chars());
        \\    text.extend(["d", "ef"]);
        \\    assert_eq!(text.as_str(), "abcdef");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "default map alias infers nested tuple vectors through a wrapper" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "infer_map_alias",
        \\mod fnv {
        \\    type H = std::collections::hash_map::DefaultHasher;
        \\    pub type HashMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<H>>;
        \\}
        \\struct Wrap(fnv::HashMap<Vec<u8>, Vec<(usize, i32)>>);
        \\fn build(k: Vec<u8>) -> Result<Wrap, i32> {
        \\    let mut exts = fnv::HashMap::default();
        \\    exts.insert(k.clone(), vec![]);
        \\    exts.get_mut(&k).unwrap().push((7usize, -3i32));
        \\    Ok(Wrap(exts))
        \\}
        \\#[test] fn check_build() {
        \\    let wrap = build(vec![42u8]).unwrap();
        \\    let pair = wrap.0.get(&vec![42u8]).unwrap()[0];
        \\    assert_eq!(pair.0, 7usize);
        \\    assert_eq!(pair.1, -3i32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "VecDeque preserves logical order across wraparound and growth" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deque",
        \\use std::collections::VecDeque;
        \\#[test] fn check_ring() {
        \\    let mut q = VecDeque::new();
        \\    for i in 0usize..512usize { q.push_back(i); }
        \\    for i in 0usize..384usize { assert_eq!(q.pop_front(), Some(i)); }
        \\    for i in 512usize..1100usize { q.push_back(i); }
        \\    q.push_front(383usize);
        \\    assert_eq!(q.len(), 717usize);
        \\    if let Some(x) = q.front() { assert_eq!(*x, 383usize); } else { assert!(false); }
        \\    if let Some(x) = q.back() { assert_eq!(*x, 1099usize); } else { assert!(false); }
        \\    assert_eq!(q.pop_back(), Some(1099usize));
        \\    let mut next = 383usize;
        \\    while let Some(id) = q.pop_front() {
        \\        assert_eq!(id, next);
        \\        next += 1usize;
        \\    }
        \\    assert_eq!(next, 1099usize);
        \\    assert!(q.is_empty());
        \\    assert!(q.pop_back().is_none());
        \\    drop(q);
        \\}
        \\#[test] fn check_access() {
        \\    let mut q = std::collections::VecDeque::with_capacity(4usize);
        \\    q.push_front(2usize);
        \\    q.push_back(3usize);
        \\    if let Some(x) = q.front_mut() { *x = 1usize; } else { assert!(false); }
        \\    if let Some(x) = q.back_mut() { *x = 4usize; } else { assert!(false); }
        \\    assert_eq!(q[0usize], 1usize);
        \\    if let Some(x) = q.get(1usize) { assert_eq!(*x, 4usize); } else { assert!(false); }
        \\    assert!(q.get(2usize).is_none());
        \\    let mut n = 0usize;
        \\    for x in q.iter() { n = n * 10usize + *x; }
        \\    assert_eq!(n, 14usize);
        \\    q.clear();
        \\    assert!(q.front().is_none());
        \\    assert!(q.back().is_none());
        \\    drop(q);
        \\}
        \\#[test] fn check_clone() {
        \\    let mut q = VecDeque::from(vec![String::from("tail")]);
        \\    q.push_front(String::from("head"));
        \\    let copy = q.clone();
        \\    q.clear();
        \\    assert_eq!(copy[0usize].as_str(), "head");
        \\    assert_eq!(copy[1usize].as_str(), "tail");
        \\    drop(copy);
        \\    drop(q);
        \\}
        \\#[test] fn check_owned() {
        \\    let mut q: alloc::collections::VecDeque<usize> = Default::default();
        \\    q.push_front(5usize);
        \\    q.push_back(6usize);
        \\    let mut n = 0usize;
        \\    for x in q { n = n * 10usize + x; }
        \\    let more = VecDeque::from([7usize, 8usize]);
        \\    for x in more.into_iter() { n = n * 10usize + x; }
        \\    assert_eq!(n, 5678usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "slice view consumer constrains vector element stride before allocation" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_stride",
        \\fn store(view: &mut [u16]) {
        \\    view[0] = 42;
        \\    view[1] = 2049;
        \\}
        \\#[test] fn check_stride() {
        \\    let mut data = vec![0; 3];
        \\    let view = data.as_mut_slice();
        \\    store(view);
        \\    assert_eq!(data[0], 42);
        \\    assert_eq!(data[1], 2049);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "singleton From impl must match its source type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "from_source",
        \\use std::path::PathBuf;
        \\struct Marker(u8);
        \\impl From<Marker> for PathBuf {
        \\    fn from(_: Marker) -> Self { PathBuf::new() }
        \\}
        \\#[test] fn check_from() {
        \\    assert!(PathBuf::from(Marker(7)).to_str().unwrap().is_empty());
        \\    let text = format!("hello{}", 42);
        \\    assert_eq!(PathBuf::from(text).to_str().unwrap(), "hello42");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
