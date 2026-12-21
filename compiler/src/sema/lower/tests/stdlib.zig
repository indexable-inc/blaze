const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "Rung 9: IsTerminal, mem::swap/take, cmp::min/max, thread::scope, JoinHandle<T>, and static mut dyn Trait" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "rung9_thread",
        \\use std::fs::File;
        \\use std::io::IsTerminal;
        \\use std::sync::Arc;
        \\struct Worker { handle: Option<std::thread::JoinHandle<usize>> }
        \\fn start(n: usize) -> Worker {
        \\    Worker { handle: Some(std::thread::spawn(move || n + 1)) }
        \\}
        \\struct Holder { f: Box<dyn FnMut(usize) -> usize> }
        \\trait Value { fn value(&self) -> usize; }
        \\struct Number(usize);
        \\impl Value for Number { fn value(&self) -> usize { self.0 } }
        \\static FIRST: Number = Number(1);
        \\static SECOND: Number = Number(2);
        \\static mut CURRENT: &'static dyn Value = &FIRST;
        \\#[test] fn check_thread() {
        \\    let f = File::open("/dev/null").unwrap();
        \\    assert!(!f.is_terminal());
        \\    let mut a = 3usize;
        \\    let mut b = 8usize;
        \\    std::mem::swap(&mut a, &mut b);
        \\    assert_eq!(a, 8usize);
        \\    assert_eq!(b, 3usize);
        \\    assert_eq!(std::cmp::min(a, b), 3usize);
        \\    assert_eq!(std::cmp::max(a, b), 8usize);
        \\    assert_eq!(std::mem::take(&mut a), 8usize);
        \\    assert_eq!(a, 0usize);
        \\    let mut empty = Vec::new().into_iter();
        \\    let mut items = vec![1usize, 2].into_iter();
        \\    std::mem::swap(&mut empty, &mut items);
        \\    assert!(items.next().is_none());
        \\    assert_eq!(empty.next().unwrap(), 1usize);
        \\    assert_eq!(empty.next().unwrap(), 2usize);
        \\    assert!(std::thread::available_parallelism().map_or(0, |n| n.get()) >= 1usize);
        \\    let result = std::thread::scope(|s| {
        \\        let h = s.spawn(|| 41usize + 1);
        \\        h.join().unwrap()
        \\    });
        \\    assert_eq!(result, 42usize);
        \\    let mut worker = start(12usize);
        \\    assert_eq!(worker.handle.take().unwrap().join().unwrap(), 13usize);
        \\    assert!(worker.handle.is_none());
        \\    let mut sum = 1usize;
        \\    let mut holder = Holder { f: Box::new(move |x| { sum += x; sum }) };
        \\    assert_eq!((holder.f)(10), 11usize);
        \\    assert_eq!((holder.f)(2), 13usize);
        \\    let twice: Arc<dyn Fn(usize) -> usize> = Arc::new(|x| x * 2);
        \\    assert_eq!(twice(7), 14usize);
        \\    unsafe {
        \\        assert_eq!(CURRENT.value(), 1usize);
        \\        CURRENT = &SECOND;
        \\        assert_eq!(CURRENT.value(), 2usize);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Rung 9: structural Debug, Option/Result as_deref, char/str/Vec/Iterator/Path methods, and local enums" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "rung9_methods",
        \\use std::borrow::Cow;
        \\use std::io::{BufRead, BufReader};
        \\use std::path::Path;
        \\use std::sync::Arc;
        \\#[derive(Debug)]
        \\enum Payload { Item(usize) }
        \\#[derive(Debug)]
        \\struct Wrap(Payload);
        \\#[test] fn check_local_enum() {
        \\    enum State { A, B }
        \\    let state = match State::A { State::A => State::B, State::B => State::A };
        \\    assert!(matches!(state, State::B));
        \\}
        \\#[test] fn check_debug() {
        \\    assert_eq!(format!("{:?}", Wrap(Payload::Item(7))).as_str(), "Wrap(Item(7))");
        \\}
        \\#[test] fn check_cow() {
        \\    assert_eq!(format!("{}", Cow::from("hi")).as_str(), "hi");
        \\}
        \\#[test] fn check_format_args() {
        \\    assert_eq!(format!("{}", format_args!("x{}", 3usize)).as_str(), "x3");
        \\}
        \\#[test] fn check_as_deref_vec() {
        \\    let bytes = Some(vec![4u8, 5]);
        \\    assert_eq!(bytes.as_deref().unwrap()[1], 5u8);
        \\    let none_bytes: Option<Vec<u8>> = None;
        \\    assert!(none_bytes.as_deref().is_none());
        \\}
        \\#[test] fn check_as_deref_string() {
        \\    let text: String = From::from("abc");
        \\    assert_eq!(Some(text).as_deref().unwrap(), "abc");
        \\}
        \\#[test] fn check_as_deref_result() {
        \\    let ok: Result<String, usize> = Ok(String::from("yes"));
        \\    assert_eq!(ok.as_deref().unwrap(), "yes");
        \\}
        \\#[test] fn check_chars() {
        \\    assert!('a'.is_ascii());
        \\    assert!('\n'.is_control());
        \\    assert!(!'é'.is_ascii());
        \\    assert_eq!('é'.len_utf8(), 2usize);
        \\    let mut buf = [0u8; 4];
        \\    assert_eq!('é'.encode_utf8(&mut buf), "é");
        \\}
        \\#[test] fn check_split() {
        \\    assert_eq!("a,b,".split_terminator(',').count(), 2usize);
        \\    assert_eq!("a,b".split_inclusive(',').next().unwrap(), "a,");
        \\    let (left, right) = "abc".split_at(1);
        \\    assert_eq!(left, "a");
        \\    assert_eq!(right, "bc");
        \\}
        \\#[test] fn check_char_indices() {
        \\    let (index, ch) = "éx".char_indices().nth(1).unwrap();
        \\    assert_eq!(index, 2usize);
        \\    assert_eq!(ch, 'x');
        \\}
        \\#[test] fn check_vec() {
        \\    let mut v = vec![1usize, 8, 2, 2, 9, 3];
        \\    assert!(v.capacity() >= 6usize);
        \\    assert_eq!(v.remove(1), 8usize);
        \\    assert_eq!(v.swap_remove(3), 9usize);
        \\    assert_eq!(v[3], 3usize);
        \\    v.truncate(3);
        \\    v.reverse();
        \\    v.dedup_by(|a, b| *a == *b);
        \\    assert_eq!(v.len(), 2usize);
        \\    assert_eq!(v[0], 2usize);
        \\    assert_eq!(v.into_iter().next_back().unwrap(), 1usize);
        \\}
        \\#[test] fn check_string_bytes() {
        \\    let mut s = String::with_capacity(8);
        \\    s.push_str("hi");
        \\    assert_eq!(s.into_bytes()[1], b'i');
        \\}
        \\#[test] fn check_concat() {
        \\    let joined: String = ["ab", "cd"].concat();
        \\    assert_eq!(joined.as_str(), "abcd");
        \\}
        \\#[test] fn check_arc_slice() {
        \\    let shared = Arc::<[usize]>::from(vec![6usize, 7]);
        \\    assert_eq!(shared[1], 7usize);
        \\}
        \\#[test] fn check_cycle() {
        \\    assert_eq!((1usize..4).cycle().nth(4).unwrap(), 2usize);
        \\}
        \\#[test] fn check_chain() {
        \\    assert_eq!((0usize..2).chain(5usize..7).last().unwrap(), 6usize);
        \\}
        \\#[test] fn check_for_each() {
        \\    let mut total = 0usize;
        \\    (1usize..4).for_each(|n| total += n);
        \\    assert_eq!(total, 6usize);
        \\}
        \\#[test] fn check_find_map() {
        \\    assert_eq!((0usize..5).find_map(|n| if n > 2 { Some(n) } else { None }).unwrap(), 3usize);
        \\}
        \\#[test] fn check_while_adapters() {
        \\    assert_eq!((0usize..8).skip_while(|n| *n < 2).take_while(|n| *n < 5).count(), 3usize);
        \\}
        \\#[test] fn check_repeat_with() {
        \\    assert_eq!(std::iter::repeat_with(|| 9usize).nth(2).unwrap(), 9usize);
        \\}
        \\#[test] fn check_ancestors() {
        \\    assert_eq!(Path::new("/a/b/c").ancestors().count(), 4usize);
        \\}
        \\#[test] fn check_split_paths() {
        \\    assert_eq!(std::env::split_paths("/x:/y").count(), 2usize);
        \\}
        \\#[test] fn check_buf_lines() {
        \\    assert_eq!(BufReader::new(b"a\r\nb\n".as_slice()).lines().count(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 23);
}
