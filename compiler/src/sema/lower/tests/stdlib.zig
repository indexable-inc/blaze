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
        \\    assert_eq!("a=b".splitn(0, '=').count(), 0usize);
        \\    assert_eq!("é::b".splitn(1, "::").next().unwrap(), "é::b");
        \\    let mut parts = "a=b=c".splitn(2, '=');
        \\    assert_eq!(parts.next().unwrap(), "a");
        \\    assert_eq!(parts.next().unwrap(), "b=c");
        \\    assert!(parts.next().is_none());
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
        \\    let wide = &[1, 2usize, 3, 4, 5, 6, 256, 4096];
        \\    assert_eq!(wide[7], 4096usize);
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

test "Duration clamp bounds a saturating timeout" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "duration_clamp",
        \\use std::time::Duration;
        \\#[test] fn check_timeout() {
        \\    let lo = Duration::from_millis(1);
        \\    let hi = Duration::from_millis(20);
        \\    let mid = Duration::from_millis(7);
        \\    let long = Duration::from_millis(u64::MAX);
        \\    assert_eq!(long.saturating_sub(mid).clamp(lo, hi), hi);
        \\    assert_eq!(mid.saturating_sub(hi).clamp(lo, hi), lo);
        \\    assert_eq!(mid.clamp(lo, hi), mid);
        \\    assert_eq!(Duration::from_secs(1).clamp(lo, hi), hi);
        \\    assert_eq!(mid.clamp(lo, lo), lo);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "sync_channel infers mapped locked reader output" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "channel_read",
        \\use std::sync::mpsc;
        \\use std::io::{self, Read};
        \\#[test] fn check_message() {
        \\    let (tx, rx) = mpsc::sync_channel(1);
        \\    let mut input = io::stdin().lock();
        \\    let mut bytes = vec![0; 0];
        \\    let result = input.read(&mut bytes).map(|n| {
        \\        bytes.truncate(n);
        \\        bytes
        \\    });
        \\    tx.send(result).unwrap();
        \\    assert!(rx.recv().unwrap().unwrap().is_empty());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "boxed error to_string inside map_err" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "boxed_display",
        \\fn fail() -> Result<(), Box<dyn std::error::Error>> { Err("offline".into()) }
        \\#[test] fn check_display() {
        \\    let message = fail().map_err(|e| e.to_string()).unwrap_err();
        \\    assert_eq!(message, "offline");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Option tuple refines branch local aggregate before String" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "option_tuple",
        \\struct Id([u8; 32]);
        \\#[test] fn check_tuple() {
        \\    let mut saved = None;
        \\    if true {
        \\        let id = Id([7; 32]);
        \\        let addr = String::from("localhost");
        \\        saved = Some((id, addr.clone()));
        \\    }
        \\    let (id, addr) = saved.unwrap();
        \\    assert_eq!(id.0[31], 7u8);
        \\    assert_eq!(addr, "localhost");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "temporary child stdin closes after write_all" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "temporary_pipe",
        \\use std::io::{Read, Write};
        \\use std::process::{Command, Stdio};
        \\#[test] fn check_wait() {
        \\    let mut child = Command::new("/bin/cat").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        \\    child.stdin.take().unwrap().write_all(b"hello").unwrap();
        \\    assert!(child.wait().unwrap().success());
        \\    let mut bytes = Vec::new();
        \\    child.stdout.take().unwrap().read_to_end(&mut bytes).unwrap();
        \\    assert_eq!(bytes.as_slice(), b"hello");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "nested destructor follows moves through tuple and result" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "nested_drop",
        \\use std::cell::Cell;
        \\thread_local! { static DROPS: Cell<u32> = const { Cell::new(0) }; }
        \\struct Guard(u32);
        \\impl Drop for Guard {
        \\    fn drop(&mut self) { DROPS.with(|c| c.set(c.get() + self.0)); }
        \\}
        \\struct Owner(Option<Guard>);
        \\fn make() -> Result<(Owner, Owner), u32> {
        \\    let a = Owner(Some(Guard(1)));
        \\    let b = Owner(Some(Guard(2)));
        \\    Ok((a, b))
        \\}
        \\#[test] fn check_cleanup() {
        \\    {
        \\        let (a, b) = make().unwrap();
        \\        DROPS.with(|c| assert_eq!(c.get(), 0));
        \\        drop(b);
        \\        DROPS.with(|c| assert_eq!(c.get(), 2));
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "mutable tuple iteration constrains Vec option payload before push" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "tuple_vec",
        \\struct State([u64; 8]);
        \\fn start(key: u64) -> Result<State, u32> { Ok(State([key; 8])) }
        \\fn run() -> Result<u64, u32> {
        \\    let mut rows = Vec::with_capacity(2);
        \\    rows.push((7u64, None));
        \\    rows.push((11u64, None));
        \\    let mut update = move || -> Result<u64, u32> {
        \\        let mut sum = 0u64;
        \\        for (key, state) in &mut rows {
        \\            match state {
        \\                Some(s) => sum += s.0[7],
        \\                None => *state = Some(start(*key)?),
        \\            }
        \\        }
        \\        Ok(sum)
        \\    };
        \\    update()?;
        \\    update()
        \\}
        \\#[test] fn check_rows() { assert_eq!(run().unwrap(), 18u64); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Drop moves into ManuallyDrop and MaybeUninit disarm the source" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "drop_storage",
        \\use core::mem::{ManuallyDrop, MaybeUninit};
        \\struct Guard { drops: *mut usize }
        \\impl Drop for Guard {
        \\    fn drop(&mut self) { unsafe { *self.drops += 1usize; } }
        \\}
        \\#[test] fn check_storage() {
        \\    let mut drops = 0usize;
        \\    {
        \\        let a = Guard { drops: &mut drops };
        \\        let b = Guard { drops: &mut drops };
        \\        let _manual = ManuallyDrop::new(a);
        \\        let _slot = MaybeUninit::new(b);
        \\    }
        \\    assert_eq!(drops, 0usize);
        \\    {
        \\        let guard = Guard { drops: &mut drops };
        \\        let mut owner = ManuallyDrop::new(guard);
        \\        unsafe { ManuallyDrop::drop(&mut owner); }
        \\        assert_eq!(drops, 1usize);
        \\    }
        \\    assert_eq!(drops, 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Drop moves into fields run custom destructor then owned field exactly once" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "drop_fields",
        \\use core::mem::ManuallyDrop;
        \\struct Guard { log: *mut usize, digit: usize }
        \\impl Drop for Guard {
        \\    fn drop(&mut self) { unsafe { *self.log = *self.log * 10usize + self.digit; } }
        \\}
        \\struct Owner { live: Guard, held: ManuallyDrop<Guard> }
        \\impl Drop for Owner {
        \\    fn drop(&mut self) { unsafe { *self.live.log += 1usize; } }
        \\}
        \\#[test] fn check_fields() {
        \\    let mut log = 0usize;
        \\    {
        \\        let live = Guard { log: &mut log, digit: 2usize };
        \\        let held = Guard { log: &mut log, digit: 3usize };
        \\        let _owner = Owner { live, held: ManuallyDrop::new(held) };
        \\        assert_eq!(log, 0usize);
        \\    }
        \\    assert_eq!(log, 12usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Drop moves through a tuple wrapper preserve sibling cleanup" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "drop_projection",
        \\use core::mem::ManuallyDrop;
        \\struct Guard { drops: *mut usize }
        \\impl Drop for Guard {
        \\    fn drop(&mut self) { unsafe { *self.drops += 1usize; } }
        \\}
        \\struct Pair(Guard, Guard);
        \\fn put(pair: Pair) { let _taken = ManuallyDrop::new(pair.0); }
        \\#[test] fn check_projection() {
        \\    let mut a = 0usize;
        \\    let mut b = 0usize;
        \\    {
        \\        let pair = Pair(Guard { drops: &mut a }, Guard { drops: &mut b });
        \\        put(pair);
        \\    }
        \\    assert_eq!(a, 0usize);
        \\    assert_eq!(b, 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "alloc lowering bound" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alloc_bound",
        \\use std::ops::Bound::{Included, Excluded as Open, Unbounded};
        \\fn decode(b: core::ops::Bound<u8>) -> u8 {
        \\    match b { Bound::Included(i) => i, Bound::Excluded(i) => i + 1, Bound::Unbounded => 0 }
        \\}
        \\fn glob() -> u8 { use core::ops::Bound::*; decode(Excluded(6u8)) }
        \\#[test] fn check_bounds() {
        \\    assert_eq!(decode(Included(4u8)), 4u8);
        \\    assert_eq!(decode(Open(4u8)), 5u8);
        \\    assert_eq!(decode(Unbounded), 0u8);
        \\    assert_eq!(glob(), 7u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "alloc lowering local" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alloc_local",
        \\mod nested {
        \\    #[test] fn check_local() {
        \\        struct Governor(u32);
        \\        impl Governor { fn new() -> Self { Self(7) } }
        \\        assert_eq!(Governor::new().0, 7u32);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "alloc lowering properties" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alloc_properties",
        \\use core::mem::{self, SizedTypeProperties};
        \\fn number<T>() {
        \\    let l = T::LAYOUT;
        \\    assert_eq!(l.size(), T::SIZE);
        \\    assert_eq!(l.align(), T::ALIGN);
        \\    let q = <T as SizedTypeProperties>::LAYOUT;
        \\    assert_eq!(q.size(), 2usize);
        \\    assert_eq!(T::BITS, 16u32);
        \\    assert_eq!(T::MAX, 65535u16);
        \\}
        \\fn zst<T>() { assert!(T::IS_ZST); assert_eq!(T::MAX_SLICE_LEN, usize::MAX); }
        \\#[test] fn check_properties() { number::<u16>(); zst::<()>(); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "alloc lowering while" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alloc_while",
        \\struct Stack<T> { ptr: *mut T, full: bool }
        \\impl<T> Stack<T> {
        \\    fn new() -> Self { Self { ptr: core::ptr::null_mut(), full: false } }
        \\    fn push(&mut self, val: T) { self.ptr = Box::into_raw(Box::new(val)); self.full = true; }
        \\    fn pop(&mut self) -> Option<T> {
        \\        if !self.full { return None; }
        \\        self.full = false;
        \\        Some(unsafe { *Box::from_raw(self.ptr) })
        \\    }
        \\}
        \\#[test] fn check_while() {
        \\    let mut stack = Stack::new();
        \\    for n in [3u32] { stack.push((n, 4u32)); }
        \\    let mut sum = 0u32;
        \\    'outer: while let Some((a, b)) = stack.pop() {
        \\        sum += a + b;
        \\        continue 'outer;
        \\    }
        \\    assert_eq!(sum, 7u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "alloc lowering endpoints" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alloc_endpoints",
        \\use core::ops::Bound::*;
        \\#[test] fn check_endpoints() {
        \\    let mut s = String::from("abcd");
        \\    s.replace_range((Excluded(0usize), Included(2usize)), "x");
        \\    assert_eq!(s.as_str(), "axd");
        \\    assert!(s.get((Unbounded, Included(usize::MAX))).is_none());
        \\    assert!(s.get((Excluded(usize::MAX), Unbounded)).is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "bstd slice assignment rejects a missing length before writing SSA" {
    const check = @import("../expr/assign.zig").requireAssignmentPair;
    const ty = root.typeck.TY_STR;
    try std.testing.expectError(error.UnsupportedConstruct, check(.slice, .{ .kind = .scalar, .ty = ty, .val = 1 }));
    try std.testing.expectError(error.UnsupportedConstruct, check(.slice, .{ .kind = .slice, .ty = ty, .val = 1 }));
    try check(.slice, .{ .kind = .slice, .ty = ty, .val = 1, .len = 0 });
}

test "sibling imports through a parent glob preserve type and constant bindings" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sibling_imports",
        \\mod api {
        \\    pub mod data {
        \\        pub const VALUE: u32 = 7;
        \\        pub struct Entry { pub value: u32 }
        \\        impl Entry { pub fn new(value: u32) -> Self { Self { value } } }
        \\    }
        \\}
        \\mod harness {
        \\    pub use crate::api::*;
        \\    mod tests {
        \\        use super::data::{Entry, VALUE};
        \\        #[test] fn check_sibling() {
        \\            let a = Entry { value: VALUE };
        \\            assert_eq!(Entry::new(a.value).value, 7);
        \\        }
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower wavefront collapses deep concrete calls and matches serial SSA" {
    const driver = @import("../core/driver.zig");
    const gpa = std.heap.smp_allocator;
    // Each level alone fills a batch. A breadth-first barrier per level takes eight waves.
    const source = comptime blk: {
        @setEvalBranchQuota(10000);
        var text: []const u8 = "fn main() -> i32 { 0";
        for ("abcdefghijklmnop") |letter| text = text ++ " + " ++ &[_]u8{letter} ++ "0()";
        text = text ++ " }\nfn unused() -> i32 { 99 }\n";
        for ("abcdefghijklmnop") |letter| {
            const prefix = &[_]u8{letter};
            for ("0123456", "1234567") |level, next| {
                text = text ++ "fn " ++ prefix ++ &[_]u8{level} ++ "() -> i32 { " ++ prefix ++ &[_]u8{next} ++ "() + 1 }\n";
            }
            text = text ++ "fn " ++ prefix ++ "7() -> i32 { 42 }\n";
        }
        break :blk text;
    };
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "wave_depth", source, .{});
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var serial = try driver.lowerWithRoots(gpa, &ws, &res, &tc, .{ .jobs = 1 }, null, null);
    defer serial.deinit(gpa);
    const expected = serial.module.functions.items;
    var ids: std.StringHashMapUnmanaged(u32) = .empty;
    defer ids.deinit(gpa);
    for (expected, 0..) |func, id| try ids.putNoClobber(gpa, func.name, @intCast(id));

    for ([_]u32{ 2, 4 }) |jobs| {
        var profile = driver.Profile{ .io = std.testing.io };
        var out = try driver.lowerWithRoots(gpa, &ws, &res, &tc, .{ .jobs = jobs }, null, &profile);
        defer out.deinit(gpa);
        try std.testing.expect(profile.waves > 0 and profile.waves <= 5);
        try std.testing.expect(profile.serial_count <= 1);
        try std.testing.expectEqual(0, profile.retries);
        try @import("../../../ir/opt.zig").validateModule(gpa, &out.module);
        const actual = out.module.functions.items;
        try std.testing.expectEqual(expected.len, actual.len);
        const seen = try gpa.alloc(bool, expected.len);
        defer gpa.free(seen);
        @memset(seen, false);
        for (actual) |func| {
            const id = ids.get(func.name) orelse return error.UnexpectedFunction;
            try std.testing.expect(!seen[id]);
            seen[id] = true;
            const reference = expected[id];
            try std.testing.expectEqualDeep(reference.blocks.items, func.blocks.items);
            try std.testing.expectEqualDeep(reference.call_args.items, func.call_args.items);
            try std.testing.expectEqual(reference.insts.len, func.insts.len);
            for (0..func.insts.len) |i| {
                var inst = func.insts.get(i);
                // Normalize module-local IDs while checking the actual target of every edge.
                if (inst.op == .call) inst.aux = ids.get(actual[inst.aux].name) orelse return error.UnexpectedCallee;
                try std.testing.expectEqualDeep(reference.insts.get(i), inst);
            }
        }
    }
}

test "lower wavefront publishes shared statics once" {
    const driver = @import("../core/driver.zig");
    const gpa = std.heap.smp_allocator;
    const source = comptime blk: {
        var text: []const u8 =
            \\static DATA: [i32; 2] = [7, 9];
            \\static mut LEFT: i32 = 11;
            \\static mut RIGHT: i32 = 13;
            \\fn main() -> i32 { a()+b()+c()+d()+e()+f()+g()+h()+i()+j()+k()+l()+m()+n()+o()+p() }
        ;
        for ("abcdefghijklmnop") |letter| {
            text = text ++ "\nfn " ++ &[_]u8{letter} ++ "() -> i32 { unsafe { DATA[0] + LEFT + RIGHT } }";
        }
        break :blk text;
    };
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "wave_statics", source, .{});
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var profile = driver.Profile{ .io = std.testing.io };
    var out = try driver.lowerWithRoots(gpa, &ws, &res, &tc, .{ .jobs = 4 }, null, &profile);
    defer out.deinit(gpa);
    try std.testing.expect(profile.waves > 0);
    try std.testing.expectEqual(0, profile.retries);
    try std.testing.expectEqual(2, out.static_offsets.count());
    try std.testing.expectEqual(2, out.static_getter_fns.count());
    try std.testing.expectEqual(1, out.const_rodata_cache.count());
    var constants = out.const_rodata_cache.valueIterator();
    const offset = constants.next().?.rodata.off;
    var getters = out.static_getter_fns.valueIterator();
    const targets = [_]root.FnId{ getters.next().?.*, getters.next().?.* };
    var uses = [_]usize{ 0, 0, 0 };
    for (out.module.functions.items) |func| {
        const insts = func.insts.slice();
        for (insts.items(.op), insts.items(.lhs), insts.items(.aux)) |op, lhs, aux| {
            if (op == .str_ptr and lhs == offset) uses[0] += 1;
            if (op == .call) for (targets, 1..) |target, i| {
                if (aux == target) uses[i] += 1;
            };
        }
    }
    try std.testing.expectEqual([_]usize{ 16, 16, 16 }, uses);
    try @import("../../../ir/opt.zig").validateModule(gpa, &out.module);
}

test "lower wavefront relocates iterator item types and generated next functions" {
    const driver = @import("../core/driver.zig");
    const gpa = std.heap.smp_allocator;
    const source = comptime blk: {
        var text: []const u8 =
            \\struct Part { start: i32 }
            \\fn part(x: i32) -> Result<Part, i32> { Ok(Part { start: x }) }
            \\fn first<I: Iterator<Item=Result<Part, i32>>>(mut it: I) -> i32 {
            \\    let value = match it.next() { Some(value) => value, None => return 0 }; match value { Ok(part) => part.start, Err(_) => 0 }
            \\}
            \\fn main() -> i32 { a()+b()+c()+d()+e()+f()+g()+h()+i()+j()+k()+l()+m()+n()+o()+p() }
        ;
        for ("abcdefghijklmnop") |letter| {
            text = text ++ "\nfn " ++ &[_]u8{letter} ++ "() -> i32 { first((1i32..3i32).map(|x| part(x))) }";
        }
        break :blk text;
    };
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "wave_iterator", source, .{});
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var profile = driver.Profile{ .io = std.testing.io };
    var out = try driver.lowerWithRoots(gpa, &ws, &res, &tc, .{ .jobs = 4 }, null, &profile);
    defer out.deinit(gpa);
    try std.testing.expect(profile.waves > 0);
    try std.testing.expectEqual(0, profile.retries);
    try std.testing.expectEqual(16, out.module.vtable_entries.items.len);
    for (out.module.vtable_entries.items) |entry| {
        try std.testing.expectEqualStrings("__blaze_lazy_iter_next", out.module.functions.items[entry.callee].name);
    }
    try @import("../../../ir/opt.zig").validateModule(gpa, &out.module);
}

test "zip tracks remaining exact chunks and shorter right input" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "zip_remaining",
        \\#[test] fn check_zip() {
        \\    let a = [1u8,2,3,4,5];
        \\    let b = [6u8,7,8];
        \\    let mut z = a.chunks_exact(2).zip(b.iter());
        \\    assert_eq!(z.len(), 2usize);
        \\    assert_eq!(z.size_hint(), (2usize, Some(2usize)));
        \\    let _ = z.next();
        \\    assert_eq!(z.len(), 1usize);
        \\    assert_eq!(a.iter().zip(b.iter()).len(), 3usize);
        \\    assert!((0..5).flat_map(|i| [2*i, 2*i+1].into_iter()).eq(0..10));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "adjacent tuple fields follow intermediate references" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "tuple_projection",
        \\#[test] fn check_tuple() {
        \\    let inner = (11usize, 22usize);
        \\    let outer = (&inner, 44usize);
        \\    assert_eq!(outer.0.1, 22usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "empty slice casts infer element alignment from tuple fields" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_cast",
        \\#[test] fn check_empty() {
        \\    let pair: (&[u8], &[i32]) = (&[] as &[_], &[] as &[_]);
        \\    assert_eq!(pair.0.len(), 0usize);
        \\    assert_eq!(pair.1.len(), 0usize);
        \\    assert_eq!(pair.1.as_ptr() as usize % 4, 0usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "block-local impl inherits a trait default method" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "local_impl",
        \\trait Value { fn raw(&self) -> u32; fn value(&self) -> u32 { self.raw() + 1 } }
        \\#[test] fn check_local_impl() {
        \\    struct Local;
        \\    impl Value for Local { fn raw(&self) -> u32 { 41 } }
        \\    assert_eq!(Local.value(), 42);
        \\    struct Count(u32);
        \\    impl ::core::default::Default for Count { fn default() -> Self { Count(19) } }
        \\    assert_eq!(Count::default().0, 19);
        \\    const N: usize = 8;
        \\    let xs = [Local.value(); N];
        \\    assert_eq!(xs.len(), 8);
        \\    assert_eq!(xs[7], 42);
        \\    const ENABLE: bool = true;
        \\    let sized = [0u8; if ENABLE { 2 * 3 } else { 0 }];
        \\    assert_eq!(sized.len(), 6);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "raw pointer identity terminates on recursive structs" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pointer_eq",
        \\#[derive(PartialEq)] struct Node { next: *const Node }
        \\#[test] fn check_identity() {
        \\    let a = Node { next: 0usize as *const Node };
        \\    let b = Node { next: 0usize as *const Node };
        \\    let x = Node { next: &a as *const Node };
        \\    let y = Node { next: &b as *const Node };
        \\    assert!(a == b);
        \\    assert!(x != y);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "project associated types through distinct nominal reference and value impls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "projection",
        \\trait Ops { type Payload; }
        \\struct Table<T>(T);
        \\impl<T> Ops for &Table<T> { type Payload = T; }
        \\impl<T> Ops for Table<T> { type Payload = u16; }
        \\fn width<O: Ops>(ops: O) -> usize { core::mem::size_of::<O::Payload>() }
        \\#[test] fn check_width() {
        \\    let table = Table(17u64);
        \\    assert_eq!(width(&table), 8);
        \\    assert_eq!(width(table), 2);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "boxed function pointer uses the ordinary ABI through FnMut" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "box_fn",
        \\fn add(a: usize, b: usize) -> usize { a + b }
        \\fn wrap(f: impl FnMut(usize, usize) -> usize) -> Box<dyn FnMut(usize, usize) -> usize> {
        \\    Box::new(f)
        \\}
        \\#[test] fn check_box() {
        \\    let mut f = wrap(add);
        \\    assert_eq!(f(13, 29), 42);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "borrow Self again for a method implemented on a nominal reference" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "reborrow",
        \\trait Ops { fn yes(&self) -> bool; }
        \\struct Table<T> { a: u64, b: T }
        \\impl<T> Ops for &Table<T> { fn yes(&self) -> bool { self.a == 17 } }
        \\fn valid<O: Ops>(ops: O) -> bool { ops.yes() }
        \\#[test] fn check_borrow() {
        \\    let table = Table { a: 17, b: 9u8 };
        \\    assert!(valid(&table));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "relaxed blanket default supplies integer bytes for untyped slices" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "relaxed",
        \\trait Source {}
        \\trait Word { fn word(&mut self) -> u32 { 0x04030201 } }
        \\impl<R: Source + ?Sized> Word for R {}
        \\struct Thing;
        \\impl Source for Thing {}
        \\fn read(r: &mut (impl Word + ?Sized)) -> u32 { r.word() }
        \\#[test] fn check_word() {
        \\    let mut src = Thing;
        \\    let mut bytes = [0; 8];
        \\    bytes[..4].copy_from_slice(&src.word().to_le_bytes());
        \\    bytes[4..].copy_from_slice(&read(&mut src).to_be_bytes());
        \\    assert_eq!(bytes, [1u8, 2, 3, 4, 4, 3, 2, 1]);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "infer vector stride from an associated type bound by a later argument" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vector_projection",
        \\trait Ops { type Payload; }
        \\struct Table<T>(T);
        \\impl<T> Ops for &Table<T> { type Payload = T; }
        \\static TABLE: Table<u8> = Table(0);
        \\struct Buffer<O> { ops: O }
        \\impl<O: Ops> Buffer<O> {
        \\    fn second(items: Vec<O::Payload>, ops: O) -> O::Payload where O::Payload: Copy { items[1] }
        \\}
        \\#[test] fn check_stride() {
        \\    assert_eq!(Buffer::second(vec![1, 2, 3], &TABLE), 2);
        \\    let items = vec![1, 3, 5];
        \\    let value = Buffer::second(items, &TABLE); assert_eq!(value, 3);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "option predicate keeps a temporary guard through the statement" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "guard_temp",
        \\use std::cell::Cell;
        \\struct Guard<'a>(&'a Cell<bool>);
        \\impl Drop for Guard<'_> {
        \\    fn drop(&mut self) { self.0.set(false); }
        \\}
        \\fn acquire(flag: &Cell<bool>) -> Option<Guard<'_>> {
        \\    flag.set(true);
        \\    Some(Guard(flag))
        \\}
        \\fn observe(present: bool, live: bool) { assert!(present && live); }
        \\#[test] fn check_guard() {
        \\    let flag = Cell::new(false);
        \\    observe(acquire(&flag).is_some(), flag.get());
        \\    assert!(acquire(&flag).is_some() && !flag.get());
        \\    assert!(true || acquire(&flag).is_some());
        \\    assert!(!flag.get());
        \\    let owned = acquire(&flag);
        \\    assert!(owned.is_some());
        \\    assert!(flag.get());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
