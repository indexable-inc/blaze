const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "thread sleep waits for Duration and thread calls resolve through imports" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "threads",
        \\use std::thread;
        \\use std::thread::{sleep as pause, panicking};
        \\#[test] fn check_thread() {
        \\    use std::thread::yield_now;
        \\    let dur = std::time::Duration::from_millis(1);
        \\    let start = std::time::Instant::now();
        \\    std::thread::sleep(dur);
        \\    assert!(start.elapsed().as_millis() >= 1u128);
        \\    pause(std::time::Duration::ZERO);
        \\    thread::yield_now();
        \\    yield_now();
        \\    assert!(!panicking());
        \\    assert!(!std::thread::panicking());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "time conversions, equal instants and named fixed precision fields" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "time",
        \\use std::time::{Duration, Instant};
        \\#[test] fn check_time() {
        \\    let start = Instant::now();
        \\    assert_eq!(start.duration_since(start), Duration::ZERO);
        \\    assert_eq!(start.checked_duration_since(start).unwrap().as_nanos(), 0u128);
        \\    assert_eq!(start.saturating_duration_since(start).as_secs(), 0);
        \\    let d = Duration::new(2, 1_004_005_600);
        \\    assert_eq!(d.as_secs(), 3);
        \\    assert_eq!(d.as_millis(), 3004u128);
        \\    assert_eq!(d.as_micros(), 3004005u128);
        \\    assert_eq!(d.subsec_nanos(), 4005600);
        \\    assert_eq!(Duration::from_secs(1).as_nanos(), 1000000000u128);
        \\    assert_eq!(Duration::from_millis(500).as_secs_f32(), 0.5f32);
        \\    assert_eq!(Duration::from_micros(1200).subsec_millis(), 1);
        \\    assert_eq!(Duration::from_nanos(1200).subsec_micros(), 1);
        \\    assert_eq!(format!("{secs:0.6}s {n}", n = d.as_secs(), secs = d.as_secs_f64()), "3.004006s 3");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "shared directory cache keeps weak payload identity across lock scopes" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cache",
        \\use std::sync::{Arc, Weak, RwLock};
        \\use std::collections::HashMap;
        \\use std::ffi::{OsString, OsStr};
        \\#[test] fn check_cache() {
        \\    let cache: Arc<RwLock<HashMap<OsString, Weak<usize>>>> = Arc::new(RwLock::new(HashMap::new()));
        \\    let value = Arc::new(42usize);
        \\    let a = Arc::clone(&value);
        \\    let b = Clone::clone(&value);
        \\    let c = value.clone();
        \\    assert_eq!(Arc::strong_count(&value), 4usize);
        \\    drop(a);
        \\    drop(b);
        \\    drop(c);
        \\    assert_eq!(Arc::strong_count(&value), 1usize);
        \\    let w = Arc::downgrade(&value);
        \\    assert_eq!(Arc::weak_count(&value), 1usize);
        \\    drop(w);
        \\    assert_eq!(Arc::weak_count(&value), 0usize);
        \\    let key = OsStr::new("parent");
        \\    {
        \\        let mut map = cache.write().unwrap();
        \\        map.insert(key.to_os_string(), Arc::downgrade(&value));
        \\        assert!(cache.try_read().is_err());
        \\    }
        \\    let map = cache.read().unwrap();
        \\    let weak = map.get(key).unwrap();
        \\    let hit = weak.upgrade().unwrap();
        \\    assert!(Arc::ptr_eq(&value, &hit));
        \\    assert_eq!(*Weak::clone(weak).upgrade().unwrap(), 42usize);
        \\    assert!(Weak::new().upgrade().is_none());
        \\}
        \\#[test] fn check_guards() {
        \\    let mut lock = RwLock::new(1usize);
        \\    *lock.get_mut().unwrap() = 3usize;
        \\    {
        \\        let a = lock.read().unwrap();
        \\        let b = lock.try_read().unwrap();
        \\        assert_eq!(*a, *b);
        \\        assert!(lock.try_write().is_err());
        \\    }
        \\    {
        \\        let mut w = lock.try_write().unwrap();
        \\        *w += 1usize;
        \\    }
        \\    for i in 0usize..2usize {
        \\        let mut w = lock.write().unwrap();
        \\        if i == 0usize { continue; }
        \\        *w += 1usize;
        \\    }
        \\    assert_eq!(lock.into_inner().unwrap(), 5usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "scoped mutex mapping, atomic updates and boxed mutable captures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sync",
        \\use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        \\#[test] fn check_lock() {
        \\    let m = Some(3usize).map(std::sync::Mutex::new).unwrap();
        \\    {
        \\        let mut guard = m.lock().unwrap();
        \\        *guard += 4usize;
        \\    }
        \\    let guard = m.lock().unwrap();
        \\    assert_eq!(*guard, 7usize);
        \\}
        \\#[test] fn check_atomic() {
        \\    let flag = AtomicBool::new(false);
        \\    flag.store(true, Ordering::Release);
        \\    assert!(flag.load(Ordering::Acquire));
        \\    assert!(flag.swap(false, Ordering::SeqCst));
        \\    assert!(!flag.load(Ordering::Relaxed));
        \\    let count = AtomicUsize::new(4);
        \\    assert_eq!(count.fetch_add(3, Ordering::AcqRel), 4usize);
        \\    assert_eq!(count.load(Ordering::SeqCst), 7usize);
        \\}
        \\#[test] fn check_box() {
        \\    let mut n = 1usize;
        \\    let mut f = Box::new(move |x: usize| -> usize { n += x; n });
        \\    assert_eq!(f(2usize), 3usize);
        \\    assert_eq!(f(4usize), 7usize);
        \\}
        \\#[test] fn check_erased() {
        \\    let n = 4usize;
        \\    let f: std::sync::Arc<dyn Fn(usize) -> usize + Send + Sync> = std::sync::Arc::new(move |x| x + n);
        \\    let g = move |x: usize| -> usize { f(x) };
        \\    assert_eq!(g(3usize), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "deferred join drains messages from cloned senders in order" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "channel",
        \\#[test] fn check_channel() {
        \\    let (tx, rx) = std::sync::mpsc::channel::<usize>();
        \\    let reader = std::thread::spawn(move || -> usize {
        \\        let mut digits = 0usize;
        \\        for digit in rx.iter() { digits = digits * 10usize + digit; }
        \\        digits
        \\    });
        \\    let other = tx.clone();
        \\    tx.send(4usize).unwrap();
        \\    drop(tx);
        \\    other.send(2usize).unwrap();
        \\    drop(other);
        \\    assert_eq!(reader.join().unwrap(), 42usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "cfg-gated signed atomic alias shares storage across atomic and mutable access" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_alias",
        \\use core::sync::atomic::Ordering;
        \\#[cfg(target_has_atomic = "64")]
        \\type MyAtomic = core::sync::atomic::AtomicI64;
        \\#[test] fn check_alias() {
        \\    let mut value = MyAtomic::new(0);
        \\    assert_eq!(value.load(Ordering::Relaxed), 0i64);
        \\    value.store(-3i64, Ordering::Release);
        \\    assert_eq!(value.fetch_add(5i64, Ordering::AcqRel), -3i64);
        \\    assert_eq!(*value.get_mut(), 2i64);
        \\    *value.get_mut() = 9i64;
        \\    assert_eq!(value.load(Ordering::Acquire), 9i64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "nested atomic Ordering alias coexists with cmp Ordering" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_alias",
        \\use std::{cmp::Ordering, sync::atomic::{AtomicBool, Ordering as AtomicOrdering}};
        \\fn order(o: AtomicOrdering) -> AtomicOrdering { o }
        \\#[test] fn check_alias() {
        \\    let flag = AtomicBool::new(false);
        \\    flag.store(true, AtomicOrdering::SeqCst);
        \\    assert!(flag.load(order(AtomicOrdering::Acquire)));
        \\    assert!(flag.swap(false, AtomicOrdering::AcqRel));
        \\    flag.store(true, AtomicOrdering::Release);
        \\    assert!(flag.load(AtomicOrdering::Relaxed));
        \\    assert_eq!(Ordering::Less.reverse(), Ordering::Greater);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic reexports preserve Ordering for compiler_fence and swap" {
    const gpa = std.testing.allocator;
    inline for (.{ "{AtomicUsize, Ordering, compiler_fence}", "*" }) |imports| {
        var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_reexport",
            \\mod prim { pub mod atomic {
            \\    pub use core::sync::atomic::{AtomicUsize, Ordering, compiler_fence};
            \\} }
            \\use crate::prim::atomic::
        ++ imports ++ ";\n" ++
            \\fn swap_val(a: &AtomicUsize, ord: Ordering) -> usize {
            \\    compiler_fence(ord);
            \\    a.swap(5, ord)
            \\}
            \\#[test] fn check_swap() {
            \\    let a = AtomicUsize::new(7);
            \\    assert_eq!(swap_val(&a, Ordering::AcqRel), 7usize);
            \\    assert_eq!(a.load(Ordering::Acquire), 5usize);
            \\}
        , .{ .include_tests = true });
        defer ws.deinit(gpa);
        try runLoweredTests(&ws, "check_", 1);
    }
}

test "grouped imports through a reexported atomic module preserve swap types" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_module_reexport",
        \\mod primitive { pub mod sync { pub use core::sync::atomic; } }
        \\use crate::primitive::sync::atomic::{AtomicUsize, Ordering};
        \\fn swap_val(a: &AtomicUsize, ord: Ordering) -> usize { a.swap(5, ord) }
        \\#[test] fn check_swap() {
        \\    let a = AtomicUsize::new(7);
        \\    assert_eq!(swap_val(&a, Ordering::AcqRel), 7usize);
        \\    assert_eq!(a.load(Ordering::Acquire), 5usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic ordering flows through branches, parameters and patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_order",
        \\use core::sync::atomic::{AtomicUsize, Ordering};
        \\fn read_order(order: Ordering) -> Ordering {
        \\    match order {
        \\        Ordering::Release => Ordering::Acquire,
        \\        _ => Ordering::Relaxed,
        \\    }
        \\}
        \\#[test] fn check_order() {
        \\    let value = AtomicUsize::new(0);
        \\    let order = if value.load(Ordering::Relaxed) == 0 { Ordering::Release } else { Ordering::Relaxed };
        \\    value.store(7, order);
        \\    core::sync::atomic::fence(order);
        \\    assert_eq!(read_order(order), Ordering::Acquire);
        \\    assert_eq!(read_order(Ordering::Relaxed), Ordering::Relaxed);
        \\    assert_eq!(value.load(read_order(order)), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic compare exchange returns observed values and preserves state on failure" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "exchange",
        \\use std::sync::atomic::{AtomicUsize, Ordering};
        \\static STATE: AtomicUsize = AtomicUsize::new(3usize);
        \\#[test] fn check_exchange() {
        \\    assert_eq!(STATE.compare_exchange(3usize, 7usize, Ordering::AcqRel, Ordering::Acquire).unwrap(), 3usize);
        \\    core::hint::spin_loop();
        \\    match STATE.compare_exchange(3usize, 9usize, Ordering::SeqCst, Ordering::Relaxed) {
        \\        Ok(_) => assert!(false),
        \\        Err(old) => assert_eq!(old, 7usize),
        \\    }
        \\    assert!(STATE.compare_exchange_weak(3usize, 11usize, Ordering::Relaxed, Ordering::Relaxed).is_err());
        \\    assert_eq!(STATE.load(Ordering::Acquire), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "LazyLock initializes static strings and dependent borrowed choices once on demand" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "lazy_docs",
        \\use std::sync::LazyLock;
        \\use std::sync::atomic::{AtomicUsize, Ordering};
        \\static CALLS: AtomicUsize = AtomicUsize::new(0usize);
        \\fn make_title() -> String {
        \\    CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\    "title".to_string()
        \\}
        \\static TITLE: LazyLock<String> = LazyLock::new(make_title);
        \\fn doc_long() -> &'static str {
        \\    static DOC: LazyLock<String> = LazyLock::new(|| {
        \\        CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\        let mut doc = String::new();
        \\        doc.push_str("links");
        \\        doc
        \\    });
        \\    &DOC
        \\}
        \\fn doc_choices() -> &'static [&'static str] {
        \\    static CHOICES: LazyLock<Vec<String>> = LazyLock::new(|| {
        \\        CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\        let mut names: Vec<String> = Vec::new();
        \\        names.push("one".to_string());
        \\        names.push("two".to_string());
        \\        names
        \\    });
        \\    static BORROWED: LazyLock<Vec<&'static str>> = LazyLock::new(|| {
        \\        CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\        CHOICES.iter().map(|name| &**name).collect()
        \\    });
        \\    let direct: &'static [&'static str] = &BORROWED;
        \\    assert_eq!(direct.len(), 2usize);
        \\    &*BORROWED
        \\}
        \\#[test] fn check_docs() {
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 0usize);
        \\    assert_eq!(doc_long(), "links");
        \\    assert_eq!(doc_long(), "links");
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 1usize);
        \\    assert_eq!(doc_choices().len(), 2usize);
        \\    assert_eq!(doc_choices()[0], "one");
        \\    assert_eq!(doc_choices()[1], "two");
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 3usize);
        \\    assert_eq!(std::sync::LazyLock::force(&TITLE).as_str(), "title");
        \\    assert_eq!(TITLE.as_str(), "title");
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "OnceLock rejects replacement and get_mut borrows the stored value" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "once_methods",
        \\use std::sync::OnceLock;
        \\use std::cell::OnceCell;
        \\#[test] fn check_lock() {
        \\    let mut cell: OnceLock<u64> = OnceLock::new();
        \\    assert!(cell.get().is_none());
        \\    assert!(cell.get_mut().is_none());
        \\    cell.set(11u64).unwrap();
        \\    if let Err(value) = cell.set(22u64) {
        \\        assert_eq!(*cell.get().unwrap(), 11u64);
        \\        *cell.get_mut().unwrap() = value;
        \\    }
        \\    assert_eq!(*cell.get().unwrap(), 22u64);
        \\}
        \\#[test] fn check_cell() {
        \\    let mut cell: OnceCell<u64> = OnceCell::default();
        \\    assert_eq!(*cell.get_or_init(|| 3u64), 3u64);
        \\    assert_eq!(*cell.get_or_init(|| 4u64), 3u64);
        \\    assert_eq!(cell.take().unwrap(), 3u64);
        \\    assert!(cell.get().is_none());
        \\    cell.set(5u64).unwrap();
        \\    assert_eq!(cell.into_inner().unwrap(), 5u64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "lower regression parallelism" {
    const gpa = std.testing.allocator;
    const expected = try std.fmt.allocPrint(gpa, "{d}usize", .{try std.Thread.getCpuCount()});
    defer gpa.free(expected);
    const source = try std.mem.replaceOwned(u8, gpa,
        \\#[test] fn check_parallelism() {
        \\    let count = std::thread::available_parallelism().map_or(0, |n| n.get());
        \\    assert!(count >= 1usize);
        \\    assert_eq!(count, EXPECTED);
        \\}
    , "EXPECTED", expected);
    defer gpa.free(source);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "parallelism", source, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression scope" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "scope",
        \\#[test] fn check_scope() {
        \\    let mut a = 0usize;
        \\    let mut b = 0usize;
        \\    std::thread::scope(|s| {
        \\        s.spawn(|| { a += 1; });
        \\        let h = s.spawn(|| { b += 1; });
        \\        h.join().unwrap();
        \\    });
        \\    assert_eq!(a, 1usize);
        \\    assert_eq!(b, 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Rung 9: AtomicPtr, UnsafeCell, thread_local!, Mutex::try_lock, and dyn io::Read" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "rung9_ptr",
        \\use std::cell::UnsafeCell;
        \\use std::sync::atomic::{AtomicPtr, Ordering};
        \\use std::sync::Mutex;
        \\thread_local! { static TL_VAL: usize = 99; }
        \\fn read_pair(read_from: &mut dyn std::io::Read) {
        \\    let mut buf = [0u8; 2];
        \\    assert_eq!(read_from.read(&mut buf).unwrap(), 2usize);
        \\    assert_eq!(buf[0], b'a');
        \\    assert_eq!(buf[1], b'b');
        \\}
        \\#[test] fn check_ptr() {
        \\    let slot: AtomicPtr<usize> = AtomicPtr::new(core::ptr::null_mut());
        \\    let raw = Box::into_raw(Box::new(42usize));
        \\    let old = slot.compare_exchange(core::ptr::null_mut(), raw, Ordering::SeqCst, Ordering::SeqCst).unwrap();
        \\    assert!(old.is_null());
        \\    let ptr = slot.compare_exchange(raw, core::ptr::null_mut(), Ordering::SeqCst, Ordering::SeqCst).unwrap();
        \\    unsafe {
        \\        assert_eq!(*ptr.as_ref().unwrap(), 42usize);
        \\        let owned = Box::from_raw(ptr);
        \\        assert_eq!(*owned, 42usize);
        \\    }
        \\    let cell = UnsafeCell::new(None::<usize>);
        \\    unsafe { *cell.get() = Some(7); }
        \\    assert_eq!(cell.into_inner(), Some(7));
        \\    assert_eq!(TL_VAL.with(|v| *v), 99usize);
        \\    assert!(Mutex::new(10usize).try_lock().is_ok());
        \\    let mut input: &[u8] = b"abc".as_slice();
        \\    read_pair(&mut input);
        \\    assert_eq!(input.len(), 1usize);
        \\    assert_eq!(input[0], b'c');
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "AtomicPtr load preserves the raw receiver for an aggregate pointee" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "lazy_poll",
        \\use std::sync::atomic::{AtomicPtr, Ordering};
        \\struct Lazy<T, F> { data: AtomicPtr<T>, create: F }
        \\impl<T, F> Lazy<T, F> {
        \\    fn poll(&self) -> Option<&T> {
        \\        let ptr = self.data.load(Ordering::Acquire);
        \\        if ptr.is_null() { return None; }
        \\        Some(unsafe { &*ptr })
        \\    }
        \\}
        \\#[test] fn check_poll() {
        \\    let mut value: Option<usize> = None;
        \\    let lazy: Lazy<Option<usize>, usize> = Lazy {
        \\        data: AtomicPtr::new(core::ptr::null_mut()), create: 0usize,
        \\    };
        \\    assert!(lazy.poll().is_none());
        \\    lazy.data.store(&mut value as *mut Option<usize>, Ordering::Release);
        \\    assert!(lazy.poll().is_some());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "AtomicIsize get_mut aliases the slot read by load" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_slot",
        \\use core::sync::atomic::{AtomicIsize, Ordering};
        \\#[test] fn check_slot() {
        \\    let mut counter = AtomicIsize::new(5isize);
        \\    let slot = counter.get_mut();
        \\    assert_eq!(*slot, 5isize);
        \\    *slot = -7isize;
        \\    assert_eq!(counter.load(Ordering::Relaxed), -7isize);
        \\    *AtomicIsize::get_mut(&mut counter) = 9isize;
        \\    assert_eq!(counter.load(Ordering::Relaxed), 9isize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "worker stack supports nested large array frames" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "worker_stack",
        \\use std::thread;
        \\fn nested(n: usize) -> usize {
        \\    let mut bytes = [0u8; 65536];
        \\    bytes[n] = 1;
        \\    let inner = if n == 0 { 0 } else { nested(n - 1) };
        \\    inner + bytes[n] as usize
        \\}
        \\#[test] fn check_stack() {
        \\    let worker = thread::spawn(|| nested(8));
        \\    assert_eq!(worker.join().unwrap(), 9usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "spawn releases moved child pipe on worker return" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pipe_capture",
        \\use std::io::{Read, Write};
        \\use std::process::{Command, Stdio};
        \\use std::thread;
        \\#[test] fn check_eof() {
        \\    let mut child = Command::new("/bin/cat").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        \\    let mut input = child.stdin.take().unwrap();
        \\    let worker = thread::spawn(move || { input.write_all(b"hello").unwrap(); });
        \\    worker.join().unwrap();
        \\    let mut pipe = child.stdout.take().unwrap();
        \\    let mut bytes = Vec::new();
        \\    assert_eq!(pipe.read_to_end(&mut bytes).unwrap(), 5usize);
        \\    assert_eq!(bytes.as_slice(), b"hello");
        \\    drop(pipe);
        \\    assert!(child.wait().unwrap().success());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "match try_lock guard stays locked until drop or scope exit" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "match_try_lock",
        \\use std::sync::{Arc, Mutex};
        \\use std::thread;
        \\#[test] fn check_guard_lifetime() {
        \\    let m = Mutex::new(Vec::<usize>::new());
        \\    for _ in 0..1 {
        \\        let mut guard = match m.try_lock() {
        \\            Err(_) => continue,
        \\            Ok(g) => g,
        \\        };
        \\        assert!(m.try_lock().is_err());
        \\        guard.push(7);
        \\        drop(guard);
        \\        assert!(m.try_lock().is_ok());
        \\    }
        \\    let n = match m.try_lock() {
        \\        Ok(g) => g.len(),
        \\        Err(_) => 0,
        \\    };
        \\    assert_eq!(n, 1usize);
        \\    assert!(m.try_lock().is_ok());
        \\}
        \\#[test] fn check_pool_contention() {
        \\    let shared = Arc::new(Mutex::new(vec![1usize, 2, 3, 4]));
        \\    let mut handles = Vec::new();
        \\    for _ in 0..4 {
        \\        let s = Arc::clone(&shared);
        \\        handles.push(thread::spawn(move || {
        \\            for _ in 0..200 {
        \\                let mut v = loop {
        \\                    let mut g = match s.try_lock() {
        \\                        Err(_) => continue,
        \\                        Ok(g) => g,
        \\                    };
        \\                    if let Some(x) = g.pop() {
        \\                        break x;
        \\                    }
        \\                    drop(g);
        \\                    thread::yield_now();
        \\                };
        \\                v += 1;
        \\                loop {
        \\                    let mut g = match s.try_lock() {
        \\                        Err(_) => continue,
        \\                        Ok(g) => g,
        \\                    };
        \\                    g.push(v);
        \\                    break;
        \\                }
        \\            }
        \\        }));
        \\    }
        \\    for h in handles {
        \\        h.join().unwrap();
        \\    }
        \\    let sum: usize = shared.lock().unwrap().iter().copied().sum();
        \\    assert_eq!(sum, 810usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "reclaiming allocator recycles all size classes, zero-inits recycled blocks, and bounds address span under churn" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "allocator_churn",
        \\#[test] fn check_reuse() {
        \\    let mut size = 16usize;
        \\    while size <= 131072 {
        \\        let dirty = vec![165u8; size];
        \\        assert_eq!(dirty[size - 1], 165u8);
        \\        drop(dirty);
        \\        let clean = vec![0u8; size];
        \\        assert_eq!(clean.len(), size);
        \\        for i in 0..size { assert_eq!(clean[i], 0u8); }
        \\        drop(clean);
        \\        size *= 2;
        \\    }
        \\
        \\    let mut low = usize::MAX;
        \\    let mut high = 0usize;
        \\    for _ in 0..100_000 {
        \\        let bytes = Vec::<u8>::with_capacity(4096);
        \\        let ptr = bytes.as_ptr() as usize;
        \\        if ptr < low { low = ptr; }
        \\        if ptr > high { high = ptr; }
        \\        let text = String::from("churn");
        \\        let block = Box::new([7u8; 4096]);
        \\        drop(block);
        \\        drop(text);
        \\        drop(bytes);
        \\    }
        \\    assert!(high - low < 2 * 1024 * 1024);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "reclaiming allocator recycles cross-thread mpsc allocations without unbounded growth" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "allocator_handoff",
        \\use std::sync::mpsc;
        \\type Payload = Vec<u8>;
        \\#[test] fn check_handoff() {
        \\    let (tx, rx) = mpsc::channel::<Payload>();
        \\    // Bound the live backlog independently of producer scheduling.
        \\    let (ack, ready) = mpsc::channel::<usize>();
        \\    let worker = std::thread::spawn(move || -> (usize, usize) {
        \\        let mut low = usize::MAX;
        \\        let mut high = 0usize;
        \\        for batch in 0..40usize {
        \\            for i in 0..100usize {
        \\                let mut bytes = Vec::<u8>::with_capacity(4096);
        \\                bytes.push(batch as u8);
        \\                bytes.push(i as u8);
        \\                let ptr = bytes.as_ptr() as usize;
        \\                if ptr < low { low = ptr; }
        \\                if ptr > high { high = ptr; }
        \\                tx.send(bytes).unwrap();
        \\            }
        \\            assert_eq!(ready.recv().unwrap(), batch);
        \\        }
        \\        (low, high)
        \\    });
        \\    for batch in 0..40usize {
        \\        for i in 0..100usize {
        \\            let bytes = rx.recv().unwrap();
        \\            assert_eq!(bytes.len(), 2usize);
        \\            assert_eq!(bytes[0], batch as u8);
        \\            assert_eq!(bytes[1], i as u8);
        \\            drop(bytes);
        \\        }
        \\        ack.send(batch as usize).unwrap();
        \\    }
        \\    let (low, high) = worker.join().unwrap();
        \\    assert!(high - low < 8 * 1024 * 1024);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "match and if-let moving out of owned Drop enum do not double-drop or UAF" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "frame_drop",
        \\struct Tracked { data: Vec<u8>, drops: *mut usize }
        \\impl Drop for Tracked {
        \\    fn drop(&mut self) {
        \\        unsafe { *self.drops += 1; }
        \\        self.data.clear();
        \\    }
        \\}
        \\enum Frame { Expr(Tracked), Empty }
        \\impl Frame {
        \\    fn unwrap_expr(self) -> Tracked {
        \\        match self {
        \\            Frame::Expr(e) => e,
        \\            Frame::Empty => panic!(),
        \\        }
        \\    }
        \\}
        \\fn make_frame(drops: &mut usize) -> Frame {
        \\    Frame::Expr(Tracked { data: vec![3u8, 17, 255], drops: drops as *mut usize })
        \\}
        \\fn verify(e: &Tracked) {
        \\    assert_eq!(e.data.len(), 3usize);
        \\    assert_eq!(e.data[0], 3u8);
        \\    assert_eq!(e.data[1], 17u8);
        \\    assert_eq!(e.data[2], 255u8);
        \\}
        \\#[test] fn check_frame() {
        \\    let mut drops = 0usize;
        \\    {
        \\        let e = make_frame(&mut drops).unwrap_expr();
        \\        assert_eq!(drops, 0usize);
        \\        verify(&e);
        \\        drop(e);
        \\        assert_eq!(drops, 1usize);
        \\    }
        \\    assert_eq!(drops, 1usize);
        \\    {
        \\        let frame = make_frame(&mut drops);
        \\        if let Frame::Expr(e) = frame {
        \\            assert_eq!(drops, 1usize);
        \\            verify(&e);
        \\            drop(e);
        \\            assert_eq!(drops, 2usize);
        \\        } else { panic!(); }
        \\    }
        \\    assert_eq!(drops, 2usize);
        \\    {
        \\        let frame = make_frame(&mut drops);
        \\        match frame {
        \\            Frame::Expr(ref e) => verify(e),
        \\            Frame::Empty => panic!(),
        \\        }
        \\        assert_eq!(drops, 2usize);
        \\    }
        \\    assert_eq!(drops, 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "owned for loop transfers strings out of the vector" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "owned_for",
        \\#[test] fn check_transfer() {
        \\    let mut kept = Vec::new();
        \\    {
        \\        let mut words = Vec::new();
        \\        words.push(String::from("alpha"));
        \\        words.push(String::from("beta"));
        \\        for word in words { kept.push(word); }
        \\    }
        \\    assert_eq!(kept[0].as_str(), "alpha");
        \\    assert_eq!(kept[1].as_str(), "beta");
        \\    drop(kept);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "implicit Vec String and Box drops bound allocation spans independently" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "scope_churn",
        \\#[test] fn check_churn() {
        \\    let mut low = [usize::MAX; 3];
        \\    let mut high = [0usize; 3];
        \\    for _ in 0..4096 {
        \\        let bytes = vec![7u8; 4096];
        \\        let mut text = String::with_capacity(4096);
        \\        text.push_str("churn");
        \\        let block = Box::new([9u8; 4096]);
        \\        let addresses = [bytes.as_ptr() as usize, text.as_ptr() as usize, &*block as *const _ as usize];
        \\        for i in 0..3 {
        \\            let p = addresses[i];
        \\            if p < low[i] { low[i] = p; }
        \\            if p > high[i] { high[i] = p; }
        \\        }
        \\    }
        \\    for i in 0..3 { assert!(high[i] - low[i] < 2 * 1024 * 1024); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "shadowing match binding moves the original enum before rebinding" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "shadow_move",
        \\enum Kind { Empty, Data(Box<u64>) }
        \\fn transfer(kind: Kind) -> Kind {
        \\    match kind {
        \\        Kind::Empty => Kind::Empty,
        \\        kind => kind,
        \\    }
        \\}
        \\#[test] fn check_transfer() {
        \\    let kept = transfer(Kind::Data(Box::new(42u64)));
        \\    let other = Box::new(99u64);
        \\    match kept {
        \\        Kind::Data(value) => assert_eq!(*value, 42),
        \\        Kind::Empty => assert!(false),
        \\    }
        \\    assert_eq!(*other, 99);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "extend moves boxed elements through a by-value call" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "extend_move",
        \\fn identity(value: Box<u64>) -> Box<u64> { value }
        \\#[test] fn check_extend() {
        \\    let mut kept = Vec::new();
        \\    {
        \\        let item = Box::new(42u64);
        \\        let mut source = Vec::new();
        \\        source.push(identity(item));
        \\        kept.extend(source);
        \\    }
        \\    let other = Box::new(99u64);
        \\    assert_eq!(*kept[0], 42);
        \\    assert_eq!(*other, 99);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
