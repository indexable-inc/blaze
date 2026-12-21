const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "pod slice checked tail and inferred cast through Ok tuple" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pod_cast",
        \\fn split(data: &[u8]) -> Result<(&[u8; 2], &[u8]), ()> {
        \\    let size = 2usize;
        \\    let tail = data.get(size..).ok_or(())?;
        \\    let ptr = data.as_ptr();
        \\    let head = unsafe { &*ptr.cast() };
        \\    Ok((head, tail))
        \\}
        \\#[test] fn check_split() {
        \\    assert!(split(b"x").is_err());
        \\    let (head, tail) = split(b"abc").unwrap();
        \\    assert_eq!(head[1], 98u8);
        \\    assert_eq!(tail.len(), 1usize);
        \\    assert_eq!(tail[0], 99u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "slab rollover preserves live allocations and page layouts" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\#[test] fn check_slab() {
        \\    let live = Box::new(99usize);
        \\    for i in 0usize..10001usize {
        \\        let b = Box::new(i);
        \\        let mut v = Vec::new();
        \\        for j in 0usize..35usize { v.push(i + j); }
        \\        let mut s = String::from("abc");
        \\        s.push_str("0123456789012345678901234567890123456789");
        \\        assert_eq!(s.len(), 43usize);
        \\        assert_eq!(v[0], *b);
        \\        assert_eq!(v[34], i + 34usize);
        \\    }
        \\    {
        \\        let mut large = vec![1u8; 70001usize];
        \\        large.push(2u8);
        \\        assert_eq!(large[70000], 1u8);
        \\        assert_eq!(large[70001], 2u8);
        \\    }
        \\    assert_eq!(*live, 99usize);
        \\    unsafe {
        \\        let small = std::alloc::Layout::new::<u64>();
        \\        let p = std::alloc::alloc_zeroed(small);
        \\        assert_eq!(*(p as *mut u64), 0u64);
        \\        std::alloc::dealloc(p, small);
        \\        let Ok(layout) = std::alloc::Layout::from_size_align(128usize, 64usize) else { panic!() };
        \\        let q = std::alloc::alloc_zeroed(layout);
        \\        assert_eq!((q as usize) % 64usize, 0usize);
        \\        assert_eq!(*q.add(127usize), 0u8);
        \\        std::alloc::dealloc(q, layout);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "RefCell vector borrows release on drop, scope exit and temporary use" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "refcell_vec",
        \\use std::cell::RefCell;
        \\fn append(bytes: &mut Vec<u8>) { bytes.push(7u8); }
        \\fn length(bytes: &Vec<u8>) -> usize { bytes.len() }
        \\#[test] fn check_refcell() {
        \\    let cell: RefCell<Vec<u8>> = RefCell::new(vec![0; 8 * (1 << 10)]);
        \\    let first = cell.borrow();
        \\    let second = cell.try_borrow().unwrap();
        \\    assert_eq!(first.len(), 8192usize);
        \\    drop(first);
        \\    assert!(cell.try_borrow_mut().is_err());
        \\    drop(second);
        \\    {
        \\        let mut writer = cell.try_borrow_mut().unwrap();
        \\        assert!(cell.try_borrow().is_err());
        \\        writer.clear();
        \\    }
        \\    append(&mut *cell.borrow_mut());
        \\    assert_eq!(length(&*cell.borrow()), 1usize);
        \\    let copy = cell.clone();
        \\    assert_eq!(RefCell::clone(&copy).into_inner().len(), 1usize);
        \\    cell.borrow_mut().clear();
        \\    assert_eq!(copy.into_inner()[0], 7u8);
        \\    let old = cell.replace(vec![3u8]);
        \\    assert_eq!(old.len(), 0usize);
        \\    let taken = cell.take();
        \\    assert_eq!(taken[0], 3u8);
        \\    assert_eq!(cell.borrow().len(), 0usize);
        \\    let mut empty: RefCell<Vec<u8>> = RefCell::default();
        \\    empty.get_mut().push(5u8);
        \\    assert_eq!(empty.into_inner()[0], 5u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "prelude and qualified drop consume raw Box temporaries alongside a Drop impl" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "drop_box",
        \\use std::sync::atomic::AtomicPtr;
        \\struct Slot { data: AtomicPtr<usize>, drops: *mut usize }
        \\impl Slot {
        \\    fn discard(&self, ptr: *mut usize) {
        \\        drop(unsafe { Box::from_raw(ptr) });
        \\    }
        \\}
        \\impl Drop for Slot {
        \\    fn drop(&mut self) {
        \\        let ptr = *self.data.get_mut();
        \\        if !ptr.is_null() {
        \\            unsafe { *self.drops += 1usize; }
        \\            core::mem::drop(unsafe { Box::from_raw(ptr) });
        \\        }
        \\    }
        \\}
        \\#[test] fn check_drop() {
        \\    let ptr = Box::into_raw(Box::new(42usize));
        \\    let mut drops = 0usize;
        \\    let slot = Slot { data: AtomicPtr::new(ptr), drops: &mut drops };
        \\    slot.discard(Box::into_raw(Box::new(7usize)));
        \\    let owned = Box::new(slot);
        \\    std::mem::drop(owned);
        \\    assert_eq!(drops, 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "marker fields and volatile access through uninitialized storage survive a Box round trip" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "marker_storage",
        \\use std::marker::PhantomData;
        \\use core::mem::MaybeUninit;
        \\struct Entry { marker: PhantomData<u32>, value: u32 }
        \\#[test] fn check_storage() {
        \\    let mut slot = MaybeUninit::<u32>::uninit();
        \\    unsafe {
        \\        core::ptr::write_volatile(slot.as_mut_ptr(), 37u32);
        \\        let value = core::ptr::read_volatile(slot.as_ptr());
        \\        let raw = Box::into_raw(Box::new(Entry { marker: PhantomData, value }));
        \\        let entry = Box::from_raw(raw);
        \\        assert_eq!(entry.value, 37u32);
        \\        assert_eq!(core::mem::size_of::<Entry>(), 4usize);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Deref and DerefMut through Vec coerce to shared and mutable slices" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deref_vec_slice",
        \\struct Tokens(Vec<u32>);
        \\impl std::ops::Deref for Tokens {
        \\    type Target = Vec<u32>;
        \\    fn deref(&self) -> &Vec<u32> { &self.0 }
        \\}
        \\impl std::ops::DerefMut for Tokens {
        \\    fn deref_mut(&mut self) -> &mut Vec<u32> { &mut self.0 }
        \\}
        \\fn sum(xs: &[u32]) -> u32 { xs[0] + xs[1] }
        \\fn inc(xs: &mut [u32]) { xs[1] += 1; }
        \\#[test] fn check_tokens() {
        \\    let mut tokens = Tokens(vec![10u32, 20u32]);
        \\    assert_eq!(sum(&tokens), 30);
        \\    inc(&mut tokens);
        \\    assert_eq!(sum(&tokens), 31);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "method calls auto-deref a generic guard into the original Vec" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "guard_methods",
        \\struct Guard<'a, T>(&'a mut T);
        \\impl<'a, T> std::ops::Deref for Guard<'a, T> {
        \\    type Target = T;
        \\    fn deref(&self) -> &T { self.0 }
        \\}
        \\impl<'a, T> std::ops::DerefMut for Guard<'a, T> {
        \\    fn deref_mut(&mut self) -> &mut T { self.0 }
        \\}
        \\#[test] fn check_guard() {
        \\    let mut v = Vec::<i32>::new();
        \\    let mut g = Guard(&mut v);
        \\    g.push(10);
        \\    assert_eq!(g.last().copied(), Some(10));
        \\    assert_eq!(g.len(), 1);
        \\    assert_eq!(v.len(), 1);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Cell snapshots Copy aggregates and exposes live storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cell_storage",
        \\use core::cell::Cell;
        \\struct Pair<T> { ptr: *mut T, len: usize }
        \\impl<T> Copy for Pair<T> {}
        \\impl<T> Clone for Pair<T> { fn clone(&self) -> Self { *self } }
        \\#[test] fn check_cell() {
        \\    let mut n = 1u32;
        \\    let p = &mut n as *mut u32;
        \\    let c = Cell::new(Pair { ptr: p, len: 3usize });
        \\    let saved = c.get();
        \\    c.set(Pair { ptr: p, len: 5usize });
        \\    let old = c.replace(saved);
        \\    assert_eq!(old.len, 5usize);
        \\    assert_eq!(c.into_inner().len, 3usize);
        \\    let mut v = Cell::new(9u32);
        \\    assert_eq!(v.take(), 9u32);
        \\    assert_eq!(v.get(), 0u32);
        \\    *v.get_mut() = 7u32;
        \\    let a = [2u32, 4u32];
        \\    unsafe { assert_eq!(*v.as_ptr(), 7u32); assert_eq!(*a.get_unchecked(1usize), 4u32); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "later Cell replacement constrains a generic buffer allocated before pointer copy" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "buffer_copy",
        \\use core::cell::Cell;
        \\use core::mem::MaybeUninit;
        \\use core::ptr;
        \\#[derive(Clone, Copy)]
        \\struct Buffer<T> { ptr: *mut T }
        \\impl<T> Buffer<T> {
        \\    fn alloc(cap: usize) -> Self {
        \\        assert_eq!(cap, 1usize);
        \\        let p = Box::into_raw(Box::new(MaybeUninit::<T>::uninit()));
        \\        Buffer { ptr: p as *mut T }
        \\    }
        \\    fn at(&self, i: usize) -> *mut T { unsafe { self.ptr.add(i) } }
        \\}
        \\#[test] fn check_copy() {
        \\    let mut value = 0x12345678u32;
        \\    let cell = Cell::new(Buffer { ptr: &mut value as *mut u32 });
        \\    let old = cell.get();
        \\    let cap = 1usize;
        \\    let new = Buffer::alloc(cap);
        \\    let i = 0usize;
        \\    unsafe { ptr::copy_nonoverlapping(old.at(i), new.at(i), 1); }
        \\    cell.replace(new);
        \\    let copied = unsafe { Box::from_raw(cell.get().ptr) };
        \\    assert_eq!(*copied, 0x12345678u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "ptr operations scale counts, preserve overlapping sources and snapshot old values" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ptr_ops",
        \\use std::ptr;
        \\#[test] fn check_scalar() {
        \\    let mut a = [11u32, 22u32, 0u32, 0u32];
        \\    let p = &mut a as *mut [u32; 4] as *mut u32;
        \\    unsafe {
        \\        ptr::copy_nonoverlapping(p, p.add(2), 2);
        \\        assert_eq!(ptr::read(p.add(3)), 22u32);
        \\        ptr::copy(p, p.add(1), 2);
        \\        ptr::write_bytes(p, 1u8, 2);
        \\        ptr::swap(p.add(1), p.add(2));
        \\        assert_eq!(ptr::replace(p.add(1), 33u32), 22u32);
        \\        assert_eq!(ptr::read(p.add(2)), 0x01010101u32);
        \\        ptr::write_volatile(p, 44u32);
        \\        assert_eq!(ptr::read_volatile(p), 44u32);
        \\        assert_eq!(ptr::read(p.add(1)), 33u32);
        \\    }
        \\}
        \\#[derive(Clone, Copy)]
        \\struct Pair { x: u64, y: u64 }
        \\#[test] fn check_swap_borrowed_fields() {
        \\    let mut pair = (Pair { x: 1, y: 2 }, Pair { x: 3, y: 4 });
        \\    let (ref mut a, ref mut b) = pair;
        \\    core::mem::swap(a, b);
        \\    assert_eq!(pair.0.x, 3u64);
        \\    assert_eq!(pair.0.y, 4u64);
        \\    assert_eq!(pair.1.x, 1u64);
        \\    assert_eq!(pair.1.y, 2u64);
        \\}
        \\#[test] fn check_struct() {
        \\    let mut a = [Pair { x: 1, y: 2 }, Pair { x: 3, y: 4 }, Pair { x: 5, y: 6 }];
        \\    let p = &mut a as *mut [Pair; 3] as *mut Pair;
        \\    unsafe {
        \\        std::ptr::copy_nonoverlapping(p, p.add(2), 1);
        \\        assert_eq!(ptr::read(p.add(2)).y, 2u64);
        \\        core::ptr::copy(p, p.add(1), 2);
        \\        ptr::write_bytes(p, 0u8, 2);
        \\        ptr::swap(p.add(1), p.add(2));
        \\        let old = ptr::replace(p.add(1), Pair { x: 7, y: 8 });
        \\        assert_eq!(old.x, 3u64);
        \\        assert_eq!(old.y, 4u64);
        \\        assert_eq!(ptr::read(p.add(2)).y, 0u64);
        \\        ptr::write_volatile(p, Pair { x: 9, y: 10 });
        \\        let got = ptr::read_volatile(p);
        \\        assert_eq!(got.y, 10u64);
        \\        assert_eq!(ptr::read(p.add(1)).y, 8u64);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "reborrow a custom Deref vector and destructure borrowed enum items" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deref_tokens",
        \\enum Token { Literal(char), Wildcard }
        \\struct Tokens(Vec<Token>);
        \\impl std::ops::Deref for Tokens {
        \\    type Target = Vec<Token>;
        \\    fn deref(&self) -> &Vec<Token> { &self.0 }
        \\}
        \\impl std::ops::DerefMut for Tokens {
        \\    fn deref_mut(&mut self) -> &mut Vec<Token> { &mut self.0 }
        \\}
        \\struct Glob { tokens: Tokens }
        \\impl Glob {
        \\    fn literal(&self) -> Option<String> {
        \\        let mut lit = String::new();
        \\        for t in &*self.tokens {
        \\            let Token::Literal(c) = *t else { return None };
        \\            lit.push(c);
        \\        }
        \\        Some(lit)
        \\    }
        \\}
        \\#[test] fn check_literal() {
        \\    let mut g = Glob { tokens: Tokens(vec![Token::Literal('a'), Token::Literal('b')]) };
        \\    let Some(lit) = g.literal() else { panic!() };
        \\    assert_eq!(lit, "ab");
        \\    let v = &mut *g.tokens;
        \\    v.push(Token::Wildcard);
        \\    assert!(g.literal().is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "raw pointer distances distinguish elements from bytes in both directions" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ptr_distances",
        \\#[test] fn check_distances() {
        \\    let mut words = [0u32; 4];
        \\    let p = words.as_mut_ptr();
        \\    let b = p.cast::<u8>() as *const u8;
        \\    unsafe {
        \\        assert_eq!(b.add(7).offset_from(b), 7isize);
        \\        assert_eq!(b.offset_from(b.add(7)), -7isize);
        \\        let q = p.add(3);
        \\        assert_eq!(q.offset_from(p), 3isize);
        \\        assert_eq!(p.offset_from(q), -3isize);
        \\        assert_eq!(q.offset_from_unsigned(p), 3usize);
        \\        assert_eq!(q.byte_offset_from(b), 12isize);
        \\        assert_eq!(p.byte_offset_from(q), -12isize);
        \\        assert_eq!(q.byte_sub(5).byte_offset_from_unsigned(p), 7usize);
        \\        assert_eq!(p.byte_add(5).byte_offset_from(b), 5isize);
        \\        assert_eq!(q.wrapping_offset(-2).offset_from(p), 1isize);
        \\        assert_eq!(q.wrapping_byte_offset(-2).byte_offset_from(p), 10isize);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "slice tail metadata counts elements after a padded prefix" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "tail",
        \\struct Packet<T: ?Sized> { tag: u8, words: T }
        \\#[test] fn check_offset() {
        \\    let words = &PACKET.words;
        \\    static PACKET: &Packet<[u32]> = &Packet { words: [17, 42], tag: 5 };
        \\    const COUNT: usize = 2;
        \\    assert_eq!(PACKET.tag, 5u8);
        \\    assert_eq!(PACKET.words.len(), COUNT);
        \\    assert_eq!(words[0], 17u32);
        \\    assert_eq!(words[1], 42u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_offset", 1);
}

test "transparent slice tail preserves mutable borrows and boxed raw pointer metadata" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_view",
        \\#[repr(transparent)]
        \\struct View { data: [u8] }
        \\impl AsMut<[u8]> for View {
        \\    fn as_mut(&mut self) -> &mut [u8] { &mut self.data }
        \\}
        \\impl AsMut<View> for [u8] {
        \\    fn as_mut(&mut self) -> &mut View { View::new_mut(self) }
        \\}
        \\impl View {
        \\    fn new_mut<B: ?Sized + AsMut<[u8]>>(input: &mut B) -> &mut View {
        \\        View::from_slice_mut(input.as_mut())
        \\    }
        \\    fn from_slice_mut(input: &mut [u8]) -> &mut View {
        \\        unsafe { &mut *(input as *mut [u8] as *mut View) }
        \\    }
        \\    fn from_slice(input: &[u8]) -> &View {
        \\        unsafe { &*(input as *const [u8] as *const View) }
        \\    }
        \\    fn wrap(input: Box<[u8]>) -> Box<View> {
        \\        unsafe { Box::from_raw(Box::into_raw(input) as _) }
        \\    }
        \\    fn unwrap_view(input: Box<View>) -> Box<[u8]> {
        \\        unsafe { Box::from_raw(Box::into_raw(input) as _) }
        \\    }
        \\}
        \\#[test] fn check_borrow() {
        \\    let mut bytes = [3u8, 5u8, 7u8];
        \\    let view = View::new_mut(&mut bytes);
        \\    assert_eq!(view.data.len(), 3usize);
        \\    View::new_mut(view).data[1] = 11u8;
        \\    let slice: &mut [u8] = &mut bytes;
        \\    View::new_mut(slice).data[2] = 13u8;
        \\    let shared = View::from_slice(&bytes);
        \\    assert_eq!(shared.data[1], 11u8);
        \\    assert_eq!(shared.data[2], 13u8);
        \\}
        \\#[test] fn check_box() {
        \\    let mut bytes = vec![17u8, 19u8];
        \\    View::new_mut(&mut bytes).data[0] = 23u8;
        \\    let mut boxed = bytes.into_boxed_slice();
        \\    View::new_mut(&mut boxed).data[1] = 29u8;
        \\    let ptr = boxed.as_ptr();
        \\    let view = View::wrap(boxed);
        \\    assert_eq!(view.data.len(), 2usize);
        \\    let result = View::unwrap_view(view);
        \\    assert_eq!(result.as_ptr(), ptr);
        \\    assert_eq!(result.len(), 2usize);
        \\    assert_eq!(result[0], 23u8);
        \\    assert_eq!(result[1], 29u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "owned unsized pointers preserve metadata across borrowed lookup and optional storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "owned_slices",
        \\use std::sync::Arc;
        \\use std::collections::HashMap;
        \\use std::collections::HashSet;
        \\fn first(s: &str) -> u8 { s.as_bytes()[0] }
        \\fn last(s: &[u32]) -> u32 { s[s.len() - 1] }
        \\#[test] fn check_names() {
        \\    let mut groups: HashMap<Arc<str>, usize> = HashMap::new();
        \\    let mut names: Vec<Option<Arc<str>>> = Vec::new();
        \\    let input = String::from("alpha");
        \\    let name = Arc::<str>::from(input.as_ref());
        \\    assert!(!groups.contains_key(&*name));
        \\    assert_eq!(first(&name), 97u8);
        \\    assert_eq!(name.len(), 5usize);
        \\    groups.insert(Arc::clone(&name), 7usize);
        \\    assert!(groups.contains_key("alpha"));
        \\    assert!(!groups.contains_key("alph"));
        \\    assert_eq!(*groups.get("alpha").unwrap(), 7usize);
        \\    names.push(None);
        \\    names.push(Some(name));
        \\    names.push(None);
        \\    assert!(names[0].as_deref().is_none());
        \\    assert_eq!(names[1].as_deref().unwrap(), "alpha");
        \\    assert!(names[2].as_deref().is_none());
        \\    assert_eq!(groups.remove("alpha").unwrap(), 7usize);
        \\    assert!(!groups.contains_key("alpha"));
        \\    assert_eq!(core::mem::size_of::<Arc<str>>(), 16usize);
        \\    let stride = core::mem::size_of::<Option<Arc<str>>>();
        \\    assert_eq!(stride, 24usize);
        \\    assert_eq!(stride, core::mem::size_of::<Option<&str>>());
        \\}
        \\#[test] fn check_keys() {
        \\    let mut keys: HashSet<Arc<str>> = HashSet::new();
        \\    let key: Arc<str> = "beta".into();
        \\    keys.insert(key.clone());
        \\    assert!(keys.contains("beta"));
        \\    assert!(keys.remove("beta"));
        \\    let mut groups: HashMap<Box<str>, usize> = HashMap::new();
        \\    let boxed = Box::<str>::from("gamma");
        \\    assert!(!boxed.is_empty());
        \\    assert_eq!(first(boxed.as_ref()), 103u8);
        \\    groups.insert(boxed, 9usize);
        \\    assert_eq!(*groups.get("gamma").unwrap(), 9usize);
        \\}
        \\#[test] fn check_words() {
        \\    let mut data = [17u32, 29u32, 500u32];
        \\    let slice: &[u32] = &data;
        \\    let words = Arc::<[u32]>::from(slice);
        \\    let boxed = Box::<[u32]>::from(slice);
        \\    data[2] = 0u32;
        \\    let other = words.clone();
        \\    assert_eq!(words.as_ptr(), other.as_ptr());
        \\    assert_eq!(other.len(), 3usize);
        \\    assert_eq!(last(&other), 500u32);
        \\    assert_eq!(last(&*boxed), 500u32);
        \\    assert_eq!(boxed[1], 29u32);
        \\    let cloned = boxed.clone();
        \\    assert_ne!(cloned.as_ptr(), boxed.as_ptr());
        \\    assert_eq!(cloned[2], 500u32);
        \\    let moved: Arc<[u32]> = Arc::from(vec![3u32, 5u32]);
        \\    assert_eq!(last(&moved), 5u32);
        \\    let empty = String::new().into_boxed_str();
        \\    assert!(empty.is_empty());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "boxed uninitialized slice round trips through thin and wide raw pointers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "boxed_slots",
        \\use core::mem::MaybeUninit;
        \\use core::ptr;
        \\#[test] fn check_slots() {
        \\    let p = Box::into_raw((0..4).map(|_| MaybeUninit::<u32>::uninit())
        \\        .collect::<Box<[_]>>()).cast::<u32>();
        \\    unsafe {
        \\        ptr::write_volatile(p.add(2), 73u32);
        \\        let view = ptr::slice_from_raw_parts(p, 4).cast::<u32>();
        \\        assert_eq!(ptr::read_volatile(view.add(3).offset(-1isize)), 73u32);
        \\        let slots = Box::from_raw(ptr::slice_from_raw_parts_mut(
        \\            p.cast::<MaybeUninit<u32>>(), 4));
        \\        assert_eq!(slots.len(), 4usize);
        \\        drop(slots);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Cell snapshots Wrapping payloads and infers the counter width" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "wrapping_cell",
        \\use core::cell::Cell;
        \\use core::num::Wrapping;
        \\struct Local { pin_count: Cell<Wrapping<usize>> }
        \\impl Local {
        \\    fn pin(&self) -> usize {
        \\        let count = self.pin_count.get();
        \\        self.pin_count.set(count + Wrapping(1));
        \\        count.0
        \\    }
        \\}
        \\#[test] fn check_counter() {
        \\    let local = Local { pin_count: Cell::new(Wrapping(usize::MAX)) };
        \\    assert_eq!(local.pin(), usize::MAX);
        \\    assert_eq!(local.pin(), 0usize);
        \\    let old = local.pin_count.replace(Wrapping(9));
        \\    assert_eq!(old.0, 1usize);
        \\    assert_eq!(local.pin_count.take().0, 9usize);
        \\    assert_eq!(local.pin_count.get().0, 0usize);
        \\    assert_eq!(core::mem::size_of::<Wrapping<usize>>(), core::mem::size_of::<usize>());
        \\}
        \\#[test] fn check_arithmetic() {
        \\    let high = Wrapping(u8::MAX) + Wrapping(1);
        \\    let low = Wrapping(0u8) - Wrapping(1);
        \\    assert_eq!(high.0, 0u8);
        \\    assert_eq!(low.0, u8::MAX);
        \\    assert_eq!((Wrapping(1) + low).0, 0u8);
        \\    assert_eq!((low >> 9usize).0, 127u8);
        \\    assert_eq!((Wrapping(1u8) << 8usize).0, 1u8);
        \\    assert_eq!((!low).0, 0u8);
        \\    assert_eq!((-low).0, 1u8);
        \\    assert_eq!(((low & Wrapping(15)) ^ Wrapping(3) | Wrapping(16)).0, 28u8);
        \\    assert_eq!((Wrapping(i64::MIN) / Wrapping(-1)).0, i64::MIN);
        \\    assert_eq!((Wrapping(i64::MIN) % Wrapping(-1)).0, 0i64);
        \\    let mut n: std::num::Wrapping<u8> = Wrapping::default();
        \\    n.0 = 128;
        \\    n *= Wrapping(2);
        \\    assert!(n == high);
        \\    n -= Wrapping(1);
        \\    assert!(n > high);
        \\    n += Wrapping(1);
        \\    assert_eq!(n.0, 0u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "UnsafeCell exposes ManuallyDrop storage for dereference, take and drop" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "manual_cell",
        \\use core::cell::UnsafeCell;
        \\use core::mem::ManuallyDrop;
        \\struct BoxStruct { start: usize, end: usize }
        \\impl BoxStruct {
        \\    fn width(&self) -> usize { self.end - self.start }
        \\}
        \\struct Owner { value: UnsafeCell<ManuallyDrop<BoxStruct>> }
        \\#[test] fn check_manual() {
        \\    let owner = Owner {
        \\        value: UnsafeCell::new(ManuallyDrop::new(BoxStruct { start: 2, end: 7 })),
        \\    };
        \\    unsafe {
        \\        let borrow = |p: *mut ManuallyDrop<BoxStruct>| &**p;
        \\        assert_eq!(borrow(owner.value.get()).width(), 5usize);
        \\        let md = &mut *owner.value.get();
        \\        assert_eq!(md.width(), 5usize);
        \\        md.end = 11;
        \\        let borrowed: &BoxStruct = &**md;
        \\        assert_eq!(borrowed.width(), 9usize);
        \\        let taken = ManuallyDrop::take(md);
        \\        assert_eq!(taken.end, 11usize);
        \\        let mut other = ManuallyDrop::new(taken);
        \\        ManuallyDrop::drop(&mut other);
        \\    }
        \\    let m = ManuallyDrop::new(BoxStruct { start: 3, end: 4 });
        \\    assert_eq!(ManuallyDrop::into_inner(m).width(), 1usize);
        \\    assert_eq!(core::mem::size_of::<ManuallyDrop<BoxStruct>>(), core::mem::size_of::<BoxStruct>());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_manual", 1);
}

test "wildcard raw pointer casts infer the pointee for generic From" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pointer_from",
        \\use core::marker::PhantomData;
        \\struct Entry { v: u32 }
        \\struct PtrBox<T> { raw: usize, _m: PhantomData<T> }
        \\impl<T> From<*const T> for PtrBox<T> {
        \\    fn from(p: *const T) -> Self {
        \\        Self::from_usize(p as usize)
        \\    }
        \\}
        \\impl<T> PtrBox<T> {
        \\    fn from_usize(raw: usize) -> Self { Self { raw, _m: PhantomData } }
        \\    fn as_ptr(&self) -> *const T { self.raw as *const T }
        \\}
        \\#[test] fn check_const() {
        \\    let e = Entry { v: 42 };
        \\    let r: &Entry = &e;
        \\    let b = PtrBox::from(r as *const _);
        \\    unsafe { assert_eq!((*b.as_ptr()).v, 42u32); }
        \\}
        \\#[test] fn check_mut() {
        \\    let mut e = Entry { v: 7 };
        \\    let p = (&mut e) as *mut _;
        \\    unsafe { (*p).v += 1; }
        \\    let q = p as *const _;
        \\    unsafe { assert_eq!((*q).v, 8u32); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "borrowed raw pointer methods preserve addresses and compute alignment in elements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ptr_align",
        \\use std::ptr::NonNull;
        \\#[test] fn check_pointer() {
        \\    struct Address { ptr: *const u8 }
        \\    let zero = Address { ptr: 0usize as *const u8 };
        \\    let borrowed = &zero.ptr;
        \\    assert!(borrowed.is_null());
        \\    let bytes = 9usize as *const u8;
        \\    assert_eq!(bytes.align_offset(8), 7usize);
        \\    assert_eq!(bytes.cast::<u32>().align_offset(8), !0usize);
        \\    let words = 12usize as *const u32;
        \\    assert_eq!(words.align_offset(16), 1usize);
        \\    let triples = 1usize as *const [u8; 3];
        \\    assert_eq!(triples.align_offset(8), 5usize);
        \\    let mut value = 3u32;
        \\    let p = NonNull::from(&mut value);
        \\    assert!(p.eq(&p));
        \\    assert_eq!(p.cast::<u8>().as_ptr() as usize, p.as_ptr() as usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "bounded blanket override and generic default method dispatch" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "bound_dispatch",
        \\trait BuildHasher { fn seed(&self) -> u32; fn hash_one(&self, n: u32) -> u32 { self.seed() + n } }
        \\struct State(u32);
        \\impl BuildHasher for State { fn seed(&self) -> u32 { self.0 } }
        \\trait Borrowed { fn borrowed(self) -> u32; }
        \\impl<T: BuildHasher> Borrowed for &T { fn borrowed(self) -> u32 { self.seed() } }
        \\trait Extra { fn extra(&self) -> u32 { 37 } }
        \\impl<I> Extra for I where I: BuildHasher + Sized {}
        \\trait TryInto { fn try_into(self) -> Result<u32, ()>; }
        \\impl<T: BuildHasher> TryInto for T { fn try_into(self) -> Result<u32, ()> { Ok(self.hash_one(3)) } }
        \\fn hash<S: BuildHasher>(s: &S) -> u32 { s.hash_one(5) }
        \\#[test] fn check_bound() {
        \\    let state = State(11);
        \\    assert_eq!(hash(&state), 16);
        \\    assert_eq!(state.extra(), 37);
        \\    assert_eq!(state.borrowed(), 11);
        \\    assert_eq!(state.try_into().unwrap(), 14);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "bound dispatch preserves two bounds instantiated with the same receiver" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "generic_dispatch",
        \\trait Left { type Output; fn value(&self) -> Self::Output; }
        \\trait Right { fn value(&self) -> u32; }
        \\struct Both(u32);
        \\impl Both { fn value(&self) -> u32 { 99 } }
        \\impl Left for Both { type Output = u32; fn value(&self) -> Self::Output { self.0 } }
        \\impl Right for Both { fn value(&self) -> u32 { self.0 + 1 } }
        \\fn read<T: Left<Output=u32>, U>(a: &T, b: &U) -> u32 where U: Right {
        \\    a.value() + b.value() + T::value(a)
        \\}
        \\#[test] fn check_dispatch() {
        \\    let x = Both(4);
        \\    assert_eq!(read(&x, &x), 13);
        \\    assert_eq!(x.value(), 99);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "pointer equality constrains a shadowing cast inside a loop" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pointer_eq",
        \\fn same(ptr: *mut u8, other: *mut u32) -> bool {
        \\    let ptr = ptr.cast();
        \\    loop {
        \\        if other == ptr { return true; }
        \\        return false;
        \\    }
        \\}
        \\#[test] fn check_pointer() {
        \\    let mut x = 7u32;
        \\    let p = &mut x as *mut u32;
        \\    assert!(same(p.cast::<u8>(), p));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
