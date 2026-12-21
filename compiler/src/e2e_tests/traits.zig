const std = @import("std");
const testing = std.testing;
const Io = std.Io;
const build = @import("../cli/build_cmd.zig");
const compileRunAndVerifyMachO = @import("../e2e_tests.zig").compileRunAndVerifyMachO;

test "e2e: blanket Sub inherits Base slots through Arc<dyn Sub>" {
    const src =
        \\use std::sync::Arc;
        \\trait Base {
        \\    fn value(&self) -> u32;
        \\    fn skip<T>(&self, x: T) -> T { x }
        \\    fn sized(&self) -> u32 where Self: Sized { 99 }
        \\    fn doubled(&self) -> u32 { self.value() * 2 }
        \\    fn borrowed<'a>(&'a self) -> u32 { self.value() + 1 }
        \\}
        \\trait Sub: Base + Send + Sync {}
        \\impl<A: Base + Send + Sync> Sub for A {}
        \\struct S1 { n: u32 }
        \\struct S2 { n: u32 }
        \\impl Base for S1 {
        \\    fn value(&self) -> u32 { self.n }
        \\}
        \\impl Base for S2 {
        \\    fn value(&self) -> u32 { self.n + 10 }
        \\    fn doubled(&self) -> u32 { self.n * 3 }
        \\}
        \\trait Forward { fn forwarded(&self) -> u32; }
        \\impl Forward for Arc<dyn Sub> {
        \\    fn forwarded(&self) -> u32 { (**self).value() + 100 }
        \\}
        \\fn make(first: bool) -> (Arc<dyn Sub>, u32) {
        \\    if first { return (Arc::new(S1 { n: 3 }), 7); }
        \\    (Arc::new(S2 { n: 5 }), 9)
        \\}
        \\fn via_ref(arc: &Arc<dyn Sub>) -> u32 { (**arc).doubled() }
        \\pub fn main() -> u64 {
        \\    let (a, x) = make(true);
        \\    let (b, y) = make(false);
        \\    if x != 7 || y != 9 { return 1; }
        \\    if via_ref(&a) != 6 || via_ref(&b) != 15 { return 2; }
        \\    if a.borrowed() != 4 || b.borrowed() != 16 { return 3; }
        \\    if a.forwarded() != 103 || b.forwarded() != 115 { return 4; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "dyn_sub", src, "/tmp/blaze_e2e_dyn_sub", 42);
}

test "e2e: from_fn returns Some early and resets captures for each flat_map item" {
    const src =
        \\use std::iter::from_fn;
        \\pub fn main() -> u64 {
        \\    let mut n = 0u64;
        \\    let all: Vec<u64> = core::iter::from_fn(move || {
        \\        if n < 3 { n += 1; return Some(n); }
        \\        None
        \\    }).collect();
        \\    if all.len() != 3 || all[0] != 1 || all[1] != 2 || all[2] != 3 { return 1; }
        \\    let mut calls = 0u64;
        \\    let first: Vec<u64> = from_fn(|| {
        \\        calls += 1;
        \\        if calls <= 3 { return Some(calls); }
        \\        None
        \\    }).take(2).collect();
        \\    if calls != 2 || first.len() != 2 || first[0] != 1 || first[1] != 2 { return 2; }
        \\    let flat: Vec<u64> = vec![2u64, 0, 1].into_iter().flat_map(move |x| {
        \\        let mut i = 0u64;
        \\        core::iter::from_fn(move || {
        \\            if i < x { i += 1; return Some(i); }
        \\            None
        \\        })
        \\    }).collect();
        \\    if flat.len() != 3 || flat[0] != 1 || flat[1] != 2 || flat[2] != 1 { return 3; }
        \\    let empty: Vec<u64> = std::iter::empty().collect();
        \\    if empty.len() != 0 || core::iter::empty::<u64>().next().is_some() { return 4; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "from_fn_iter", src, "/tmp/blaze_e2e_from_fn_iter", 42);
}

test "e2e: blanket iterator extension stores a slice cursor and zips projected items" {
    const src =
        \\struct WithId<I> { it: I, next_id: usize }
        \\impl<I: Iterator + ExactSizeIterator> WithId<I> {
        \\    fn new(it: I) -> Self {
        \\        let _n = it.len();
        \\        Self { it, next_id: 0 }
        \\    }
        \\}
        \\impl<I: Iterator + ExactSizeIterator> Iterator for WithId<I> {
        \\    type Item = (usize, I::Item);
        \\    fn next(&mut self) -> Option<(usize, I::Item)> {
        \\        match self.it.next() {
        \\            Some(item) => {
        \\                let id = self.next_id;
        \\                self.next_id += 1;
        \\                Some((id, item))
        \\            }
        \\            None => None,
        \\        }
        \\    }
        \\}
        \\trait IterExt: Iterator {
        \\    fn with_ids(self) -> WithId<Self> where Self: Sized + ExactSizeIterator {
        \\        WithId::new(self)
        \\    }
        \\}
        \\impl<I: Iterator> IterExt for I {}
        \\pub fn main() -> u64 {
        \\    let slice: &[u32] = &[7, 11];
        \\    let other: &[u64] = &[13, 17];
        \\    let mut ids = slice.iter().with_ids();
        \\    if ids.it.len() != 2 { return 1; }
        \\    match ids.next() {
        \\        Some((id, x)) => if id != 0 || *x != 7 { return 2; },
        \\        None => return 3,
        \\    }
        \\    if ids.it.len() != 1 { return 4; }
        \\    let (mut a, mut b) = (vec![], vec![]);
        \\    a.push((9usize, 23u32));
        \\    b.push(29u64);
        \\    for ((id, x), y) in slice.iter().with_ids().zip(other.iter()) {
        \\        a.push((id, *x));
        \\        b.push(*y);
        \\    }
        \\    if a.len() != 3 || b.len() != 3 { return 5; }
        \\    if a[2].0 != 1 || a[2].1 != 11 || b[1] != 13 || b[2] != 17 { return 6; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "iter_ext", src, "/tmp/blaze_e2e_iter_ext", 42);
}

test "e2e: Index and IndexMut with a newtype on Vec, boxed slices and a user type" {
    const src =
        \\struct Id(u32);
        \\impl Id {
        \\    fn as_usize(&self) -> usize { self.0 as usize }
        \\}
        \\impl<T> core::ops::Index<Id> for [T] {
        \\    type Output = T;
        \\    fn index(&self, id: Id) -> &Self::Output { &self[id.as_usize()] }
        \\}
        \\impl<T> core::ops::IndexMut<Id> for [T] {
        \\    fn index_mut(&mut self, id: Id) -> &mut Self::Output { &mut self[id.as_usize()] }
        \\}
        \\// Skip the header so falling through to slice or integer indexing is observable.
        \\impl<T> core::ops::Index<Id> for Vec<T> {
        \\    type Output = T;
        \\    fn index(&self, id: Id) -> &Self::Output { &self[id.as_usize() + 1] }
        \\}
        \\impl<T> core::ops::IndexMut<Id> for Vec<T> {
        \\    fn index_mut(&mut self, id: Id) -> &mut Self::Output { &mut self[id.as_usize() + 1] }
        \\}
        \\struct Last(u32);
        \\impl<T> core::ops::Index<Last> for [T] {
        \\    type Output = T;
        \\    fn index(&self, id: Last) -> &T { &self[self.len() - 1 - id.0 as usize] }
        \\}
        \\struct Table { values: [u32; 2] }
        \\impl core::ops::Index<Id> for Table {
        \\    type Output = u32;
        \\    fn index(&self, id: Id) -> &u32 { &self.values[1 - id.as_usize()] }
        \\}
        \\pub fn main() -> u64 {
        \\    let mut v: Vec<usize> = vec![7usize, 11, 13];
        \\    if v[Id(1)] != 13 { return 1; }
        \\    v[Id(1)] = 99;
        \\    if v[2] != 99 || v[1] != 11 { return 2; }
        \\    if v[Last(0)] != 99 { return 6; }
        \\    let flags: Vec<bool> = vec![true, false];
        \\    let mut boxed_slice: Box<[bool]> = flags.into_boxed_slice();
        \\    if !boxed_slice[Id(0)] { return 3; }
        \\    boxed_slice[Id(1)] = true;
        \\    if !boxed_slice[1] { return 4; }
        \\    let table = Table { values: [3, 42] };
        \\    let value = &table[Id(0)];
        \\    if *value != 42 || table[Id(1)] != 3 { return 5; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "index_id", src, "/tmp/blaze_e2e_index_id", 42);
}

test "e2e: inline and where Into bounds select generic From for borrowed inputs" {
    const src =
        \\struct Input<'h>(&'h [u8]);
        \\impl<'h> Input<'h> {
        \\    fn new<B: ?Sized + AsRef<[u8]>>(b: &'h B) -> Input<'h> { Input(b.as_ref()) }
        \\    fn earliest(self, _yes: bool) -> Input<'h> { self }
        \\    fn len(&self) -> usize { self.0.len() }
        \\}
        \\impl<'h, H: ?Sized + AsRef<[u8]>> From<&'h H> for Input<'h> {
        \\    fn from(h: &'h H) -> Input<'h> { Input::new(h) }
        \\}
        \\fn measure<'h, I: Into<Input<'h>>>(input: I) -> usize {
        \\    let input = input.into().earliest(true);
        \\    input.len()
        \\}
        \\fn measure_where<'h, I>(input: I) -> usize where I: Into<Input<'h>> {
        \\    let input = input.into();
        \\    input.len()
        \\}
        \\pub fn main() -> u64 {
        \\    let bytes = b"hello".as_slice();
        \\    if Input::from(bytes).len() != 5 { return 1; }
        \\    if measure(bytes) != 5 { return 2; }
        \\    if measure("world!") != 6 { return 3; }
        \\    if measure_where(&vec![1u8, 2, 3]) != 3 { return 4; }
        \\    if measure_where(Input(b"ab")) != 2 { return 5; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "into_bound", src, "/tmp/blaze_e2e_into_bound", 42);
}

test "e2e: reference blanket methods dispatch through builtin and nominal bounds" {
    const src =
        \\use std::os::unix::io::AsRawFd;
        \\trait AsDesc { fn desc(&self) -> i32; }
        \\impl<T> AsDesc for &T where T: std::os::unix::io::AsRawFd {
        \\    fn desc(&self) -> i32 { self.as_raw_fd() }
        \\}
        \\fn get_desc<T: AsDesc>(x: T) -> i32 { x.desc() }
        \\struct Number(i32);
        \\trait Marker { fn value(&self) -> i32; }
        \\impl Marker for Number { fn value(&self) -> i32 { self.0 } }
        \\trait Custom { fn custom(&self) -> i32; }
        \\impl<T> Custom for &T where T: Marker {
        \\    fn custom(&self) -> i32 { self.value() }
        \\}
        \\fn get_custom<T: Custom>(x: T) -> i32 { x.custom() }
        \\pub fn main() -> u64 {
        \\    if get_desc(&std::io::stdout()) != 1 { return 1; }
        \\    if get_desc(&std::io::stderr()) != 2 { return 2; }
        \\    if get_custom(&Number(37)) != 37 { return 3; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "ref_blanket", src, "/tmp/blaze_e2e_ref_blanket", 42);
}

test "e2e: infer generic closure outputs from impl Trait, where and inline bounds" {
    const src =
        \\struct CellWrap<T>(core::cell::UnsafeCell<T>);
        \\impl<T> CellWrap<T> {
        \\    fn with<R>(&self, f: impl FnOnce(*const T) -> R) -> R { f(self.0.get()) }
        \\    fn with_mut<R>(&self, f: impl FnOnce(*mut T) -> R) -> R { f(self.0.get()) }
        \\}
        \\struct Bag { val: u64 }
        \\impl Bag {
        \\    fn bump(&mut self) -> u64 { self.val += 1; self.val }
        \\}
        \\fn inspect<F, R>(bag: &Bag, mut f: F) -> R where F: FnMut(&Bag) -> R { f(bag) }
        \\fn produce<R, F: FnOnce() -> R>(f: F) -> R { f() }
        \\fn combine<R, F: Fn(&Bag, u64) -> R>(bag: &Bag, f: F) -> R { f(bag, 1) }
        \\pub fn main() -> u64 {
        \\    let wrap = CellWrap(core::cell::UnsafeCell::new(Bag { val: 40 }));
        \\    let bag = wrap.with_mut(|b| unsafe { &mut *b });
        \\    if bag.bump() != 41 { return 1; }
        \\    let inspected = inspect(bag, |b| b.val);
        \\    if inspected != 41 { return 2; }
        \\    let combined = combine(bag, |b, n| b.val + n);
        \\    let produced = produce(|| 41u64);
        \\    if produced != 41 { return 4; }
        \\    let observed = wrap.with(|b| unsafe { (&*b).val });
        \\    if observed != 41 { return 3; }
        \\    combined
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "closure_outputs", src, "/tmp/blaze_e2e_closure_outputs", 42);
}

test "e2e: generic function pointers combine explicit const arguments and signature inference" {
    const src =
        \\fn identity<T>(x: T) -> T { x }
        \\fn count<T, const N: usize>(_x: T) -> usize { N }
        \\pub fn main() -> u64 {
        \\    let id: fn(u64) -> u64 = identity;
        \\    let n = count::<u64, 42>;
        \\    id(n(0) as u64)
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "generic_fn_ptr", src, "/tmp/blaze_e2e_generic_fn_ptr", 42);
}

test "e2e: Deferred invokes inline and boxed closures through specialized function pointers" {
    const src =
        \\use core::mem::{MaybeUninit, size_of};
        \\use core::ptr;
        \\struct Deferred {
        \\    call: unsafe fn(*mut u8),
        \\    data: MaybeUninit<[usize; 3]>,
        \\}
        \\unsafe fn call<F: FnOnce()>(raw: *mut u8) {
        \\    let f: F = ptr::read(raw.cast::<F>());
        \\    f();
        \\}
        \\impl Deferred {
        \\    unsafe fn boxed<F: FnOnce()>(raw: *mut u8) {
        \\        let b: Box<F> = ptr::read(raw.cast::<Box<F>>());
        \\        (*b)();
        \\    }
        \\    fn new<F: FnOnce()>(f: F) -> Deferred {
        \\        let mut data: MaybeUninit<[usize; 3]> = MaybeUninit::uninit();
        \\        if size_of::<F>() <= size_of::<[usize; 3]>() {
        \\            unsafe { ptr::write(data.as_mut_ptr().cast::<F>(), f); }
        \\            Deferred { call: call::<F>, data }
        \\        } else {
        \\            unsafe { ptr::write(data.as_mut_ptr().cast::<Box<F>>(), Box::new(f)); }
        \\            Deferred { call: Deferred::boxed::<F>, data }
        \\        }
        \\    }
        \\    fn call(mut self) {
        \\        unsafe { (self.call)(self.data.as_mut_ptr().cast::<u8>()); }
        \\    }
        \\}
        \\pub fn main() -> u64 {
        \\    Deferred::new(|| {}).call();
        \\    let value = core::cell::Cell::new(0u64);
        \\    let dst = &value;
        \\    Deferred::new(move || { dst.set(2); }).call();
        \\    if value.get() != 2 { return 1; }
        \\    let words = [11u64, 13u64, 7u64, 9u64];
        \\    Deferred::new(move || {
        \\        dst.set(dst.get() + words[0] + words[1] + words[2] + words[3]);
        \\    }).call();
        \\    value.get()
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "deferred", src, "/tmp/blaze_e2e_deferred", 42);
}

test "e2e: dispatch pointer trait methods with distinct const and mut owners" {
    const src =
        \\trait PtrExt: Sized {
        \\    fn distance(self, origin: Self) -> usize;
        \\    fn as_usize(self) -> usize;
        \\}
        \\impl<T> PtrExt for *const T {
        \\    fn distance(self, origin: Self) -> usize {
        \\        unsafe { self.offset_from(origin) as usize }
        \\    }
        \\    fn as_usize(self) -> usize { self as usize }
        \\}
        \\impl<T> PtrExt for *mut T {
        \\    fn distance(self, origin: Self) -> usize {
        \\        (self.as_usize() - origin.as_usize()) / core::mem::size_of::<T>()
        \\    }
        \\    fn as_usize(self) -> usize { self as usize }
        \\}
        \\pub fn main() -> u64 {
        \\    let mut words = [0u32; 8];
        \\    let p = words.as_mut_ptr();
        \\    let q = p as *const u32;
        \\    unsafe {
        \\        if p.add(3).as_usize() - q.as_usize() != 12 { return 1; }
        \\        if p.add(5).distance(p) != 5 { return 2; }
        \\        if q.add(7).distance(q) != 7 { return 3; }
        \\    }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "ptr_ext", src, "/tmp/blaze_e2e_ptr_ext", 42);
}

test "live patches native derives execute in JIT and signed Mach-O" {
    const src =
        \\#[derive(Debug, Clone, PartialEq, Default, Hash)]
        \\struct Point { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let mut p = Point::default();
        \\    p.x = 42;
        \\    let q = p.clone();
        \\    if p == q { q.x + q.y } else { 1 }
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "derive_point", src, "/tmp/blaze_e2e_derive_point", 42);
}

test "live patches serde opt-out preserves independent Error expansion" {
    const cli = @import("../cli/check_cmd.zig");
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const path = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(path);
    const file = try std.fs.path.join(a, &.{ path, "main.rs" });
    defer a.free(file);
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\#[derive(Serialize, Deserialize)]
        \\struct Wire { value: u32 }
        \\#[derive(Error)]
        \\enum Fault { #[error("bad")] Bad }
        \\fn main() -> u64 { 42 }
    });
    for ([_][]const u8{ "", "--disable-patch=serde_derive", "--no-patches" }, 0..) |flag, n| {
        var opts = try cli.PatchOptions.init(.empty);
        var i: usize = 0;
        if (n != 0) try testing.expect(try opts.consume(&.{flag}, &i));
        var ws = try cli.loadPatched(.{ .path = file }, a, io, .{}, opts.policy(), null);
        defer ws.deinit(a);
        const src = ws.files.items(.src)[0];
        try testing.expectEqual(n == 0, std.mem.find(u8, src, "impl ::serde::Serialize for Wire") != null);
        try testing.expectEqual(n == 0, std.mem.find(u8, src, "::serde::Deserialize<") != null);
        try testing.expectEqual(n != 2, std.mem.find(u8, src, "::core::error::Error for Fault") != null);
        try testing.expectEqual(0, ws.totalParseErrors());
        try testing.expectEqual(0, ws.totalInvalidTokens());
    }
}

test "live patches fused release matches separate release after inlining" {
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\#[derive(Debug, Clone, PartialEq, Default, Hash)]
        \\struct Point { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let p = Point { x: 42, y: 0 };
        \\    let q = p.clone();
        \\    if p == q { q.x } else { 1 }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(io, "main.rs", a);
    defer a.free(root);
    const out = try std.fs.path.join(a, &.{ std.fs.path.dirname(root).?, "point" });
    defer a.free(out);
    var sink = Io.Writer.Allocating.init(a);
    defer sink.deinit();
    var opts: build.BuildOptions = .{ .silent = true, .release = true, .target = .{ .positional = root }, .out = out, .stats = false };
    try testing.expectEqual(0, try build.emitBuild(a, io, &sink.writer, opts));
    const fused = try tmp.dir.readFileAlloc(io, "point", a, .limited(1024 * 1024));
    defer a.free(fused);
    opts.load.jobs = 1;
    try testing.expectEqual(0, try build.emitBuild(a, io, &sink.writer, opts));
    const separate = try tmp.dir.readFileAlloc(io, "point", a, .limited(1024 * 1024));
    defer a.free(separate);
    try testing.expectEqualSlices(u8, separate, fused);
}
