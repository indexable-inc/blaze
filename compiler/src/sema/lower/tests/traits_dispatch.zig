const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "Arc unsizing uses only the declared trait's receiver slots" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\use alloc::sync::Arc;
        \\mod other { pub trait Strategy { fn should_run() -> bool; fn score(&self) -> usize; } }
        \\trait Strategy { fn score(&self) -> usize; }
        \\struct First { n: usize }
        \\struct Second { n: usize }
        \\impl Strategy for First { fn score(&self) -> usize { self.n } }
        \\impl Strategy for Second { fn score(&self) -> usize { self.n + 1 } }
        \\impl other::Strategy for First {
        \\    fn should_run() -> bool { true }
        \\    fn score(&self) -> usize { 99 }
        \\}
        \\fn choose(first: bool) -> Arc<dyn Strategy> {
        \\    if first { return Arc::new(First { n: 3 }); }
        \\    Arc::new(Second { n: 4 })
        \\}
        \\#[test] fn check_slots() {
        \\    assert_eq!(choose(true).score(), 3usize);
        \\    assert_eq!(choose(false).score(), 5usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_slots", 1);
}

test "inherent calls use the declaring type and forward concrete iterators" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\struct Reader { start: usize }
        \\use std::ffi::OsString;
        \\fn drain(input: impl Iterator<Item = OsString>) -> usize { input.count() }
        \\fn remaining<I>(input: I) -> usize
        \\where I: IntoIterator, I::Item: Into<OsString> {
        \\    drain(input.into_iter().map(Into::into))
        \\}
        \\impl Reader {
        \\    fn new() -> Reader { Reader { start: 2 } }
        \\    fn read<I, O>(&self, input: I, out: &mut usize) -> usize
        \\    where I: IntoIterator<Item = O>, O: Into<std::ffi::OsString> {
        \\        *out = remaining(input);
        \\        self.start
        \\    }
        \\}
        \\mod other {
        \\    pub struct Reader { byte: u8 }
        \\    impl Reader {
        \\        pub fn new(byte: u8) -> Reader { Reader { byte } }
        \\        pub fn read(&self, text: &str) -> usize { assert_eq!(self.byte, 3u8); text.len() }
        \\    }
        \\}
        \\#[test] fn check_dispatch() {
        \\    let r = Reader::new();
        \\    let mut n = 99usize;
        \\    assert_eq!(r.read(std::env::args_os().skip(1), &mut n), 2usize);
        \\    assert_eq!(n, 0usize);
        \\    let args: Vec<std::ffi::OsString> = Vec::new();
        \\    assert_eq!(r.read(args.into_iter(), &mut n), 2usize);
        \\    assert_eq!(other::Reader::new(3u8).read("abc"), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "projected and module-qualified functions share callback and direct dispatch" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "projection",
        \\use std::io;
        \\trait Convert: Sized {
        \\    fn code(n: i32) -> Self;
        \\    fn message<T: std::fmt::Display>(value: T) -> Self { Self::code(42) }
        \\}
        \\impl Convert for io::Error {
        \\    fn code(n: i32) -> Self { io::Error::from_raw_os_error(n) }
        \\}
        \\trait Source { type Failure: Convert; }
        \\struct Input;
        \\impl Source for Input { type Failure = io::Error; }
        \\fn convert<S: Source>(_: S, r: Result<u8, i32>) -> Result<u8, S::Failure> {
        \\    r.map_err(S::Failure::code)
        \\}
        \\fn direct<S: Source>(_: S) -> S::Failure { <S as Source>::Failure::code(13) }
        \\#[test] fn check_projection() {
        \\    assert_eq!(convert(Input, Err(7)).unwrap_err().raw_os_error().unwrap(), 7);
        \\    assert_eq!(direct(Input).raw_os_error().unwrap(), 13);
        \\    let r: Result<u8, &str> = Err("bad");
        \\    assert_eq!(r.map_err(io::Error::message).unwrap_err().raw_os_error().unwrap(), 42);
        \\    assert_eq!(io::Error::message(5u64).raw_os_error().unwrap(), 42);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic borrowed Encode dispatch selects str, primitive and owned String impls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait Encode { fn encode(&self) -> usize; }
        \\impl Encode for str { fn encode(&self) -> usize { self.len() } }
        \\macro_rules! numeric {
        \\    ($ty:ident) => { impl Encode for $ty { fn encode(&self) -> usize { *self as usize } } }
        \\}
        \\numeric!(u64);
        \\impl Encode for String { fn encode(&self) -> usize { self.len() + 10 } }
        \\fn run<T: Encode>(v: &T) -> usize { v.encode() }
        \\fn run_text<T: Encode + ?Sized>(v: &T) -> usize { v.encode() }
        \\#[test] fn check_encode() {
        \\    assert_eq!(run_text("summary"), 7usize);
        \\    assert_eq!((&"abc").encode(), 3usize);
        \\    let n = 42u64;
        \\    assert_eq!(run(&n), 42usize);
        \\    assert_eq!(n.encode(), 42usize);
        \\    let s = String::from("abc");
        \\    assert_eq!(run(&s), 13usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic-gated function accepts a static trait reference from a concrete const" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait Log { fn level(&self) -> usize; }
        \\struct Logger(());
        \\struct NopLogger;
        \\impl Log for Logger { fn level(&self) -> usize { 7 } }
        \\impl Log for NopLogger { fn level(&self) -> usize { 0 } }
        \\const LOGGER: &'static Logger = &Logger(());
        \\static mut DEFAULT: &'static dyn Log = &NopLogger;
        \\#[cfg(target_has_atomic = "ptr")]
        \\fn level(log: &'static dyn Log) -> usize { log.level() }
        \\#[test] fn check_logger() {
        \\    assert!(cfg!(target_has_atomic = "ptr"));
        \\    assert_eq!(level(LOGGER), 7usize);
        \\    let default_log = unsafe { DEFAULT };
        \\    assert_eq!(level(default_log), 0usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "const trait reference slice preserves each vtable through iteration" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\mod scores {
        \\    pub trait Score { fn value(&self) -> usize { 3 } }
        \\    pub const ITEMS: &[&dyn Score] = &[&First, &Second, &First];
        \\    struct First;
        \\    struct Second;
        \\    impl Score for First {}
        \\    impl Score for Second { fn value(&self) -> usize { 7 } }
        \\}
        \\#[test] fn check_items() {
        \\    let mut n = 0usize;
        \\    for &item in scores::ITEMS.iter() { n = n * 10 + item.value(); }
        \\    assert_eq!(n, 373usize);
        \\    for item in scores::ITEMS.iter().copied() { n += item.value(); }
        \\    assert_eq!(n, 386usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "qualified constants and statics use the declaring module" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "qualified",
        \\const N: usize = 1;
        \\mod outer {
        \\    pub const N: usize = 2;
        \\    static TEXT: &'static str = "parent\n";
        \\    pub mod inner {
        \\        const N: usize = 3;
        \\        pub fn check() {
        \\            assert_eq!(super::TEXT.trim_end(), "parent");
        \\            assert_eq!(crate::outer::N, 2);
        \\            assert_eq!(super::super::N, 1);
        \\            assert_eq!(self::N, 3);
        \\            assert_eq!(super::inner::N, 3);
        \\        }
        \\    }
        \\}
        \\#[test] fn check_paths() { outer::inner::check(); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Box defaults initialize independent large pointees through the inner Default impl" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "boxed_defaults",
        \\struct LargeStruct { head: u64, bytes: [u8; 4096], tail: u64 }
        \\impl Default for LargeStruct {
        \\    fn default() -> Self {
        \\        Self { head: 17, bytes: [42; 4096], tail: 93 }
        \\    }
        \\}
        \\#[test] fn check_box_defaults() {
        \\    let mut explicit = Box::<LargeStruct>::default();
        \\    let inferred: Box<LargeStruct> = Default::default();
        \\    let bare: Box<LargeStruct> = Box::default();
        \\    let nested = Box::<LargeStruct>::new(Default::default());
        \\    assert_eq!(bare.tail, 93u64);
        \\    assert_eq!(nested.head, 17u64);
        \\    let constructed = Box::new(LargeStruct::default());
        \\    assert_eq!(explicit.head, 17u64);
        \\    assert_eq!(explicit.bytes[4095], 42u8);
        \\    assert_eq!(explicit.tail, 93u64);
        \\    explicit.tail = 7;
        \\    assert_eq!(inferred.head, 17u64);
        \\    assert_eq!(inferred.tail, 93u64);
        \\    assert_eq!(constructed.tail, 93u64);
        \\    assert_eq!(explicit.tail, 7u64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_box_defaults", 1);
}

test "scoped recursive defaults, shared static initialization and argv extension" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "flags",
        \\mod markers { pub struct Format; }
        \\#[derive(Default)] struct Format { bytes: Vec<u8>, path: std::path::PathBuf }
        \\#[derive(Default)] enum Choice { First, #[default] Second }
        \\enum Mode { Off, On }
        \\impl Default for Mode { fn default() -> Self { Mode::On } }
        \\#[derive(Default)] struct Flags {
        \\    format: Format, choice: Choice, mode: Mode, special: Option<u8>,
        \\    quiet: bool, count: usize, text: String, keys: std::collections::BTreeSet<u8>,
        \\}
        \\fn shared(n: usize) -> &'static usize {
        \\    use std::sync::OnceLock;
        \\    static VALUE: OnceLock<usize> = OnceLock::new();
        \\    VALUE.get_or_init(|| n)
        \\}
        \\#[test] fn check_flags() {
        \\    let mut flags = Flags::default();
        \\    assert!(!flags.quiet);
        \\    assert_eq!(flags.count, 0);
        \\    assert!(flags.format.bytes.is_empty());
        \\    assert!(flags.special.take().is_none());
        \\    assert!(matches!(flags.choice, Choice::Second));
        \\    assert!(matches!(flags.mode, Mode::On));
        \\    let format: Format = Default::default();
        \\    assert!(format.bytes.is_empty());
        \\    assert_eq!(*shared(7), 7);
        \\    assert_eq!(*shared(9), 7);
        \\    static OTHER: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        \\    assert!(OTHER.get().is_none());
        \\    assert!(OTHER.set(3).is_ok());
        \\    assert_eq!(OTHER.set(4).unwrap_err(), 4);
        \\    assert_eq!(*OTHER.get().unwrap(), 3);
        \\    let mut args: Vec<std::ffi::OsString> = Vec::new();
        \\    args.extend(std::env::args_os().skip(1));
        \\    assert!(args.is_empty());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "module-qualified UFCS selects the named impl and its generic default" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "qualified_ufcs",
        \\mod codec { pub mod ser {
        \\    pub trait Map {
        \\        fn bump(&mut self);
        \\        fn entry<K, V>(&mut self, _key: K, value: V) -> V { self.bump(); value }
        \\        fn end(self) -> usize;
        \\    }
        \\    pub trait Record { fn end(self) -> usize; }
        \\} }
        \\struct Map { count: usize }
        \\impl codec::ser::Record for Map { fn end(self) -> usize { 99 } }
        \\impl codec::ser::Map for Map {
        \\    fn bump(&mut self) { self.count += 1; }
        \\    fn end(self) -> usize { self.count }
        \\}
        \\#[test] fn check_qualified() {
        \\    let mut map = Map { count: 0 };
        \\    assert_eq!(codec::ser::Map::entry(&mut map, true, 42usize), 42usize);
        \\    assert_eq!(codec::ser::Map::end(map), 1usize);
        \\    assert_eq!(codec::ser::Record::end(Map { count: 0 }), 99usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "default formatter and inferred Self bind through a mutable reference impl" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "serializer_defaults",
        \\trait Formatter { fn write_null<W>(&mut self, writer: &mut W) -> usize; }
        \\struct DefaultFmt;
        \\impl Formatter for DefaultFmt {
        \\    fn write_null<W>(&mut self, writer: &mut W) -> usize { 42 }
        \\}
        \\struct Serializer<W, F = DefaultFmt> { writer: W, formatter: F }
        \\impl<W> Serializer<W> {
        \\    fn new(w: W) -> Self { Serializer::with_formatter(w, DefaultFmt) }
        \\}
        \\impl<W, F> Serializer<W, F> {
        \\    fn with_formatter(writer: W, formatter: F) -> Self { Serializer { writer, formatter } }
        \\}
        \\trait Ser { fn serialize_unit(self) -> usize; }
        \\impl<'a, W, F> Ser for &'a mut Serializer<W, F> where F: Formatter {
        \\    fn serialize_unit(self) -> usize { self.formatter.write_null(&mut self.writer) }
        \\}
        \\fn serialize<S: Ser>(s: S) -> usize { s.serialize_unit() }
        \\#[test] fn check_default_formatter() {
        \\    let mut ser = Serializer::new(7usize);
        \\    assert_eq!(serialize(&mut ser), 42usize);
        \\    assert_eq!(ser.writer, 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "blanket Pointable members specialize to the concrete Owned argument" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pointable",
        \\trait Pointable {
        \\    type Init;
        \\    const ALIGN: usize;
        \\    fn init(x: Self::Init) -> Self;
        \\    fn deref(x: &Self) -> &Self;
        \\    fn alignment_of(&self) -> usize;
        \\}
        \\impl<U> Pointable for U {
        \\    type Init = U;
        \\    const ALIGN: usize = core::mem::align_of::<U>();
        \\    fn init(x: Self::Init) -> Self { x }
        \\    fn deref(x: &Self) -> &Self { x }
        \\    fn alignment_of(&self) -> usize { Self::ALIGN }
        \\}
        \\struct Owned<T> { value: T }
        \\impl<T: Pointable> Owned<T> {
        \\    fn init(x: T::Init) -> Owned<T> { Owned { value: T::init(x) } }
        \\    fn deref(&self) -> &T { T::deref(&self.value) }
        \\    fn alignment(&self) -> usize { T::ALIGN }
        \\}
        \\struct Task { id: u32 }
        \\#[test] fn check_pointable() {
        \\    let task = Owned::<Task>::init(Task { id: 42u32 });
        \\    assert_eq!(task.deref().id, 42u32);
        \\    assert_eq!(task.alignment(), 4usize);
        \\    assert_eq!(task.value.alignment_of(), 4usize);
        \\    let byte = Owned::<u8>::init(7u8);
        \\    assert_eq!(<u8 as Pointable>::init(9u8), 9u8);
        \\    assert_eq!(*byte.deref(), 7u8);
        \\    assert_eq!(byte.alignment(), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "alias impls share a nominal owner and retain concrete Self" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_impl",
        \\struct Wrap<T> { data: T }
        \\type OwnedWrap = Wrap<Vec<u32>>;
        \\impl<T> Wrap<T> {
        \\    fn generic_id(&self) -> usize { 1 }
        \\}
        \\impl OwnedWrap {
        \\    fn initial(x: u32) -> OwnedWrap { Self { data: vec![x] } }
        \\    fn push_one(&mut self, y: u32) { self.data.push(y); }
        \\}
        \\trait Count { fn count_items(&self) -> usize; }
        \\impl Count for OwnedWrap {
        \\    fn count_items(&self) -> usize { self.data.len() }
        \\}
        \\#[test] fn check_base() {
        \\    let mut w = Wrap::initial(10);
        \\    w.push_one(30);
        \\    assert_eq!(w.data[0], 10u32);
        \\    assert_eq!(w.data[1], 30u32);
        \\    assert_eq!(w.generic_id(), 1usize);
        \\}
        \\#[test] fn check_alias() {
        \\    let w = OwnedWrap::initial(20);
        \\    assert_eq!(w.data[0], 20u32);
        \\}
        \\#[test] fn check_trait() {
        \\    let w: Wrap<Vec<u32>> = Wrap { data: vec![1u32, 2u32] };
        \\    assert_eq!(w.count_items(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "reexported alias chain resolves impl in the declaring module" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_chain",
        \\mod model {
        \\    pub struct Item<T> { pub value: T }
        \\    pub type Number = Item<u32>;
        \\    pub type Nested = Number;
        \\}
        \\pub use model::Nested as Local;
        \\impl Local {
        \\    fn create(value: u32) -> Self { Self { value } }
        \\}
        \\#[test] fn check_chain() {
        \\    let item = model::Item::create(42);
        \\    assert_eq!(item.value, 42u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "same-name alias methods dispatch by concrete receiver" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_dispatch",
        \\struct Wrap<T> { data: T }
        \\type Small = Wrap<u8>;
        \\type Large = Wrap<u32>;
        \\impl Small { fn width(&self) -> usize { 1 } }
        \\impl Large { fn width(&self) -> usize { 4 } }
        \\trait Width { fn bytes(&self) -> usize; }
        \\impl Width for Small { fn bytes(&self) -> usize { 1 } }
        \\impl Width for Large { fn bytes(&self) -> usize { 4 } }
        \\#[test] fn check_width() {
        \\    let small: Wrap<u8> = Wrap { data: 1u8 };
        \\    let large: Wrap<u32> = Wrap { data: 1u32 };
        \\    assert_eq!(small.width(), 1usize);
        \\    assert_eq!(large.width(), 4usize);
        \\    assert_eq!(small.bytes(), 1usize);
        \\    assert_eq!(large.bytes(), 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "associated calls distinguish trait functions from inherent receivers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "associated_calls",
        \\struct Node { v: u32 }
        \\impl Node {
        \\    fn finalize(&self) -> u32 { self.v }
        \\    fn read(&self) -> u32 { self.v }
        \\}
        \\trait Elem {
        \\    fn pick(entry: &u32) -> u32;
        \\    fn finalize(x: &u32, y: u32) -> u32;
        \\    fn element_of(entry: &u32) -> u32;
        \\    fn read(entry: &u32) -> u32;
        \\}
        \\impl Elem for Node {
        \\    fn pick(entry: &u32) -> u32 { *entry }
        \\    fn finalize(x: &u32, y: u32) -> u32 { *x + y }
        \\    fn element_of(entry: &u32) -> u32 { *entry }
        \\    fn read(entry: &u32) -> u32 { Self::element_of(entry) }
        \\}
        \\trait Other { fn pick(entry: &u32) -> u32; }
        \\impl Other for Node { fn pick(entry: &u32) -> u32 { *entry + 1 } }
        \\struct Runner<C> { node: C }
        \\impl<C: Other> Runner<C> {
        \\    fn invoke(&self, entry: &u32) -> u32 { C::pick(entry) }
        \\}
        \\fn run<C: Elem>(x: &u32, y: u32) -> u32 { C::finalize(x, y) }
        \\#[test] fn check_generic() {
        \\    assert_eq!(run::<Node>(&10, 32), 42u32);
        \\    let runner = Runner { node: Node { v: 17 } };
        \\    assert_eq!(runner.invoke(&10), 11u32);
        \\}
        \\#[test] fn check_receiver() {
        \\    let node = Node { v: 17 };
        \\    assert_eq!(node.finalize(), 17u32);
        \\    assert_eq!(Node::finalize(&node), 17u32);
        \\}
        \\#[test] fn check_concrete() {
        \\    let entry = 10u32;
        \\    assert_eq!(Node::finalize(&entry, 32), 42u32);
        \\    assert_eq!(Node::read(&entry), 10u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "AddAssign dispatches by-ref vs by-value rhs without self-recursion" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\use std::ops::AddAssign;
        \\struct Tally { total: usize, count: usize }
        \\impl AddAssign for Tally {
        \\    fn add_assign(&mut self, rhs: Tally) {
        \\        *self += &rhs;
        \\    }
        \\}
        \\impl<'a> AddAssign<&'a Tally> for Tally {
        \\    fn add_assign(&mut self, rhs: &'a Tally) {
        \\        self.total += rhs.total;
        \\        self.count += rhs.count;
        \\    }
        \\}
        \\#[test] fn check_add_assign() {
        \\    let mut a = Tally { total: 10usize, count: 1usize };
        \\    let b = Tally { total: 5usize, count: 2usize };
        \\    a += &b;
        \\    a += Tally { total: 7usize, count: 3usize };
        \\    assert_eq!(a.total, 22usize);
        \\    assert_eq!(a.count, 6usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "frontier dispatch selects nominal, Vec, byte slice, generic slice and blanket impls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "frontier",
        \\use alloc::sync::Arc;
        \\struct Id(u32);
        \\struct Byte(u32);
        \\struct Table { values: [u32; 2] }
        \\impl core::ops::Index<Id> for Table {
        \\    type Output = u32;
        \\    fn index(&self, id: Id) -> &u32 { &self.values[1 - id.0 as usize] }
        \\}
        \\impl<T> core::ops::Index<Id> for Vec<T> {
        \\    type Output = T;
        \\    fn index(&self, id: Id) -> &T { &self[id.0 as usize + 1] }
        \\}
        \\impl core::ops::Index<Byte> for [u8] {
        \\    type Output = u8;
        \\    fn index(&self, id: Byte) -> &u8 { &self[id.0 as usize + 1] }
        \\}
        \\impl<T> core::ops::Index<Id> for [T] {
        \\    type Output = T;
        \\    fn index(&self, id: Id) -> &T { &self[id.0 as usize + 2] }
        \\}
        \\trait Marker {}
        \\impl Marker for Table {}
        \\trait Score { fn score(&self) -> usize; fn bonus(&self) -> usize; }
        \\impl<T: Marker> Score for T { fn score(&self) -> usize { 53 } fn bonus(&self) -> usize { 71 } }
        \\fn make_score() -> Arc<dyn Score> { Arc::new(Table { values: [2, 3] }) }
        \\#[test] fn check_frontier() {
        \\    let table = Table { values: [3, 11] };
        \\    let v: Vec<usize> = vec![5usize, 17, 19];
        \\    let bytes: &[u8] = &[7u8, 23, 29];
        \\    let score = make_score();
        \\    assert_eq!(table[Id(0)], 11u32);
        \\    assert_eq!(v[Id(0)], 17usize);
        \\    assert_eq!(bytes[Byte(0)], 23u8);
        \\    assert_eq!(bytes[Id(0)], 29u8);
        \\    assert_eq!(score.score() + score.bonus(), 124usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    const selection = @import("../traits/selection.zig");
    const before = selection.hits;
    try runLoweredTests(&ws, "check_frontier", 1);
    try std.testing.expect(selection.hits.concrete >= before.concrete + 4);
    try std.testing.expect(selection.hits.blanket > before.blanket);

    // Error collection materializes every vtable slot eagerly. Both slots
    // share the same trait goal, so the second must reuse its answer.
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try root.lowerWorkspace(gpa, &ws, &res, &tc, .{ .test_mode = true, .collect_errors = 2 });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    try std.testing.expect(selection.hits.cached > before.cached);
}

test "generic projection blanket constant binds Self per instantiation" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\use core::mem;
        \\trait Properties: Sized { const IS_ZERO_SIZED: bool = mem::size_of::<Self>() == 0; }
        \\impl<T> Properties for T {}
        \\fn tiny<T>() -> bool { T::IS_ZERO_SIZED }
        \\#[test] fn check_constant() { assert!(tiny::<[u8; 0]>()); assert!(!tiny::<u32>()); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_constant", 1);
}

test "generic projection calls associated type trait method" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait UniformSampler { fn new() -> usize; }
        \\trait SampleUniform { type Sampler: UniformSampler; }
        \\struct Draw;
        \\impl UniformSampler for Draw { fn new() -> usize { 42 } }
        \\impl SampleUniform for u32 { type Sampler = Draw; }
        \\fn draw<X: SampleUniform>() -> usize { X::Sampler::new() }
        \\#[test] fn check_sampler() { assert_eq!(draw::<u32>(), 42usize); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_sampler", 1);
}

test "generic projection From array binds impl types and const length" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait From<A> { fn from(a: A) -> Self; }
        \\struct Bag<T> { first: T, len: usize }
        \\impl<T, const N: usize> From<[T; N]> for Bag<T> {
        \\    fn from(a: [T; N]) -> Self { Bag { first: a[0], len: N } }
        \\}
        \\#[test] fn check_from() {
        \\    let a = Bag::from([9u32, 4u32]);
        \\    let b: Bag<u32> = From::from([7u32]);
        \\    assert_eq!(a.len, 2usize); assert_eq!(b.len, 1usize);
        \\    assert_eq!(a.first, 9u32); assert_eq!(b.first, 7u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_from", 1);
}

test "generic projection infers the owner from a blanket trait argument" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait BorrowLike<T> {}
        \\impl<T> BorrowLike<T> for T {}
        \\trait Source { type Factory; }
        \\struct Maker;
        \\impl Maker { fn create() -> usize { 41 } }
        \\impl Source for u32 { type Factory = Maker; }
        \\struct Holder<X>(X);
        \\impl<X: Source> Holder<X> {
        \\    fn make<B>(b: B) -> usize where B: BorrowLike<X> { X::Factory::create() }
        \\}
        \\#[test] fn check_bound() { assert_eq!(Holder::make(7u32), 41usize); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_bound", 1);
}

test "generic projection Self reaches a default associated function" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait Endian { fn read() -> usize { 43 } }
        \\struct Big;
        \\impl Endian for Big {}
        \\trait Header { type Order: Endian; fn value() -> usize { Self::Order::read() } }
        \\struct Packet<E>(E);
        \\impl<Order: Endian> Header for Packet<Order> { type Order = Order; }
        \\#[test] fn check_default() { assert_eq!(Packet::<Big>::value(), 43usize); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_default", 1);
}

test "primitive From conversions coexist with nominal source impls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "primitive_from",
        \\struct First(u8);
        \\struct Second(u8);
        \\impl From<First> for i32 { fn from(x: First) -> Self { x.0 as i32 + 10 } }
        \\impl From<Second> for i32 { fn from(x: Second) -> Self { x.0 as i32 + 20 } }
        \\#[test] fn check_conversions() {
        \\    assert_eq!(i32::from(First(1)), 11);
        \\    assert_eq!(i32::from(Second(2)), 22);
        \\    assert_eq!(i32::from(513u16), 513);
        \\    assert_eq!(i32::from(-7i16), -7);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_conversions", 1);
}

test "resolved core transmute uses the intrinsic with inferred and explicit layouts" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "core",
        \\mod intrinsics { pub const unsafe fn transmute<Src, Dst>(src: Src) -> Dst; }
        \\#[test] fn check_intrinsic() {
        \\    let value: i16 = unsafe { intrinsics::transmute(65535u16) };
        \\    assert_eq!(value, -1i16);
        \\    assert_eq!(unsafe { intrinsics::transmute::<i16, u16>(value) }, 65535u16);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_intrinsic", 1);
}
