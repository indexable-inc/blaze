//! What a test needs that Rust's `std` gave it, on bstd's own pieces, reached as `bstd::test::..`
//! (with the `testing` feature: `blaze-std = { workspace = true, features = ["testing"] }` in a
//! crate's dev-dependencies). Every form is the short one; none takes an allocator, a sink or a
//! setup call.
//!
//! | piece | what |
//! |---|---|
//! | [`say!`](crate::test::say), [`say_err!`](crate::test::say_err) | one line to the test's standard output (error), from parts, each a `Show`: [`LINE`] bytes on the stack, one write, a cut line ends with its marker |
//! | [`catch`](crate::test::catch), [`expect_panic`](crate::test::expect_panic), [`Caught`](crate::test::Caught) | a panic as a value with its message and place, its own output suppressed (rt/caught.rs) |
//! | [`text!`](crate::test::text), [`Text`], [`owned`] | text in the test arena: derefs to `str`, compares with `str` both ways |
//! | [`List`], [`list!`](crate::test::list), [`collect`] | a vector in the test arena: `Vec`'s surface, no allocator at a call |
//! | [`Map`], [`map!`](crate::test::map), [`Set`], [`set!`](crate::test::set) | a map and a set in the test arena, kept in key order (`K: Ord`) |
//! | `with_arena`, `TestArena`, `TestArenaOpts` | an arena of the test's own for code that takes an `Arena<'a>`: one body (`with_arena(\|arena\| ..)`) or a loop of cases over one arena `reset` between them; freed when it ends (blaze-own testing.rs) |
//! | [`Disp`] | a part that has only `Display` (an error not yet moved to `Show`), through `fmt`, named |
//! | [`fixture!`](crate::test::fixture), [`fixture_bytes!`](crate::test::fixture_bytes) | a file under the crate's own directory, read as the crate compiles (no IO) |
//! | `blaze_sim::broke!` | a property's failure from parts (blaze-sim) |
//!
//! # Parts, not a format string
//!
//! `say!`, `text!` and `broke!` take a list of parts, each any [`Show`] (a literal, an integer,
//! a float, a `&str`, a [`Text`], a `blaze_text` wrapper), written one after another. A
//! `macro_rules!` cannot read inside a string literal, so a format string would need
//! `core::fmt` (what this replaces) or a proc macro; the parts are what a rewriter writes from a
//! format string mechanically: split it at each `{..}` and put the argument there.
//!
//! # The test arena: whose memory, how long
//!
//! [`Text`], [`List`], [`Map`] and [`Set`] live in `blaze_own::testing::arena()`, re-exported as
//! `bstd::test::arena`: a bump arena over the test heap that never frees, so what a test builds
//! lives until the test PROCESS ends. A container's growth leaves its old slice behind; a test
//! that grows a list to n elements leaves at most 2n behind. That is acceptable for tests only:
//! `blaze test` runs each test in a process of its own (blaze-cli test_roots.rs), so the memory
//! is the test's and is returned when it ends; shipped code takes its arena from its caller
//! (UNMANAGED-RULES section 3) and never names this one. The containers store no arena (the one
//! arena is known), so a test calls `push(x)`, not `push(&arena, x)`.
//!
//! # The 1:1 table (the rewriter's spec)
//!
//! | a test on Rust's std | on `bstd::test` |
//! |---|---|
//! | `println!("a {} b {:?}", x, y)`, `println!("a {x}")` | `say!("a ", x, " b ", Dbg(&y))`, `say!("a ", x)` |
//! | `eprintln!(..)` | `say_err!(..)` |
//! | `{x}` of a type with `Display` only | `Disp(&x)` |
//! | `{x:?}`, `{x:x}`, `{x:#x}`, `{x:.3}` | `Dbg(&x)`, `Hex(x)`, `"0x", Hex(x)`, `Fixed(x, 3)`; any other spec: `show_with(\|o\| _ = o.<writer>(..))` (blaze-text's table) |
//! | `format!(..)` | `text!(..)` (a [`Text`]) |
//! | `x.to_string()` of a value | `text!(x)` |
//! | `String::from(s)`, `s.to_string()`, `s.to_owned()`, `s.into()` of a `&str` | `owned(s)` |
//! | `String`, `String::new()`, `String::with_capacity(n)` | `Text`, `Text::new()`, `Text::with_capacity(n)` |
//! | `s.push_str(t)`, `s.push(c)`, `s.as_str()`, `&s[..]` | the same |
//! | `s.replace(from, to)` of a `&str` (a `String`) | `replace(s, from, to)` (a `Text`) |
//! | `write!(s, "a{}", x)` into a `String` | `s.str("a"); x.show(&mut s)` (blaze-text `Writes` and `Show`; a `Text` is a `Put`), or `write!(s, ..)` as it was (a `Text` is a `fmt::Write`) |
//! | a `String` handed to an API taking `&mut impl fmt::Write` | a `Text` (it is a `fmt::Write`) |
//! | `.collect::<String>()` | `.collect::<Text>()` |
//! | `vec![a, b]`, `vec![v; n]` | `list![a, b]`, `list![v; n]` |
//! | `Vec<T>`, `Vec::new()`, `Vec::with_capacity(n)` | `List<T>`, `List::new()`, `List::with_capacity(n)` |
//! | `v.push(x)`, `pop`, `insert`, `remove`, `retain`, `dedup`, `extend`, `truncate`, `clear`, slice methods | the same |
//! | `.collect::<Vec<_>>()` | `.collect::<List<_>>()`, or `collect(it)` |
//! | `HashMap<K, V>`, `BTreeMap<K, V>` (`::new()`, `::from([(k, v)])`) | `Map<K, V>` (`Map::new()`, `map![(k, v)]`); `K: Ord`, iteration in key order |
//! | `m.insert`, `get`, `get_mut`, `remove`, `contains_key`, `entry(k).or_insert(v)`, `m[&k]` | the same |
//! | `HashSet<T>`, `BTreeSet<T>` | `Set<T>` (`set![a, b]`); `T: Ord`, iteration in order |
//! | `std::panic::catch_unwind(AssertUnwindSafe(f))` | `catch(f)` |
//! | `.unwrap_err().downcast_ref::<String>()` / `::<&str>()` of a caught payload | `catch(f).err().expect("a panic").message()` |
//! | `panic::take_hook()` + `set_hook(Box::new(\|_\| {}))` around a caught panic | delete both: `catch` suppresses |
//! | `std::panic::resume_unwind(payload)` | `caught.resume()` |
//! | catch, then assert the message contains `x` | `expect_panic(f, "x")` |
//! | `Broke::Oracle(format!("a {} b", x))`, `Broke::Harness(..)` | `broke!(oracle: "a ", x, " b")`, `broke!(harness: ..)` |
//! | `Broke::Oracle(String::from("w"))`, `"w".to_owned()`, `"w".into()` | `broke!(oracle: "w")` |
//! | `std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/p"))`, or a literal path relative to the crate | `fixture!("p")` |
//! | `std::fs::read(..)` of the same | `fixture_bytes!("p")` |
//! | `include_str!("rel")` (relative to the source file) | unchanged: it is already no IO |
//! | `Alloc::global()`, `Global` | `blaze_own::testing::heap().alloc()` |
//! | `assert_eq!` / `unwrap` that need `Debug` | `bstd::test::assert_eq!`, `expect_ok`, `expect_err` |
//!
//! Not 1:1, left for a person (the rewriter reports them): a `HashMap` keyed by a type with no
//! `Ord`; a path not known when the crate compiles (a fixtures directory walked); `std::env`,
//! a temp directory and the real file system (bstd's answer is a world: `bstd::test::native(..)`
//! over a test directory, or the simulation's `Sim`; not thin accessors over the process's own);
//! threads and a `Mutex` in a test (`bstd::test::model` is blaze-check's model checker for
//! interleavings; a plain spawn is a `cx.scope` task in a world); `Vec<T>` values handed to an
//! API that takes `Vec<T>` (port the API, or pass `&list[..]`).

use core::{
    borrow::Borrow,
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    ops::{Deref, DerefMut, Index},
};

use blaze_own::{
    FixedString,
    cap::{String, VecDeque},
    replace_linear,
};
use blaze_text::{DebugForm, Put, PutDisplay as _, Show, Writes as _};

#[doc(hidden)]
pub use blaze_text::{Put as __Put, Show as __Show};

/// One part of a `say!`/`text!`, written on demand: the closure the macro builds over each
/// argument.
#[doc(hidden)]
pub type Part<'a> = &'a dyn Fn(&mut dyn Put);

/// The marker a cut file name ends with.
pub const CUT: &str = " [cut]";

/// The bytes of one `say!` line kept on the stack; a longer one is cut (see [`Clip`]).
pub const LINE: usize = 1024;

/// Room for a cut line's marker: ` [cut: kept <n> of <m> bytes]` with two `u64`s.
const MARK: usize = 64;

// ---------------------------------------------------------------------------------------------
// The fixed sink that cuts.

/// Up to `N` bytes of text on the stack that keeps the longest whole-character start of what
/// was written, and says it cut ([`Clip::is_cut`]) and how much was wanted ([`Clip::wanted`]).
/// Unlike blaze-own's `FixedString`, which refuses a write that does not fit whole, a line of
/// output keeps as much as fits; everything written after the cut is dropped, so the text is
/// always a true start of the line, never one with a hole.
#[derive(Clone, Copy)]
pub struct Clip<const N: usize> {
    bytes: [u8; N],
    len: usize,
    wanted: usize,
    cut: bool,
}

impl<const N: usize> Clip<N> {
    pub const fn new() -> Clip<N> {
        Clip { bytes: [0; N], len: 0, wanted: 0, cut: false }
    }

    /// The kept text.
    pub fn as_str(&self) -> &str {
        match core::str::from_utf8(&self.bytes[..self.len]) {
            Ok(text) => text,
            Err(_) => unreachable!("a Clip copies whole characters only"),
        }
    }

    /// Whether a write did not fit and the text is a start of what was written.
    pub const fn is_cut(&self) -> bool {
        self.cut
    }

    /// The bytes every write asked for, the cut ones too.
    pub const fn wanted(&self) -> usize {
        self.wanted
    }
}

impl<const N: usize> Default for Clip<N> {
    fn default() -> Clip<N> {
        Clip::new()
    }
}

impl<const N: usize> Put for Clip<N> {
    fn put_str(&mut self, text: &str) {
        self.wanted = self.wanted.saturating_add(text.len());
        if self.cut {
            return;
        }
        let room = N - self.len;
        let take = if text.len() <= room {
            text.len()
        } else {
            self.cut = true;
            let mut at = room;
            while !text.is_char_boundary(at) {
                at -= 1;
            }
            at
        };
        self.bytes[self.len..self.len + take].copy_from_slice(&text.as_bytes()[..take]);
        self.len += take;
    }
}

// ---------------------------------------------------------------------------------------------
// say!

/// The marker a cut line ends with, into `marker`: ` [cut: kept <n> of <m> bytes]`; nothing for
/// a whole line.
fn mark<const N: usize>(line: &Clip<N>, marker: &mut FixedString<MARK>) {
    if line.is_cut() {
        marker.str(" [cut: kept ").int(line.as_str().len()).str(" of ").int(line.wanted()).str(" bytes]");
    }
}

/// The line `parts` make, its marker and the line feed: the three pieces `say` writes at once.
fn line_of(parts: &[Part<'_>]) -> (Clip<LINE>, FixedString<MARK>) {
    let mut line = Clip::<LINE>::new();
    for part in parts {
        part(&mut line);
    }
    let mut marker = FixedString::<MARK>::new();
    mark(&line, &mut marker);
    (line, marker)
}

fn say(stream: crate::out::Stream, parts: &[Part<'_>]) {
    let (line, marker) = line_of(parts);
    // One write of the three pieces, after what Rust std's stdout holds (rt.rs `write_out`).
    if let Err(why) = crate::rt::write_out(stream, &[line.as_str().as_bytes(), marker.as_str().as_bytes(), b"\n"]) {
        let named = match stream {
            crate::out::Stream::Out => "output",
            crate::out::Stream::Err => "error",
        };
        panic!("bstd::test::say!: a line could not be written to standard {named}: {why}");
    }
}

/// `say!`'s write: standard output.
#[doc(hidden)]
pub fn say_out(parts: &[Part<'_>]) {
    say(crate::out::Stream::Out, parts);
}

/// `say_err!`'s write: standard error.
#[doc(hidden)]
pub fn say_err(parts: &[Part<'_>]) {
    say(crate::out::Stream::Err, parts);
}

/// `bstd::test::say!(part, ..)`: one line to the test's standard output, the parts (each a
/// [`Show`]) written one after another, then a line feed, in ONE write and with no allocation:
/// the line is built in [`LINE`] bytes on the stack. A longer line keeps its first `LINE`
/// bytes (whole characters) and ends with ` [cut: kept <n> of <m> bytes]`; it is never cut
/// silently. `blaze test` keeps a test's output and shows it when the test fails (or with
/// `--nocapture`), as it does `println!`'s. A failed write panics naming the stream.
///
/// `say!("record: ", view.targets(), " targets, ", Dbg(&kind))`
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_say {
    ($($part:expr),* $(,)?) => {
        $crate::test_kit::say_out(&[$(&|o: &mut dyn $crate::test_kit::__Put| $crate::test_kit::__Show::show(&$part, o)),*])
    };
}

/// `bstd::test::say_err!(part, ..)`: `say!` to standard error (`eprintln!`'s place).
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_say_err {
    ($($part:expr),* $(,)?) => {
        $crate::test_kit::say_err(&[$(&|o: &mut dyn $crate::test_kit::__Put| $crate::test_kit::__Show::show(&$part, o)),*])
    };
}

/// A part that has only `Display`: its text through `core::fmt` ([`blaze_text::PutDisplay`]),
/// named so the cost shows. For an error not yet moved to `Show`; a `Show` type is a part as
/// it is.
pub struct Disp<'a, T: fmt::Display>(pub &'a T);

impl<T: fmt::Display> Show for Disp<'_, T> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_display(self.0);
    }
}

// ---------------------------------------------------------------------------------------------
// The arena's containers.

fn arena() -> blaze_own::Arena<'static> {
    blaze_own::testing::arena()
}

/// A vector in the test arena with `Vec`'s surface and no allocator at any call (the module's
/// "test arena"). Its slice methods (`len`, `iter`, `sort`, `contains`, `first`, ..) come from
/// `Deref<Target = [T]>`.
///
/// A deque permits consuming iteration from either end without moving the elements.
/// Only the back grows, and the front moves only after conversion to [`IntoIter`],
/// so the live elements always occupy a single slice.
pub struct List<T>(VecDeque<T>);

impl<T> Drop for List<T> {
    fn drop(&mut self) {
        replace_linear(&mut self.0, VecDeque::new()).drop_in_bump();
    }
}

impl<T> List<T> {
    pub const fn new() -> List<T> {
        List(VecDeque::new())
    }

    pub fn with_capacity(capacity: usize) -> List<T> {
        with alloc = arena().alloc() { List(VecDeque::with_capacity(capacity)) }
    }

    /// The values of `items`, in order.
    pub fn from_array<const N: usize>(items: [T; N]) -> List<T> {
        let mut list = List::with_capacity(N);
        for item in items {
            list.push(item);
        }
        list
    }

    /// `n` clones of `value` (`vec![value; n]`).
    pub fn from_elem(value: T, n: usize) -> List<T>
    where
        T: Clone,
    {
        let mut list = List::<T>::with_capacity(n);
        list.extend(core::iter::repeat_n(value, n));
        list
    }

    pub fn push(&mut self, value: T) {
        with alloc = arena().alloc() { self.0.push_back(value) }
    }

    pub fn pop(&mut self) -> Option<T> {
        self.0.pop_back()
    }

    /// `value` at `at`, the later ones moved up (linear).
    pub fn insert(&mut self, at: usize, value: T) {
        assert!(at <= self.len(), "list insertion index out of bounds");
        self.push(value);
        self[at..].rotate_right(1);
    }

    /// The value at `at`, the later ones moved down (linear).
    pub fn remove(&mut self, at: usize) -> T {
        self[at..].rotate_left(1);
        self.pop().expect("rotated a nonempty suffix")
    }

    pub fn swap_remove(&mut self, at: usize) -> T {
        let last = self.len().checked_sub(1).expect("swap_remove on empty list");
        self.swap(at, last);
        self.pop().expect("swapped a live item")
    }

    pub fn truncate(&mut self, len: usize) {
        self.0.truncate(len);
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn reserve(&mut self, additional: usize) {
        with alloc = arena().alloc() { self.0.reserve(additional) }
    }

    /// Keeps the values `keep` says yes to, in order.
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.compact(|_, item| keep(item));
    }

    fn compact(&mut self, mut keep: impl FnMut(&[T], &T) -> bool) {
        let mut kept = 0;
        for read in 0..self.len() {
            if keep(&self[..kept], &self[read]) {
                self.swap(kept, read);
                kept += 1;
            }
        }
        self.truncate(kept);
    }

    /// Drops each value equal to the one before it.
    pub fn dedup(&mut self)
    where
        T: PartialEq,
    {
        self.compact(|kept, item| kept.last() != Some(item));
    }

    pub fn extend_from_slice(&mut self, items: &[T])
    where
        T: Clone,
    {
        self.extend(items.iter().cloned());
    }

    pub fn as_slice(&self) -> &[T] {
        self.0.as_slices().0
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.0.as_mut_slices().0
    }
}

/// `items` in a [`List`] (`.collect::<Vec<_>>()`).
pub fn collect<T>(items: impl IntoIterator<Item = T>) -> List<T> {
    items.into_iter().collect()
}

impl<T> Default for List<T> {
    fn default() -> List<T> {
        List::new()
    }
}

impl<T> Deref for List<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> DerefMut for List<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T: Clone> Clone for List<T> {
    fn clone(&self) -> List<T> {
        let mut list = List::with_capacity(self.len());
        list.extend_from_slice(self);
        list
    }
}

impl<T> FromIterator<T> for List<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> List<T> {
        let mut list = List::new();
        list.extend(items);
        list
    }
}

impl<T> Extend<T> for List<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        with alloc = arena().alloc() { self.0.extend(items) }
    }
}

impl<'a, T: Copy + 'a> Extend<&'a T> for List<T> {
    fn extend<I: IntoIterator<Item = &'a T>>(&mut self, items: I) {
        self.extend(items.into_iter().copied());
    }
}

/// A [`List`], [`Map`] or [`Set`] taken by value, front first.
pub struct IntoIter<T>(List<T>);

impl<T> IntoIter<T> {
    /// Elements not yet taken.
    pub fn as_slice(&self) -> &[T] {
        self.0.as_slice()
    }
}

impl<T> Iterator for IntoIter<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        let List(items) = &mut self.0;
        items.pop_front()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.0.len();
        (left, Some(left))
    }
}

impl<T> DoubleEndedIterator for IntoIter<T> {
    fn next_back(&mut self) -> Option<T> {
        self.0.pop()
    }
}

impl<T> ExactSizeIterator for IntoIter<T> {}
impl<T> core::iter::FusedIterator for IntoIter<T> {}

impl<T: fmt::Debug> fmt::Debug for IntoIter<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.as_slice()).finish()
    }
}

impl<T> IntoIterator for List<T> {
    type Item = T;
    type IntoIter = IntoIter<T>;
    fn into_iter(self) -> IntoIter<T> {
        IntoIter(self)
    }
}

impl<'a, T> IntoIterator for &'a List<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;
    fn into_iter(self) -> core::slice::Iter<'a, T> {
        self.as_slice().iter()
    }
}

impl<'a, T> IntoIterator for &'a mut List<T> {
    type Item = &'a mut T;
    type IntoIter = core::slice::IterMut<'a, T>;
    fn into_iter(self) -> core::slice::IterMut<'a, T> {
        self.as_mut_slice().iter_mut()
    }
}

impl<T: PartialEq<U>, U> PartialEq<List<U>> for List<T> {
    fn eq(&self, other: &List<U>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for List<T> {}

impl<T: PartialEq<U>, U, const N: usize> PartialEq<[U; N]> for List<T> {
    fn eq(&self, other: &[U; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq<U>, U, const N: usize> PartialEq<&[U; N]> for List<T> {
    fn eq(&self, other: &&[U; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq<U>, U> PartialEq<[U]> for List<T> {
    fn eq(&self, other: &[U]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq<U>, U> PartialEq<&[U]> for List<T> {
    fn eq(&self, other: &&[U]) -> bool {
        self.as_slice() == *other
    }
}

impl<T: PartialEq<U>, U, const N: usize> PartialEq<List<U>> for [T; N] {
    fn eq(&self, other: &List<U>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq<U>, U> PartialEq<List<U>> for &[T] {
    fn eq(&self, other: &List<U>) -> bool {
        *self == other.as_slice()
    }
}

impl<T: Hash> Hash for List<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

/// `core`'s `{:?}` of a slice, for core's `assert_eq!` in a test on Rust's edition.
impl<T: fmt::Debug> fmt::Debug for List<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

/// blaze-text's debug form: a list, as a slice's (not the arena vector's fields).
impl<T> DebugForm for List<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug_list(|list| list.entries(self.as_slice().iter()));
    }
}

/// `bstd::test::list![a, b, c]` or `list![value; n]`: a [`List`] (`vec!`'s forms).
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_list {
    () => {
        $crate::test_kit::List::new()
    };
    ($value:expr; $n:expr) => {
        $crate::test_kit::List::from_elem($value, $n)
    };
    ($($value:expr),+ $(,)?) => {
        $crate::test_kit::List::from_array([$($value),+])
    };
}

/// Text in the test arena: `String`'s surface for a test, no allocator at any call. Derefs to
/// `str`; compares with `str`, `&str` and another `Text` both ways; is a [`Put`], so blaze-text's
/// writers chain on it (`t.str("x = ").int(x)`).
pub struct Text(String);

impl Drop for Text {
    fn drop(&mut self) {
        replace_linear(&mut self.0, String::new()).drop_in_bump();
    }
}

impl Clone for Text {
    fn clone(&self) -> Text {
        owned(self.as_str())
    }
}

impl Text {
    pub const fn new() -> Text {
        Text(String::new())
    }

    pub fn with_capacity(bytes: usize) -> Text {
        with alloc = arena().alloc() { Text(String::with_capacity(bytes)) }
    }

    pub fn push_str(&mut self, text: &str) {
        with alloc = arena().alloc() { self.0.push_str(text) }
    }

    pub fn push(&mut self, char: char) {
        with alloc = arena().alloc() { self.0.push(char) }
    }

    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }
}

/// `text` in a [`Text`] (`String::from(text)`, `text.to_owned()`).
pub fn owned(text: &str) -> Text {
    with alloc = arena().alloc() { Text(String::from_str(text)) }
}

/// `text` with every match of `from` replaced by `to`, in a [`Text`] (`text.replace(from, to)`
/// of a `&str`, by the same rule: matches left to right, none overlapping, and an empty `from`
/// matching at each character boundary).
pub fn replace(text: &str, from: &str, to: &str) -> Text {
    let mut out = Text::with_capacity(text.len());
    let mut kept = 0;
    for (at, found) in text.match_indices(from) {
        out.push_str(&text[kept..at]);
        out.push_str(to);
        kept = at + found.len();
    }
    out.push_str(&text[kept..]);
    out
}

/// `text!`'s build: every part, in order, into one [`Text`].
#[doc(hidden)]
pub fn text_of(parts: &[Part<'_>]) -> Text {
    let mut text = Text::new();
    for part in parts {
        part(&mut text);
    }
    text
}

/// `bstd::test::text!(part, ..)`: a [`Text`] of the parts, each a [`Show`], one after another
/// (`format!`'s place; the module doc's table turns a format string into parts).
///
/// `assert_eq!(render(x), text!("a", n, "b"))`
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_text {
    ($($part:expr),* $(,)?) => {
        $crate::test_kit::text_of(&[$(&|o: &mut dyn $crate::test_kit::__Put| $crate::test_kit::__Show::show(&$part, o)),*])
    };
}

impl Default for Text {
    fn default() -> Text {
        Text::new()
    }
}

impl Deref for Text {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for Text {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl Borrow<str> for Text {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl From<&str> for Text {
    fn from(text: &str) -> Text {
        owned(text)
    }
}

impl Put for Text {
    fn put_str(&mut self, text: &str) {
        self.push_str(text);
    }
}

impl Show for Text {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.as_str());
    }
}

/// A `Text` is where an API that writes into `&mut impl fmt::Write` (as `String` was) writes;
/// growth panics as a `Text`'s does, so a write never fails.
impl fmt::Write for Text {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

impl fmt::Display for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl fmt::Debug for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl DebugForm for Text {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug(self.as_str());
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Text) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for Text {}

impl PartialEq<str> for Text {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for Text {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<Text> for str {
    fn eq(&self, other: &Text) -> bool {
        self == other.as_str()
    }
}

impl PartialEq<Text> for &str {
    fn eq(&self, other: &Text) -> bool {
        *self == other.as_str()
    }
}

impl PartialOrd for Text {
    fn partial_cmp(&self, other: &Text) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Text {
    fn cmp(&self, other: &Text) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl Hash for Text {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl FromIterator<char> for Text {
    fn from_iter<I: IntoIterator<Item = char>>(chars: I) -> Text {
        let mut text = Text::new();
        text.extend(chars);
        text
    }
}

impl<'a> FromIterator<&'a str> for Text {
    fn from_iter<I: IntoIterator<Item = &'a str>>(pieces: I) -> Text {
        let mut text = Text::new();
        text.extend(pieces);
        text
    }
}

impl Extend<char> for Text {
    fn extend<I: IntoIterator<Item = char>>(&mut self, chars: I) {
        for char in chars {
            self.push(char);
        }
    }
}

impl<'a> Extend<&'a str> for Text {
    fn extend<I: IntoIterator<Item = &'a str>>(&mut self, pieces: I) {
        for piece in pieces {
            self.push_str(piece);
        }
    }
}

/// A map in the test arena, kept sorted by key: `HashMap`'s and `BTreeMap`'s surface for a
/// test (`K: Ord`), iterated in key order (deterministic: a `HashMap`'s order was arbitrary,
/// a `BTreeMap`'s is this one). Insert and remove are linear (a test's maps are small);
/// a lookup is a binary search.
pub struct Map<K, V>(List<(K, V)>);

/// A [`Map`]'s pairs, by reference, in key order.
pub struct Pairs<'a, K, V>(core::slice::Iter<'a, (K, V)>);

impl<'a, K, V> Iterator for Pairs<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<(&'a K, &'a V)> {
        self.0.next().map(|(k, v)| (k, v))
    }
}

/// A key's slot in a [`Map`]: [`Entry::or_insert`] and its forms (`entry(k).or_insert(v)`).
pub struct Entry<'m, K, V> {
    map: &'m mut Map<K, V>,
    key: K,
}

impl<K: Ord, V> Map<K, V> {
    pub const fn new() -> Map<K, V> {
        Map(List::new())
    }

    fn find<Q: Ord + ?Sized>(&self, key: &Q) -> Result<usize, usize>
    where
        K: Borrow<Q>,
    {
        self.0.as_slice().binary_search_by(|(k, _)| k.borrow().cmp(key))
    }

    /// The value that was under `key`, replaced by `value`, or `None` for a new key.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self.find(&key) {
            Ok(at) => Some(core::mem::replace(&mut self.0.as_mut_slice()[at].1, value)),
            Err(at) => {
                self.0.insert(at, (key, value));
                None
            }
        }
    }

    pub fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.find(key).ok().map(|at| &self.0[at].1)
    }

    pub fn get_mut<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.find(key).ok().map(|at| &mut self.0.as_mut_slice()[at].1)
    }

    pub fn contains_key<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.find(key).is_ok()
    }

    pub fn remove<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        let at = self.find(key).ok()?;
        Some(self.0.remove(at).1)
    }

    pub fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        Entry { map: self, key }
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn iter(&self) -> Pairs<'_, K, V> {
        Pairs(self.0.as_slice().iter())
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.0.as_slice().iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.as_slice().iter().map(|(_, v)| v)
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.as_mut_slice().iter_mut().map(|(_, v)| v)
    }
}

impl<'m, K: Ord, V> Entry<'m, K, V> {
    /// The value under the key, `value` put there first when there was none.
    pub fn or_insert(self, value: V) -> &'m mut V {
        self.or_insert_with(|| value)
    }

    pub fn or_insert_with(self, make: impl FnOnce() -> V) -> &'m mut V {
        let at = match self.map.find(&self.key) {
            Ok(at) => at,
            Err(at) => {
                self.map.0.insert(at, (self.key, make()));
                at
            }
        };
        &mut self.map.0.as_mut_slice()[at].1
    }

    pub fn or_default(self) -> &'m mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }
}

impl<K: Ord, V> Default for Map<K, V> {
    fn default() -> Map<K, V> {
        Map::new()
    }
}

impl<K: Ord + Clone, V: Clone> Clone for Map<K, V> {
    fn clone(&self) -> Map<K, V> {
        Map(self.0.clone())
    }
}

/// `m[&key]`: the value, or a panic naming the miss (as `HashMap`'s index does).
impl<K: Ord + Borrow<Q>, Q: Ord + ?Sized, V> Index<&Q> for Map<K, V> {
    type Output = V;
    #[track_caller]
    fn index(&self, key: &Q) -> &V {
        match self.get(key) {
            Some(value) => value,
            None => panic!("bstd::test::Map: no entry for the key"),
        }
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for Map<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(pairs: I) -> Map<K, V> {
        let mut map = Map::new();
        map.extend(pairs);
        map
    }
}

impl<K: Ord, V> Extend<(K, V)> for Map<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, pairs: I) {
        for (key, value) in pairs {
            self.insert(key, value);
        }
    }
}

impl<K, V> IntoIterator for Map<K, V> {
    type Item = (K, V);
    type IntoIter = IntoIter<(K, V)>;
    fn into_iter(self) -> IntoIter<(K, V)> {
        self.0.into_iter()
    }
}

impl<'a, K, V> IntoIterator for &'a Map<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Pairs<'a, K, V>;
    fn into_iter(self) -> Pairs<'a, K, V> {
        Pairs(self.0.as_slice().iter())
    }
}

/// Equal when the same keys hold equal values: both are sorted, so the pairs compare in order.
impl<K: PartialEq, V: PartialEq> PartialEq for Map<K, V> {
    fn eq(&self, other: &Map<K, V>) -> bool {
        self.0.as_slice() == other.0.as_slice()
    }
}

impl<K: Eq, V: Eq> Eq for Map<K, V> {}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for Map<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.0.as_slice().iter().map(|(k, v)| (k, v))).finish()
    }
}

impl<K, V> DebugForm for Map<K, V> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug_map(|map| map.entries(self.0.as_slice().iter().map(|(k, v)| (k, v))));
    }
}

/// `bstd::test::map![(k, v), ..]`: a [`Map`] (`HashMap::from([(k, v), ..])`).
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_map {
    ($(($key:expr, $value:expr)),* $(,)?) => {
        <$crate::test_kit::Map<_, _> as ::core::iter::FromIterator<_>>::from_iter([$(($key, $value)),*])
    };
}

/// A set in the test arena, kept sorted: `HashSet`'s and `BTreeSet`'s surface for a test
/// (`T: Ord`), iterated in order; derefs to its sorted slice.
pub struct Set<T>(List<T>);

impl<T: Ord> Set<T> {
    pub const fn new() -> Set<T> {
        Set(List::new())
    }

    fn find<Q: Ord + ?Sized>(&self, value: &Q) -> Result<usize, usize>
    where
        T: Borrow<Q>,
    {
        self.0.as_slice().binary_search_by(|held| held.borrow().cmp(value))
    }

    /// Whether `value` was new.
    pub fn insert(&mut self, value: T) -> bool {
        match self.find(&value) {
            Ok(_) => false,
            Err(at) => {
                self.0.insert(at, value);
                true
            }
        }
    }

    pub fn contains<Q: Ord + ?Sized>(&self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.find(value).is_ok()
    }

    /// Whether `value` was there.
    pub fn remove<Q: Ord + ?Sized>(&mut self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        match self.find(value) {
            Ok(at) => {
                drop(self.0.remove(at));
                true
            }
            Err(_) => false,
        }
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }
}

impl<T> Deref for Set<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.0.as_slice()
    }
}

impl<T: Ord> Default for Set<T> {
    fn default() -> Set<T> {
        Set::new()
    }
}

impl<T: Ord + Clone> Clone for Set<T> {
    fn clone(&self) -> Set<T> {
        Set(self.0.clone())
    }
}

impl<T: Ord> FromIterator<T> for Set<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Set<T> {
        let mut set = Set::new();
        set.extend(items);
        set
    }
}

impl<T: Ord> Extend<T> for Set<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        for item in items {
            self.insert(item);
        }
    }
}

impl<T> IntoIterator for Set<T> {
    type Item = T;
    type IntoIter = IntoIter<T>;
    fn into_iter(self) -> IntoIter<T> {
        self.0.into_iter()
    }
}

impl<'a, T> IntoIterator for &'a Set<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;
    fn into_iter(self) -> core::slice::Iter<'a, T> {
        self.0.as_slice().iter()
    }
}

impl<T: PartialEq> PartialEq for Set<T> {
    fn eq(&self, other: &Set<T>) -> bool {
        self.0.as_slice() == other.0.as_slice()
    }
}

impl<T: Eq> Eq for Set<T> {}

impl<T: fmt::Debug> fmt::Debug for Set<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.0.as_slice().iter()).finish()
    }
}

impl<T> DebugForm for Set<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug_set(|set| set.entries(self.0.as_slice().iter()));
    }
}

/// `bstd::test::set![a, b, ..]`: a [`Set`] (`HashSet::from([a, b])`).
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_set {
    ($($value:expr),* $(,)?) => {
        <$crate::test_kit::Set<_> as ::core::iter::FromIterator<_>>::from_iter([$($value),*])
    };
}

// ---------------------------------------------------------------------------------------------
// Fixtures.

/// `bstd::test::fixture!("tests/data/x.toml")`: the file at that path under the crate's own
/// directory (`CARGO_MANIFEST_DIR`, which blaze gives a crate as its `/workspace/<dir>` or
/// `/package`: blaze-expand seen.rs), as `&'static str`, read as the crate compiles
/// (`include_str!`): no IO in the test, and the file is an input of the crate's key, so an edit
/// to it reruns the test. The path is a literal, as `include_str!`'s is.
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_fixture {
    ($path:literal) => {
        ::core::include_str!(::core::concat!(::core::env!("CARGO_MANIFEST_DIR"), "/", $path))
    };
}

/// `bstd::test::fixture_bytes!("p")`: [`fixture!`](crate::test::fixture)'s bytes
/// (`include_bytes!`), `&'static [u8; N]`.
#[doc(hidden)]
#[macro_export]
macro_rules! __bstd_test_fixture_bytes {
    ($path:literal) => {
        ::core::include_bytes!(::core::concat!(::core::env!("CARGO_MANIFEST_DIR"), "/", $path))
    };
}

#[cfg(test)]
mod tests {
    use blaze_text::{Dbg, Put, Show};

    use super::{Clip, LINE, List, Map, Set, Text, collect, line_of, owned};
    use crate::{
        __bstd_test_fixture as fixture, __bstd_test_list as list, __bstd_test_map as map, __bstd_test_say as say,
        __bstd_test_set as set, __bstd_test_text as text,
    };

    /// The cut: a write past the room keeps the longest whole-character start and says so;
    /// later writes are dropped and counted. The control is the text that fits exactly.
    #[test]
    fn a_clip_cuts_at_a_character_and_says_so() {
        let mut fits = Clip::<4>::new();
        fits.put_str("abcd");
        assert_eq!((fits.as_str(), fits.is_cut(), fits.wanted()), ("abcd", false, 4));
        let mut cut = Clip::<4>::new();
        // `é` is two bytes and would end at byte 5: the cut is before it, at 3.
        cut.put_str("abcé");
        cut.put_str("z");
        assert_eq!((cut.as_str(), cut.is_cut(), cut.wanted()), ("abc", true, 6));
    }

    /// A `say!` line: the parts in order and no marker; a line past [`LINE`] keeps `LINE` bytes
    /// and ends with the marker naming both counts.
    #[test]
    fn a_long_line_ends_with_its_marker_and_a_short_one_has_none() {
        let n = 3u32;
        let (line, marker) = line_of(&[
            &|o: &mut dyn Put| o.put_str("n = "),
            &|o: &mut dyn Put| Show::show(&n, o),
            &|o: &mut dyn Put| Show::show(&Dbg(&"q"), o),
        ]);
        assert_eq!((line.as_str(), marker.as_str()), ("n = 3\"q\"", ""));
        let long = [b'x'; LINE + 6];
        let long = core::str::from_utf8(&long).expect("ASCII");
        let (line, marker) = line_of(&[&|o: &mut dyn Put| o.put_str(long)]);
        assert_eq!(line.as_str().len(), LINE);
        assert_eq!(marker.as_str(), " [cut: kept 1024 of 1030 bytes]");
    }

    /// `say!` runs (its write reaches the test's output: what `blaze test` keeps).
    #[test]
    fn say_writes_a_line() {
        say!("test_kit: say! wrote ", 1u8, " line");
    }

    #[test]
    fn text_builds_what_format_did_and_compares_both_ways() {
        let (n, name) = (7u32, "a");
        let built = text!("x", n, " ", name, " ", Dbg(&name));
        assert_eq!(built, "x7 a \"a\"");
        assert_eq!("x7 a \"a\"", built);
        assert_eq!(*built, *"x7 a \"a\"");
        assert_ne!(built, text!("x", n));
        assert_eq!(owned("w"), Text::from("w"));
        let mut grown = Text::new();
        grown.push_str("ab");
        grown.push('c');
        assert_eq!(grown.as_str(), "abc");
        assert_eq!("xyz".chars().collect::<Text>(), "xyz");
    }

    /// `replace` gives what `str::replace` gives (std as the oracle), the empty pattern too; the
    /// control is a pattern that is not there, which leaves the text as it was.
    #[test]
    fn replace_gives_what_str_replace_gave() {
        for (text, from, to) in [("a-b-c", "-", "+"), ("aaa", "aa", "b"), ("héé", "é", "e"), ("ab", "", "|"), ("", "x", "y")] {
            assert_eq!(super::replace(text, from, to), text.replace(from, to).as_str(), "{text:?} {from:?} {to:?}");
        }
        assert_eq!(super::replace("abc", "z", "y"), "abc");
    }

    #[test]
    fn a_list_has_vec_s_surface() {
        let mut list = list![3, 1, 2];
        list.push(0);
        list.sort();
        assert_eq!(list, [0, 1, 2, 3]);
        list.insert(1, 9);
        assert_eq!(list.remove(0), 0);
        assert_eq!(list, [9, 1, 2, 3]);
        list.retain(|x| *x != 2);
        assert_eq!(list, [9, 1, 3]);
        let mut runs = list![1, 1, 2, 2, 2, 1];
        runs.dedup();
        assert_eq!(runs, [1, 2, 1]);
        assert_eq!(collect((0..3).map(|x| x * 2)), [0, 2, 4]);
        assert_eq!(list![0u8; 3], [0, 0, 0]);
        assert_eq!(list![1, 2].into_iter().collect::<List<_>>(), [1, 2]);
        let empty: List<u8> = list![];
        assert!(empty.is_empty());
        // Values with a destructor are dropped once each, by the list or by its taker.
        let texts = list![owned("a"), owned("b")];
        let taken: List<Text> = texts.into_iter().collect();
        assert_eq!(taken, [owned("a"), owned("b")]);
    }

    #[test]
    fn consuming_both_ends_leaves_a_single_slice_and_drops_the_rest() {
        struct Item<'a>(usize, &'a core::cell::Cell<usize>);
        impl Drop for Item<'_> {
            fn drop(&mut self) {
                self.1.set(self.1.get() + 1);
            }
        }

        let drops = core::cell::Cell::new(0);
        let mut items = List::new();
        for i in 0..17 {
            items.push(Item(i, &drops));
        }
        let mut iter = items.into_iter();
        assert_eq!(iter.next().unwrap().0, 0);
        assert_eq!(iter.next_back().unwrap().0, 16);
        assert_eq!(drops.get(), 2);
        assert_eq!(iter.len(), 15);
        assert!(iter.as_slice().iter().map(|item| item.0).eq(1..16));
        drop(iter);
        assert_eq!(drops.get(), 17);
    }

    /// The map keeps key order whatever the insertion order (the control: the same pairs given
    /// the other way round give an equal map).
    #[test]
    fn a_map_is_kept_in_key_order() {
        let mut map = map![(3, "c"), (1, "a")];
        assert_eq!(map.insert(2, "b"), None);
        assert_eq!(map.insert(1, "A"), Some("a"));
        assert_eq!(map.keys().copied().collect::<List<_>>(), [1, 2, 3]);
        assert_eq!(map[&2], "b");
        *map.entry(4).or_insert("d") = "D";
        assert_eq!(map.get(&4), Some(&"D"));
        assert_eq!(map.remove(&3), Some("c"));
        assert!(!map.contains_key(&3));
        assert_eq!(map, map![(4, "D"), (2, "b"), (1, "A")]);
        let mut counts: Map<Text, u32> = Map::new();
        for word in ["a", "b", "a"] {
            *counts.entry(owned(word)).or_default() += 1;
        }
        assert_eq!(counts.get("a"), Some(&2));
    }

    #[test]
    fn a_set_is_sorted_and_holds_each_value_once() {
        let mut set = set![3, 1];
        assert!(set.insert(2));
        assert!(!set.insert(2));
        assert_eq!(*set, [1, 2, 3]);
        assert!(set.remove(&1) && !set.contains(&1));
        assert_eq!(set, set![3, 2]);
    }

    /// A fixture is the crate's own file, read as it compiles: this crate's manifest names it.
    #[test]
    fn a_fixture_is_a_file_under_the_crate() {
        assert!(fixture!("Cargo.toml").contains("name = \"blaze-std\""));
    }
}
