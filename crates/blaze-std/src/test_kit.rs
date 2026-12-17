//! What a test needs that Rust's `std` gave it, on bstd's own pieces, reached as `bstd::test::..`
//! (with the `testing` feature: `blaze-std = { workspace = true, features = ["testing"] }` in a
//! crate's dev-dependencies). Every form is the short one; none takes an allocator, a sink or a
//! setup call.
//!
//! | piece | what |
//! |---|---|
//! | [`catch`](crate::test::catch), [`expect_panic`](crate::test::expect_panic), [`Caught`](crate::test::Caught) | a panic as a value with its message and place, its own output suppressed (rt/caught.rs) |
//! | [`text!`](crate::test::text), [`Text`], [`owned`] | text in the test arena: derefs to `str`, compares with `str` both ways |
//! | [`List`], [`collect`] | a vector in the test arena: `Vec`'s surface, no allocator at a call |
//! | `with_arena`, `TestArena`, `TestArenaOpts` | an arena of the test's own for code that takes an `Arena<'a>`: one body (`with_arena(\|arena\| ..)`) or a loop of cases over one arena `reset` between them; freed when it ends (blaze-own testing.rs) |
//! | [`Disp`] | a part that has only `Display` (an error not yet moved to `Show`), through `fmt`, named |
//! | `blaze_sim::broke!` | a property's failure from parts (blaze-sim) |
//!
//! # Parts, not a format string
//!
//! `text!` and `broke!` take a list of parts, each any [`Show`] (a literal, an integer,
//! a float, a `&str`, a [`Text`], a `blaze_text` wrapper), written one after another. A
//! `macro_rules!` cannot read inside a string literal, so a format string would need
//! `core::fmt` (what this replaces) or a proc macro; the parts are what a rewriter writes from a
//! format string mechanically: split it at each `{..}` and put the argument there.
//!
//! # The test arena: whose memory, how long
//!
//! [`Text`] and [`List`] live in `blaze_own::testing::arena()`, re-exported as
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
//! | `Vec<T>`, `Vec::new()`, `Vec::with_capacity(n)` | `List<T>`, `List::new()`, `List::with_capacity(n)` |
//! | `v.push(x)`, `pop`, `insert`, `remove`, `retain`, `dedup`, `extend`, `truncate`, `clear`, slice methods | the same |
//! | `.collect::<Vec<_>>()` | `.collect::<List<_>>()`, or `collect(it)` |
//! | `std::panic::catch_unwind(AssertUnwindSafe(f))` | `catch(f)` |
//! | `.unwrap_err().downcast_ref::<String>()` / `::<&str>()` of a caught payload | `catch(f).err().expect("a panic").message()` |
//! | `panic::take_hook()` + `set_hook(Box::new(\|_\| {}))` around a caught panic | delete both: `catch` suppresses |
//! | `std::panic::resume_unwind(payload)` | `caught.resume()` |
//! | catch, then assert the message contains `x` | `expect_panic(f, "x")` |
//! | `Broke::Oracle(format!("a {} b", x))`, `Broke::Harness(..)` | `broke!(oracle: "a ", x, " b")`, `broke!(harness: ..)` |
//! | `Broke::Oracle(String::from("w"))`, `"w".to_owned()`, `"w".into()` | `broke!(oracle: "w")` |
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
    ops::{Deref, DerefMut},
};

use blaze_own::{
    cap::{String, VecDeque},
    replace_linear,
};
use blaze_text::{DebugForm, Put, PutDisplay as _, Show, Writes as _};

#[doc(hidden)]
pub use blaze_text::{Put as __Put, Show as __Show};

/// One part of a `text!`, written on demand: the closure the macro builds over each
/// argument.
#[doc(hidden)]
pub type Part<'a> = &'a dyn Fn(&mut dyn Put);

/// The marker a cut file name ends with.
pub const CUT: &str = " [cut]";

// ---------------------------------------------------------------------------------------------
// The fixed sink that cuts.

/// Up to `N` bytes of text on the stack that keeps the longest whole-character start of what
/// was written, and says it cut ([`Clip::is_cut`]).
/// Unlike blaze-own's `FixedString`, which refuses a write that does not fit whole, a line of
/// output keeps as much as fits; everything written after the cut is dropped, so the text is
/// always a true start of the line, never one with a hole.
#[derive(Clone, Copy)]
pub struct Clip<const N: usize> {
    bytes: [u8; N],
    len: usize,
    cut: bool,
}

impl<const N: usize> Clip<N> {
    pub const fn new() -> Clip<N> {
        Clip { bytes: [0; N], len: 0, cut: false }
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
}

impl<const N: usize> Default for Clip<N> {
    fn default() -> Clip<N> {
        Clip::new()
    }
}

impl<const N: usize> Put for Clip<N> {
    fn put_str(&mut self, text: &str) {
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

/// A [`List`] taken by value, front first.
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

#[cfg(test)]
mod tests {
    use blaze_text::{Dbg, Put};

    use super::{Clip, List, Text, collect, owned};
    use crate::__bstd_test_text as text;

    /// The cut: a write past the room keeps the longest whole-character start and says so;
    /// later writes are dropped. The control is the text that fits exactly.
    #[test]
    fn a_clip_cuts_at_a_character_and_says_so() {
        let mut fits = Clip::<4>::new();
        fits.put_str("abcd");
        assert_eq!((fits.as_str(), fits.is_cut()), ("abcd", false));
        let mut cut = Clip::<4>::new();
        // `é` is two bytes and would end at byte 5: the cut is before it, at 3.
        cut.put_str("abcé");
        cut.put_str("z");
        assert_eq!((cut.as_str(), cut.is_cut()), ("abc", true));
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
        let mut list = collect([3, 1, 2]);
        list.push(0);
        list.sort();
        assert_eq!(list, [0, 1, 2, 3]);
        list.insert(1, 9);
        assert_eq!(list.remove(0), 0);
        assert_eq!(list, [9, 1, 2, 3]);
        list.retain(|x| *x != 2);
        assert_eq!(list, [9, 1, 3]);
        let mut runs = collect([1, 1, 2, 2, 2, 1]);
        runs.dedup();
        assert_eq!(runs, [1, 2, 1]);
        assert_eq!(collect((0..3).map(|x| x * 2)), [0, 2, 4]);
        assert_eq!(collect([1, 2]).into_iter().collect::<List<_>>(), [1, 2]);
        let empty: List<u8> = List::new();
        assert!(empty.is_empty());
        // Values with a destructor are dropped once each, by the list or by its taker.
        let texts = collect([owned("a"), owned("b")]);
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
}
