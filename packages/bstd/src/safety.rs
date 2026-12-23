//! Checked values, relative source spans, slice operations, deterministic map traversal,
//! bounded recursion, wire reads, portable relative paths, secrets, atomic publication,
//! scoped cleanup, retries, key runs, terminal text, site links and LEB128.
//!
//! Before allocating, pass the minimum encoded element size to [`WireSlice::checked_reserve_count`].
//! Bound recursive reads with [`Depth`]. Send [`Url::as_str`] over the wire. Display hides
//! credentials, queries and fragments. Escape markup separately.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::num::NonZeroUsize;

mod control;
mod entries;
mod leb;
mod narrow;
mod slice;
mod span;
mod term;
mod url;
mod wire;

pub use control::{KeyRuns, ScopeGuard, eintr_retry, key_runs};
pub use entries::sorted_entries;
pub use leb::{CheckedLeb128, decode_sleb128, decode_uleb128, encode_sleb128, encode_uleb128};
pub use narrow::IntNarrowExt;
pub use slice::{LenMismatch, SliceSafeExt};
pub use span::{FileOffset, RelSpan};
pub use term::{SanitizedTermIter, SanitizedTermStr, sanitize_term_str, truncate_utf8};
pub use url::{Url, UrlError};
pub use wire::WireSlice;

pub use crate::sync::{MonotonicCounter, PublishedBool, PublishedU64, PublishedUsize};

/// Fixed-size secret bytes with redacted debug output and volatile erasure on drop.
/// Compare with [`Secret::ct_eq`] and borrow the bytes explicitly with [`Secret::expose`].
pub use crate::secret::SecretBytes as Secret;

/// A borrowed, slash-separated extraction name. Every segment is nonempty and
/// normal. Drive names, alternate streams, device stems and ambiguous Windows
/// suffixes are refused even on Unix. Validation is lexical and does no I/O.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RelPath<'a>(&'a str);

/// The reason a borrowed name cannot be used beneath a directory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelPathError {
    Empty,
    Rooted,
    Backslash,
    Nul,
    Control,
    /// Includes drive-relative paths and alternate data streams.
    Colon,
    EmptySegment,
    CurrentDir,
    ParentDir,
    /// Windows may strip these characters during name resolution.
    TrailingDotOrSpace,
    /// Reserved even with an extension or spaces before the extension.
    Device,
}

impl fmt::Display for RelPathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Empty => "path is empty",
            Self::Rooted => "path starts with a slash",
            Self::Backslash => "path contains a backslash",
            Self::Nul => "path contains NUL",
            Self::Control => "path contains a control character",
            Self::Colon => "path contains a drive prefix or colon",
            Self::EmptySegment => "path contains an empty segment",
            Self::CurrentDir => "path contains a current directory segment",
            Self::ParentDir => "path contains a parent directory segment",
            Self::TrailingDotOrSpace => "path segment ends in a dot or space",
            Self::Device => "path segment names a reserved Windows device",
        })
    }
}

impl core::error::Error for RelPathError {}

impl<'a> RelPath<'a> {
    /// Validate in one pass without allocating or normalizing the input.
    #[blaze::pure]
    pub const fn parse(input: &'a str) -> Result<Self, RelPathError> {
        match crate::path::validate_relative(input, true, false) {
            Ok(()) => Ok(Self(input)),
            Err(error) => Err(error),
        }
    }

    #[blaze::pure]
    pub const fn as_str(&self) -> &'a str {
        self.0
    }

    pub fn segments(&self) -> core::str::Split<'a, char> {
        self.0.split('/')
    }
}

impl RelPath<'static> {
    /// Validates a path literal. Invalid paths panic, so use a constant for compile-time
    /// checking and [`RelPath::parse`] for runtime input.
    #[blaze::pure]
    #[track_caller]
    pub const fn new(input: &'static str) -> Self {
        match Self::parse(input) {
            Ok(path) => path,
            Err(_) => panic!("invalid RelPath literal"),
        }
    }
}

impl<'a> TryFrom<&'a str> for RelPath<'a> {
    type Error = RelPathError;

    #[blaze::pure]
    fn try_from(input: &'a str) -> Result<Self, Self::Error> {
        Self::parse(input)
    }
}

impl AsRef<str> for RelPath<'_> {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for RelPath<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// A nonzero power of two, in bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Align(NonZeroUsize);

impl Align {
    #[blaze::pure]
    pub const fn new(bytes: usize) -> Option<Self> {
        match NonZeroUsize::new(bytes) {
            Some(n) if bytes.is_power_of_two() => Some(Self(n)),
            Some(_) | None => None,
        }
    }

    #[blaze::pure]
    pub const fn from_pow2_shift(shift: u32) -> Option<Self> {
        match 1usize.checked_shl(shift) {
            Some(bytes) => Self::new(bytes),
            None => None,
        }
    }

    #[blaze::pure]
    pub const fn get(self) -> usize {
        self.0.get()
    }

    #[blaze::pure]
    pub const fn is_aligned(self, value: usize) -> bool {
        self.down(value) == value
    }

    /// The least aligned value at or above `value`, if representable.
    #[blaze::pure]
    pub const fn checked_up(self, value: usize) -> Option<usize> {
        match value.checked_add(self.get() - 1) {
            Some(top) => Some(self.down(top)),
            None => None,
        }
    }

    #[blaze::pure]
    pub const fn down(self, value: usize) -> usize {
        value & !(self.get() - 1)
    }
}

// Use bits for zero normalization, equality and ordering so that even a target
// configured to flush subnormal operands to zero agrees with the hash.
/// A finite float with one representation for zero, suitable for ordered and hashed keys.
#[derive(Debug, Clone, Copy, Default)]
pub struct FiniteF32(f32);

impl FiniteF32 {
    #[blaze::pure]
    pub fn new(v: f32) -> Option<Self> {
        if !v.is_finite() {
            return None;
        }
        Some(Self(if v.to_bits() == (-0.0f32).to_bits() { 0.0 } else { v }))
    }

    #[blaze::pure]
    pub const fn get(self) -> f32 {
        self.0
    }
}

impl PartialEq for FiniteF32 {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for FiniteF32 {}

impl Ord for FiniteF32 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

impl PartialOrd for FiniteF32 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for FiniteF32 {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}

impl fmt::Display for FiniteF32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// A finite float with one representation for zero, suitable for ordered and hashed keys.
#[derive(Debug, Clone, Copy, Default)]
pub struct FiniteF64(f64);

impl FiniteF64 {
    #[blaze::pure]
    pub fn new(v: f64) -> Option<Self> {
        if !v.is_finite() {
            return None;
        }
        Some(Self(if v.to_bits() == (-0.0f64).to_bits() { 0.0 } else { v }))
    }

    #[blaze::pure]
    pub const fn get(self) -> f64 {
        self.0
    }
}

impl PartialEq for FiniteF64 {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for FiniteF64 {}

impl Ord for FiniteF64 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

impl PartialOrd for FiniteF64 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for FiniteF64 {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}

impl fmt::Display for FiniteF64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Depth along one recursion path. Pass a child to each recursive call and reuse
/// the parent for siblings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Depth<const MAX: u16>(u16);

/// Descending would exceed the inclusive recursion limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DepthExceeded {
    pub limit: u16,
}

impl fmt::Display for DepthExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "recursion depth would exceed {}", self.limit)
    }
}

impl core::error::Error for DepthExceeded {}

impl<const MAX: u16> Depth<MAX> {
    #[blaze::pure]
    pub const fn root() -> Self {
        Self(0)
    }

    #[blaze::pure]
    pub const fn current(self) -> u16 {
        self.0
    }

    #[blaze::pure]
    pub const fn remaining(self) -> u16 {
        MAX - self.0
    }

    #[blaze::pure]
    pub const fn descend(self) -> Result<Self, DepthExceeded> {
        if self.0 < MAX {
            Ok(Self(self.0 + 1))
        } else {
            Err(DepthExceeded { limit: MAX })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Align, CheckedLeb128, Depth, DepthExceeded, FiniteF32, FiniteF64, KeyRuns, RelPath,
        RelPathError, ScopeGuard, Secret, Url, UrlError, decode_sleb128, decode_uleb128,
        eintr_retry, encode_sleb128, encode_uleb128, key_runs, sanitize_term_str, truncate_utf8,
    };
    use core::cell::Cell;
    use core::cmp::Ordering;
    use core::fmt;
    use core::hash::{Hash, Hasher};

    #[test]
    fn guard_cleans_up_the_final_value_once_unless_defused() {
        let total = Cell::new(0);
        let record = |value| total.set(total.get() + value);
        {
            let mut guard = ScopeGuard::new(2, record);
            *guard += 3;
            assert_eq!(*guard, 5);
            assert_eq!(total.get(), 0);
        }
        assert_eq!(total.get(), 5);
        let guard = ScopeGuard::new(Cell::new(7), |value| record(value.get()));
        assert_eq!(guard.defuse().into_inner(), 7);
        assert_eq!(total.get(), 5);
    }

    #[test]
    fn retry_counts_the_first_call_and_returns_the_last_result() {
        for (budget, expected) in [(0, 1), (1, 1), (3, 3)] {
            let mut calls = 0;
            let result = eintr_retry(
                budget,
                || {
                    calls += 1;
                    Err::<(), _>(calls)
                },
                |_| true,
            );
            assert_eq!(result, Err(expected));
            assert_eq!(calls, expected);
        }
        for terminal in [Ok(42), Err("permanent")] {
            let mut calls = 0;
            let result = eintr_retry(
                4,
                || {
                    calls += 1;
                    if calls == 1 { Err("interrupted") } else { terminal }
                },
                |err| *err == "interrupted",
            );
            assert_eq!(result, terminal);
            assert_eq!(calls, 2);
        }
    }

    #[test]
    fn runs_cache_borrowed_keys_across_boundaries() {
        fn fused(_: &impl core::iter::FusedIterator) {}
        let mut empty = KeyRuns::new(&[], |n: &u8| *n);
        fused(&empty);
        assert_eq!(empty.next(), None);
        let singleton = [7u8];
        let mut one = key_runs(&singleton, |n| Cell::new(*n));
        fused(&one);
        assert_eq!(one.next(), Some(singleton.as_slice()));
        assert_eq!(one.next(), None);
        let rows = [(1, 'a'), (1, 'b'), (2, 'c'), (3, 'd'), (3, 'e')];
        let calls = Cell::new(0);
        let mut runs = key_runs(&rows, |row| {
            calls.set(calls.get() + 1);
            &row.0
        });
        assert_eq!(runs.next(), rows.get(..2));
        assert_eq!(runs.next(), rows.get(2..3));
        assert_eq!(runs.next(), rows.get(3..));
        assert_eq!(runs.next(), None);
        assert_eq!(runs.next(), None);
        assert_eq!(calls.get(), rows.len());
    }

    #[test]
    fn utf8_prefix_stops_before_partial_scalars() {
        let text = "aé日🦀";
        for limit in 0..=text.len() {
            let prefix = truncate_utf8(text, limit);
            assert!(text.starts_with(prefix));
            assert!(prefix.len() <= limit);
            assert!((prefix.len() + 1..=limit).all(|end| !text.is_char_boundary(end)));
        }
        assert_eq!(truncate_utf8(text, usize::MAX), text);
        assert_eq!(truncate_utf8("", 1), "");
    }

    #[test]
    fn terminal_display_and_iteration_remove_controls_and_escape_payloads() {
        for (raw, expected) in [
            ("", ""),
            ("a\0\t\r\n\x1f\x7f\u{80}\u{99}日", "a日"),
            ("\x1b[31mred\u{9b}0m", "red"),
            ("\x1b[3\n1mred", "red"),
            ("\x1b\n]title\x07visible", "visible"),
            ("\x1b\x7f[31mred", "red"),
            ("\x1b(\0Bvisible", "visible"),
            ("\x1b[ 1mvisible", "visible"),
            ("\x1b\x18[31mvisible", "[31mvisible"),
            ("\x1b日", "日"),
            ("\u{9d}title\x07visible", "visible"),
            ("x\x1b]title\x07y\u{9d}hidden\u{9c}z", "xyz"),
            ("\x1b]8;;url\x1b\\link\x1b]8;;\x1b\\", "link"),
            ("a\x1b7b\x1b8c\x1b(Bd", "abcd"),
            ("a\x1bP1\x07more\x1b\\b\x1bX2\u{9c}c\x1b^3\u{9c}d\x1b_4\u{9c}e", "abcde"),
            ("\u{90}d\u{9c}\u{98}s\u{9c}\u{9e}p\u{9c}\u{9f}a\x1b\\é", "é"),
            ("a\x1b[12;3", "a"),
            ("b\x1b]unfinished", "b"),
            ("c\u{90}unfinished", "c"),
            ("d\x1b", "d"),
        ] {
            let clean = sanitize_term_str(raw);
            assert!(clean.iter().eq(expected.chars()), "{raw:?}");
            assert_eq!(format!("{clean}"), expected, "{raw:?}");
        }
    }

    #[test]
    fn bel_ends_dcs_only_for_ansi_segments() {
        use crate::ansi::Segment;

        let raw = "\x1bPdata\x07tail";
        assert!(crate::ansi::segments(raw).eq([
            Segment::Escape("\x1bPdata\x07"),
            Segment::Text("tail"),
        ]));
        assert_eq!(sanitize_term_str(raw).iter().next(), None);
    }

    #[test]
    fn site_urls_preserve_local_colons_and_check_web_authorities() -> Result<(), UrlError> {
        for raw in [
            "", "#chapter:2", "?q=file:", "/docs/a:b", "../é", "notes here",
            "HTTPS://ix.dev", "mailto:team@example.org",
            "tel:+123", "notes%20here", "\u{feff}relative",
        ] {
            let url = Url::parse(raw)?;
            assert_eq!(url.as_str(), raw);
            assert_eq!(Some(format!("{url}").as_str()), raw.split(['?', '#']).next());
        }
        let web = Url::parse("http://host?q=1&b=2")?;
        assert_eq!(web.as_str(), "http://host?q=1&b=2");
        assert_eq!(format!("{web}"), "http://host");
        for raw in [
            "//host", "/\\host", "\\\\host", " /path", "end\u{2003}", "a\0b", "a\x7fb",
            "a\u{9f}b", "JaVaScRiPt:x", "java\nscript:x", "VbScript:x", "data:x",
            "FiLe:///a", "a&colon;b", "a&#58b", "%00", "%0d", "%1A", "%7F", "%5c",
            "http:///a", "https:a", "https://", "http://a b/", "http://?q",
        ] {
            assert!(Url::parse(raw).is_err(), "{raw:?}");
        }
        Ok(())
    }

    #[test]
    fn leb_known_vectors_extremes_and_short_buffers() {
        let mut bytes = [0; 10];
        assert_eq!(CheckedLeb128::encode_uleb128(624485, &mut bytes), Some(3));
        assert!(bytes.starts_with(&[0xe5, 0x8e, 0x26]));
        assert_eq!(decode_uleb128(&bytes), Some((624485, 3)));
        assert_eq!(CheckedLeb128::encode_sleb128(-624485, &mut bytes), Some(3));
        assert!(bytes.starts_with(&[0x9b, 0xf1, 0x59]));
        assert_eq!(decode_sleb128(&bytes), Some((-624485, 3)));
        for (value, len) in [(0, 1), (1, 1), (127, 1), (128, 2), (u64::MAX, 10)] {
            let exact = bytes.get_mut(..len).expect("valid encoding length");
            assert_eq!(encode_uleb128(value, exact), Some(len));
            assert_eq!(CheckedLeb128::decode_uleb128(exact), Some((value, len)));
        }
        for (value, len) in [
            (i64::MIN, 10), (-65, 2), (-64, 1), (-1, 1), (0, 1), (1, 1),
            (63, 1), (64, 2), (127, 2), (128, 2), (i64::MAX, 10),
        ] {
            let exact = bytes.get_mut(..len).expect("valid encoding length");
            assert_eq!(encode_sleb128(value, exact), Some(len));
            assert_eq!(CheckedLeb128::decode_sleb128(exact), Some((value, len)));
        }
        let mut short = [0x55; 9];
        assert_eq!(encode_uleb128(u64::MAX, &mut short), None);
        assert_eq!(encode_sleb128(i64::MIN, &mut short), None);
        assert_eq!(short, [0x55; 9]);
    }

    #[test]
    fn leb_rejects_truncation_and_checks_every_tenth_byte() {
        let mut bytes = [0x80; 10];
        for len in 0..10 {
            let input = bytes.get(..len).expect("short prefix");
            assert_eq!(decode_uleb128(input), None);
            assert_eq!(decode_sleb128(input), None);
        }
        for last in 0..=u8::MAX {
            *bytes.last_mut().expect("ten bytes") = last;
            let unsigned = (last <= 1).then_some((u64::from(last) << 63, 10));
            let signed = match last {
                0 => Some((0, 10)),
                0x7f => Some((i64::MIN, 10)),
                1..=0x7e | 0x80..=0xff => None,
            };
            assert_eq!(decode_uleb128(&bytes), unsigned, "{last}");
            assert_eq!(decode_sleb128(&bytes), signed, "{last}");
        }
    }

    #[test]
    fn portable_paths_borrow_segments_and_join_beneath_a_path() -> Result<(), RelPathError> {
        for raw in [
            "a", "a/b/c.txt", "foo.bar/baz_1-2", "con_file", "my.con", "com0",
            "com10", "lpt0", "lpt10", ".profile", "a..b", "résumé/日本語",
        ] {
            let path = crate::RelPath::try_from(raw)?;
            assert_eq!(path.as_str(), raw);
            assert_eq!(path.as_ref(), raw);
            assert_eq!(format!("{path}"), raw);
            assert_eq!(path.join_under(&crate::path!("cache/tree")).as_str(), format!("cache/tree/{raw}"));
        }
        let mut parts = crate::path::RelPath::parse("a/b/c.txt")?.segments();
        assert_eq!(parts.next(), Some("a"));
        assert_eq!(parts.next_back(), Some("c.txt"));
        assert_eq!(parts.next(), Some("b"));
        assert_eq!(parts.next(), None);
        Ok(())
    }

    #[test]
    fn portable_paths_reject_ambiguous_or_escaping_names() {
        use RelPathError::{
            Backslash, Colon, Control, CurrentDir, Empty, EmptySegment, Nul, ParentDir, Rooted,
            TrailingDotOrSpace,
        };
        for (raw, why) in [
            ("", Empty), ("/a", Rooted), ("//server/share", Rooted),
            (r"\a", Backslash), (r"\\server\share", Backslash), (r"a\b", Backslash),
            (r"\\?\C:\file", Backslash), (r"\\.\C:\file", Backslash),
            ("a/", EmptySegment), ("a//b", EmptySegment),
            (".", CurrentDir), ("./a", CurrentDir), ("a/./b", CurrentDir), ("a/.", CurrentDir),
            ("..", ParentDir), ("../a", ParentDir), ("a/../b", ParentDir), ("a/..", ParentDir),
            ("C:foo", Colon), ("c:/foo", Colon), ("Z:", Colon), ("dir/a:stream", Colon),
            ("a\0b", Nul), ("a\x7fb", Control), ("a./b", TrailingDotOrSpace),
            ("a/b ", TrailingDotOrSpace), (".. /x", TrailingDotOrSpace),
        ] {
            assert_eq!(RelPath::parse(raw), Err(why), "{raw:?}");
        }
        for byte in (1u8..=31).chain(0x80..=0x9f) {
            let raw = format!("a{}b", char::from(byte));
            assert_eq!(RelPath::parse(&raw), Err(Control), "{raw:?}");
        }
    }

    #[test]
    fn lexical_join_requires_a_root_and_a_checked_suffix() {
        assert!(crate::path::Path::new("").is_err());
        let root = crate::path!("tree");
        for suffix in ["", "/abs", "../outside", "a/..", "a\\b", "a\0b", "C:/file"] {
            assert!(RelPath::parse(suffix).map(|path| path.join_under(&root)).is_err());
        }
        let suffix = RelPath::new("link/a\u{a0}b");
        assert_eq!(suffix.join_under(&root).as_str(), "tree/link/a\u{a0}b");
    }

    #[test]
    fn device_stems_are_reserved_in_every_segment() {
        for raw in [
            "CON", "PRN", "AUX", "NUL", "con", "PrN", "con.txt", "CON .txt",
            "nul.tar.gz", "dir/aux.rs", "dir/NuL  .ext/file", "Com¹", "lpt².txt", "COM³",
            "CONIN$", "dir/cOnOuT$.txt", "ConIn$ .txt", "conout$",
        ] {
            assert_eq!(RelPath::parse(raw), Err(RelPathError::Device), "{raw}");
        }
        for digit in 1..=9 {
            for prefix in ["COM", "LPT", "cOm", "lPt"] {
                let name = format!("{prefix}{digit}");
                let nested = format!("dir/{name}.txt/sub");
                for raw in [name.as_str(), nested.as_str()] {
                    assert_eq!(RelPath::parse(raw), Err(RelPathError::Device), "{raw}");
                }
            }
        }
    }

    #[test]
    fn secrets_redact_compare_and_wipe_in_place() {
        let mut key = crate::Secret::new([1, 2, 3, 4, 5]);
        assert_eq!(format!("{key:?}"), "[REDACTED]");
        assert_eq!(format!("{key:#?}"), "[REDACTED]");
        assert_eq!(key.expose(), &[1, 2, 3, 4, 5]);
        assert!(key.ct_eq(&Secret::new([1, 2, 3, 4, 5])));
        for bytes in [[0, 2, 3, 4, 5], [1, 2, 0, 4, 5], [1, 2, 3, 4, 0]] {
            assert!(!key.ct_eq(&Secret::new(bytes)));
        }
        assert!(Secret::<0>::new([]).ct_eq(&Secret::new([])));
        key.zeroize_now();
        assert_eq!(key.expose(), &[0; 5]);
    }

    #[test]
    fn alignment_accepts_exactly_powers_of_two() {
        for invalid in [0, 3, 6, usize::MAX] {
            assert_eq!(Align::new(invalid), None);
        }
        for shift in 0..usize::BITS {
            let bytes = 1usize << shift;
            let align = Align::from_pow2_shift(shift).expect("representable power");
            assert_eq!(align.get(), bytes);
            assert_eq!(Align::new(bytes), Some(align));
            assert_eq!(align.checked_up(0), Some(0));
            assert_eq!(align.checked_up(1), Some(bytes));
            let last = usize::MAX - (bytes - 1);
            assert!(align.is_aligned(last));
            assert_eq!(align.is_aligned(usize::MAX), bytes == 1);
            assert_eq!(align.down(usize::MAX), last);
            assert_eq!(align.checked_up(last), Some(last));
            if bytes > 1 {
                assert_eq!(align.checked_up(last + 1), None);
                assert_eq!(align.checked_up(usize::MAX), None);
            }
        }
        assert_eq!(Align::from_pow2_shift(usize::BITS), None);
        assert_eq!(Align::from_pow2_shift(u32::MAX), None);
    }

    #[test]
    fn aligned_size_must_still_fit_the_layout_limit() {
        let top = 1usize << (usize::BITS - 1);
        let align = Align::new(top).expect("highest power of two");
        assert_eq!(align.checked_up(1), Some(top));
        assert!(core::alloc::Layout::from_size_align(0, align.get()).is_ok());
        assert!(core::alloc::Layout::from_size_align(1, align.get()).is_err());
    }

    #[test]
    fn alignment_rounds_in_both_directions() {
        let a = Align::new(8).expect("power of two");
        assert!(a.is_aligned(16));
        assert!(!a.is_aligned(17));
        assert_eq!(a.down(17), 16);
        assert_eq!(a.checked_up(16), Some(16));
        assert_eq!(a.checked_up(17), Some(24));
    }

    // Record the exact bytes of a single 32- or 64-bit hash input.
    struct Bits(u64);

    impl Hasher for Bits {
        fn write(&mut self, bytes: &[u8]) {
            for &byte in bytes {
                self.0 = (self.0 << 8) | u64::from(byte);
            }
        }

        fn finish(&self) -> u64 {
            self.0
        }
    }

    fn hash(value: impl Hash) -> u64 {
        let mut bits = Bits(0);
        value.hash(&mut bits);
        bits.finish()
    }

    fn finite_keys<F: Copy, K: Copy + Default + fmt::Debug + Hash + Ord, B: Eq + fmt::Debug + Hash>(
        new: fn(F) -> Option<K>,
        get: fn(K) -> F,
        bits: fn(F) -> B,
        invalid: &[F],
        zeros: [F; 2],
        ordered: &[F],
    ) {
        for &value in invalid {
            assert_eq!(new(value), None);
        }
        let [positive, negative] = zeros;
        let zero = new(positive).expect("zero");
        let neg_zero = new(negative).expect("negative zero");
        assert_eq!(bits(get(neg_zero)), bits(positive));
        assert_eq!(zero, K::default());
        assert_eq!(neg_zero, zero);
        assert_eq!(neg_zero.cmp(&zero), Ordering::Equal);
        assert_eq!(hash(neg_zero), hash(zero));

        let mut previous = None;
        for &value in ordered {
            let key = new(value).expect("finite");
            assert_eq!(bits(get(key)), bits(value));
            assert_eq!(hash(key), hash(bits(value)));
            if let Some(prev) = previous {
                assert!(prev < key);
                assert_eq!(key.cmp(&prev), Ordering::Greater);
            }
            previous = Some(key);
        }
    }

    #[test]
    fn finite_f32_keys() {
        let tiny = f32::from_bits(1);
        let signaling = f32::from_bits(f32::INFINITY.to_bits() | 1);
        finite_keys(
            FiniteF32::new, FiniteF32::get, f32::to_bits,
            &[f32::NAN, signaling, f32::INFINITY, f32::NEG_INFINITY, f32::MAX * 2.0],
            [0.0, -0.0],
            &[f32::MIN, -1.0, -tiny, 0.0, tiny, 1.0, f32::MAX],
        );
    }

    #[test]
    fn finite_f64_keys() {
        let tiny = f64::from_bits(1);
        let signaling = f64::from_bits(f64::INFINITY.to_bits() | 1);
        finite_keys(
            FiniteF64::new, FiniteF64::get, f64::to_bits,
            &[f64::NAN, signaling, f64::INFINITY, f64::NEG_INFINITY, f64::MAX * 2.0],
            [0.0, -0.0],
            &[f64::MIN, -1.0, -tiny, 0.0, tiny, 1.0, f64::MAX],
        );
    }

    fn depth_path<const MAX: u16>() {
        let mut depth = Depth::<MAX>::root();
        for level in 0..MAX {
            assert_eq!(depth.current(), level);
            assert_eq!(depth.remaining(), MAX - level);
            depth = depth.descend().expect("below limit");
        }
        assert_eq!(depth.current(), MAX);
        assert_eq!(depth.remaining(), 0);
        assert_eq!(depth.descend(), Err(DepthExceeded { limit: MAX }));
    }

    #[test]
    fn rel_path_new_validates_at_compile_time() {
        const REL: RelPath<'static> = RelPath::new("src/lib.rs");
        const ERR_PARENT: Result<RelPath<'static>, RelPathError> = RelPath::parse("../escape");
        const ERR_WIN: Result<RelPath<'static>, RelPathError> = RelPath::parse("CON.txt");
        assert_eq!(REL.as_str(), "src/lib.rs");
        assert_eq!(ERR_PARENT, Err(RelPathError::ParentDir));
        assert_eq!(ERR_WIN, Err(RelPathError::Device));
        assert_eq!(crate::path::Path::from_rel(REL).as_str(), "src/lib.rs");
        assert_eq!("src/lib.rs".parse::<crate::path::Path>(), Ok(REL.into()));
        assert_eq!(RelPath::try_from("../escape"), ERR_PARENT);
        assert_eq!("../escape".parse::<crate::path::Path>(), crate::path::Path::new("../escape"));
    }

    #[test]
    fn depth_stops_at_the_limit_without_wrapping() {
        depth_path::<0>();
        depth_path::<3>();
        depth_path::<{ u16::MAX }>();
        let parent = Depth::<1>::root();
        let child = parent.descend().expect("first child");
        assert_eq!(child.descend(), Err(DepthExceeded { limit: 1 }));
        assert_eq!(parent.descend(), Ok(child));
        assert_eq!(parent.remaining(), 1);
    }
}
