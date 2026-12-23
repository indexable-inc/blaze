//! Relative paths (packages/runtime/std.md, "Paths are relative"): a [`Path`] cannot hold
//! a root or `..`, so every open is beneath the [`crate::fs::Dir`] it is joined to. There is no
//! current directory. A path is refused as it is made, with a [`PathError`] naming it and why.

use alloc::{format, borrow::ToOwned, string::String};
use core::fmt;

use blaze_core::FileName;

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
        match validate_relative(input, true, false) {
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


/// A relative path: `/`-separated parts, each non-empty and none `.` or `..`, with no root, no
/// `\` and no NUL.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)] // clone: shared text, no allocation
pub struct Path(FileName);

/// What [`Path::new`] refused.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct PathError {
    pub path: String,
    pub why: PathWhy,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathWhy {
    Empty,
    /// It starts at a root (`/a`) or names a drive (`C:`).
    Rooted,
    /// A part is `..`: it would leave the directory it is joined to.
    Parent,
    /// A part is `.`, or empty (`a//b`, `a/`): one path has one spelling.
    NotCanonical,
    /// A `\` (Windows' other separator) or a NUL.
    Forbidden,
}

impl fmt::Display for PathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "path {:?} {}", self.path, self.why.says())
    }
}

impl core::error::Error for PathError {}

impl PathWhy {
    const fn says(self) -> &'static str {
        match self {
            PathWhy::Empty => "is empty",
            PathWhy::Rooted => "starts at a root: a runtime path is relative to its directory",
            PathWhy::Parent => "has a `..`: a runtime path never leaves its directory",
            PathWhy::NotCanonical => "has a `.` or an empty part: write it as one relative path",
            PathWhy::Forbidden => "has a `\\` or a NUL",
        }
    }
}

/// Only the first seven bytes can matter. The caller counts the stem up to the
/// first dot, omitting spaces immediately before it.
#[blaze::pure]
const fn device_stem(part: &[u8], len: usize) -> bool {
    let [a, b, c, ..] = part else {
        return false;
    };
    let prefix = (a.to_ascii_uppercase(), b.to_ascii_uppercase(), c.to_ascii_uppercase());
    if len == 3 {
        return matches!(prefix, (b'C', b'O', b'N') | (b'P', b'R', b'N') | (b'A', b'U', b'X') | (b'N', b'U', b'L'));
    }
    if matches!(prefix, (b'C', b'O', b'N')) {
        return matches!(
            (len, part),
            (6, [_, _, _, b'I' | b'i', b'N' | b'n', b'$', ..])
            | (7, [_, _, _, b'O' | b'o', b'U' | b'u', b'T' | b't', b'$', ..])
        );
    }
    // Windows also recognizes the superscript digits ¹, ² and ³.
    matches!(prefix, (b'C', b'O', b'M') | (b'L', b'P', b'T'))
        && ((len == 4 && matches!(part, [_, _, _, b'1'..=b'9', ..]))
            || (len == 5 && matches!(part, [_, _, _, 0xc2, 0xb9 | 0xb2 | 0xb3, ..])))
}

/// Shared lexical scan for native paths and portable extraction names.
#[blaze::pure]
const fn validate_relative(raw: &str, portable: bool, parent: bool) -> Result<(), RelPathError> {
    let mut rest = raw.as_bytes();
    if rest.is_empty() {
        return Err(RelPathError::Empty);
    }
    if matches!(rest, [b'/', ..]) || (!cfg!(windows) && !portable && matches!(rest, [_, b':', ..])) {
        return Err(RelPathError::Rooted);
    }
    let mut result = Ok(());
    loop {
        let part = rest;
        let mut last = 0;
        let mut stem = 0;
        let mut extension = false;
        while let Some((&byte, tail)) = rest.split_first() {
            if byte == b'/' {
                break;
            }
            if byte == 0 {
                return Err(RelPathError::Nul);
            }
            if byte == b'\\' {
                return Err(RelPathError::Backslash);
            }
            #[cfg(windows)]
            if !portable && byte == b':' {
                return Err(RelPathError::Colon);
            }
            rest = tail;
            if portable {
                // C1 controls U+0080..=U+009F have a two-byte UTF-8 encoding.
                if byte < 0x20 || byte == 0x7f || (byte == 0xc2 && matches!(tail, [0x80..=0x9f, ..])) {
                    return Err(RelPathError::Control);
                }
                if byte == b':' {
                    return Err(RelPathError::Colon);
                }
                if byte == b'.' {
                    extension = true;
                } else if !extension && byte != b' ' {
                    stem = part.len() - rest.len();
                }
                last = byte;
            }
        }
        // Path reports a forbidden byte anywhere before a malformed part.
        // Retain the first part error while scanning the remaining bytes.
        if result.is_ok() {
            let len = part.len() - rest.len();
            if len == 0 {
                result = Err(RelPathError::EmptySegment);
            } else if len == 1 && matches!(part, [b'.', ..]) {
                result = Err(RelPathError::CurrentDir);
            } else if len == 2 && matches!(part, [b'.', b'.', ..]) && !parent {
                result = Err(RelPathError::ParentDir);
            } else if portable && (last == b'.' || last == b' ') {
                return Err(RelPathError::TrailingDotOrSpace);
            } else if portable && device_stem(part, stem) {
                return Err(RelPathError::Device);
            }
        }
        if portable && result.is_err() {
            return result;
        }
        match rest.split_first() {
            Some((_, tail)) => rest = tail,
            None => return result,
        }
    }
}

/// Why `raw` is no path, if it is not. `parent` lets `..` through, for the test that plants it.
/// A `const fn`, so [`crate::path!`] checks a literal as the crate compiles by the same rule
/// [`Path::new`] checks at run time.
const fn refused(raw: &str, parent: bool) -> Option<PathWhy> {
    match validate_relative(raw, false, parent) {
        Ok(()) => None,
        Err(RelPathError::Empty) => Some(PathWhy::Empty),
        Err(RelPathError::Rooted | RelPathError::Colon) => Some(PathWhy::Rooted),
        Err(RelPathError::ParentDir) => Some(PathWhy::Parent),
        Err(RelPathError::EmptySegment | RelPathError::CurrentDir) => Some(PathWhy::NotCanonical),
        Err(RelPathError::Backslash | RelPathError::Nul | RelPathError::Control
            | RelPathError::Device | RelPathError::TrailingDotOrSpace) => Some(PathWhy::Forbidden),
    }
}

/// Use the native path rule with the diagnostics of `ConstPath`. Its portable
/// restrictions and length limit would reject valid native paths.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn check_literal(raw: &str) {
    use blaze_paths::ConstPathError as Error;

    if let Err(why) = validate_relative(raw, false, false) {
        let error = match why {
            RelPathError::Empty => Error::Empty,
            RelPathError::Rooted if matches!(raw.as_bytes(), [b'/', ..]) => Error::Absolute,
            RelPathError::Rooted => Error::Drive,
            RelPathError::Colon => Error::Colon,
            RelPathError::ParentDir => Error::Parent,
            RelPathError::EmptySegment if matches!(raw.as_bytes(), [.., b'/']) => Error::TrailingSlash,
            RelPathError::EmptySegment => Error::EmptySegment,
            RelPathError::CurrentDir => Error::Current,
            RelPathError::Backslash => Error::Backslash,
            RelPathError::Nul => Error::Nul,
            RelPathError::Control => Error::Control,
            RelPathError::Device => panic!("path contains a reserved device name"),
            RelPathError::TrailingDotOrSpace => Error::TrailingDotOrSpace,
        };
        panic!("{}", error.message());
    }
}

/// A [`Path`] from a string literal, checked as the crate compiles: `path!("data/log")`. A bad
/// literal (`path!("../x")`) is a compile error saying why.
///
/// Legacy transition. Use [`RelPath::new`] with [`Path::from_rel`] for portable paths.
/// Retained temporarily for external callers in `blaze-proc-macro`, `blaze-ctx`, `blaze-cli`,
/// and `blaze-consteval` until migrated in the cross-crate cleanup pass.
#[macro_export]
macro_rules! path {
    ($raw:literal) => {{
        const { $crate::path::Path::literal($raw) }
    }};
}

impl RelPath<'_> {
    /// Appends this name beneath a trusted relative root. Containment is lexical.
    /// Extraction must also prevent symlinks in the destination from redirecting opens.
    pub fn join_under(&self, root: &Path) -> Path {
        root.joined(self.as_str())
    }
}

impl Path {
    /// Converts a compile-time- or runtime-validated [`RelPath`] into an owned [`Path`]
    /// without re-running lexical validation.
    #[blaze::pure(trusted = "blaze_core::FileName::new only allocates an immutable name for a pre-validated relative path")]
    #[blaze::nonblocking(trusted = "blaze_core::FileName::new never blocks")]
    pub fn from_rel(path: RelPath<'_>) -> Path {
        Self::validated(path.as_str())
    }

    /// Borrows the literal's storage. An invalid name panics during constant evaluation.
    #[blaze::literal]
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn literal(raw: &'static str) -> Self {
        check_literal(raw);
        Self(FileName::from_static(raw))
    }

    /// Portable paths and joins of validated components satisfy the driver's lexical rules.
    #[blaze::pure(trusted = "FileName::new only allocates the validated name")]
    #[blaze::nonblocking(trusted = "FileName::new never blocks")]
    fn validated(raw: &str) -> Path {
        match FileName::new(raw) {
            Some(name) => Path(name),
            None => panic!("blaze-core rejected a validated relative path"),
        }
    }

    #[blaze::pure(trusted = "blaze_core::FileName::new only validates UTF-8 bytes and allocates; never blocks, suspends, or mutates ambient state")]
    #[blaze::nonblocking(trusted = "blaze_core::FileName::new never blocks")]
    pub fn new(raw: &str) -> Result<Path, PathError> {
        if let Some(why) = refused(raw, false) {
            // alloc: an error's message.
            return Err(PathError { path: raw.to_owned(), why });
        }
        Ok(Self::validated(raw))
    }

    /// `raw` with `..` let through, for the test that plants [`crate::Plant::LexicalParent`]:
    /// the join must then resolve it by text, which is the bug.
    #[cfg(test)]
    pub(crate) fn with_parents(raw: &str) -> Result<String, PathError> {
        match refused(raw, true) {
            // alloc: an error's message.
            Some(why) => Err(PathError { path: raw.to_owned(), why }),
            // alloc: a test's planted path.
            None => Ok(raw.to_owned()),
        }
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// `self` then `more`: two paths beneath a directory make one beneath it.
    #[blaze::nonblocking]
    pub fn join(&self, more: &Path) -> Path {
        self.joined(more.as_str())
    }

    /// Both callers supply a validated, nonempty relative suffix.
    #[blaze::nonblocking(trusted = "formatting into a String and blaze_core::FileName::new never block")]
    fn joined(&self, more: &str) -> Path {
        // alloc: once per path joined.
        let joined = format!("{}/{more}", self.as_str());
        Self::validated(&joined)
    }

    /// Its `/`-separated parts, in order: each non-empty and none `.` or `..` (what
    /// [`Path::new`] holds), so this is std's `components()` with nothing but normal parts.
    #[blaze::nopanic(trusted = "char::encode_utf8 uses a 4-byte stack buffer for ASCII '/' and never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn parts(&self) -> core::str::Split<'_, char> {
        self.as_str().split('/')
    }

    /// The last part (std's `file_name`): always there, since a path is never empty.
    #[blaze::nopanic(trusted = "str::get returns Option and core::str::is_char_boundary's internal check never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn file_name(&self) -> &str {
        let text = self.as_str();
        rfind_byte(text.as_bytes(), b'/')
            .and_then(|at| at.checked_add(1))
            .and_then(|start| text.get(start..))
            .unwrap_or(text)
    }

    /// The text of the path one part shorter (std's `parent`), `None` for a path of one part:
    /// a relative path's parent is the directory it is joined to, which is no path. The text
    /// is a path by [`Path::new`]'s rule (a prefix of whole parts), and borrowed, so asking
    /// allocates nothing; `Path::new` of it makes one when a caller must own it.
    #[blaze::nopanic(trusted = "str::get returns Option and core::str::is_char_boundary's internal check never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn parent_str(&self) -> Option<&str> {
        let text = self.as_str();
        rfind_byte(text.as_bytes(), b'/').and_then(|at| text.get(..at))
    }

    /// The last part's text after its last `.` (std's `extension`): `None` when it has no `.`,
    /// or its only `.` is its first byte (`.profile` is a name, not an extension).
    #[blaze::nopanic(trusted = "str::get returns Option and core::str::is_char_boundary's internal check never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn extension(&self) -> Option<&str> {
        let name = self.file_name();
        match rfind_byte(name.as_bytes(), b'.') {
            Some(0) | None => None,
            Some(at) => at.checked_add(1).and_then(|start| name.get(start..)),
        }
    }

    /// The last part without its [`Path::extension`] and that `.` (std's `file_stem`).
    #[blaze::nopanic(trusted = "str::get returns Option and core::str::is_char_boundary's internal check never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn file_stem(&self) -> &str {
        let name = self.file_name();
        match rfind_byte(name.as_bytes(), b'.') {
            Some(0) | None => name,
            Some(at) => name.get(..at).unwrap_or(name),
        }
    }

    /// The rest of the path after `base`'s parts, when `base` is its first whole parts (std's
    /// `strip_prefix`): `a/bc` is not beneath `a/b`. `None` when it is not beneath `base`, and
    /// when it is `base` itself (the rest would be empty, which is no path).
    #[blaze::nopanic(trusted = "str::get returns Option and core::str::is_char_boundary's internal check never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn strip_prefix(&self, base: &Path) -> Option<&str> {
        let text = self.as_str();
        let base_bytes = base.as_str().as_bytes();
        if base_bytes.len() > text.len() {
            return None;
        }
        let (head, tail) = text.as_bytes().split_at(base_bytes.len());
        if head != base_bytes || tail.first() != Some(&b'/') {
            return None;
        }
        let start = base_bytes.len().checked_add(1)?;
        text.get(start..)
    }

    /// Whether `base`'s parts are this path's first parts, or all of them (std's
    /// `starts_with`, which compares whole parts too).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn starts_with(&self, base: &Path) -> bool {
        self.as_str() == base.as_str() || self.strip_prefix(base).is_some()
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn name(&self) -> &FileName {
        &self.0
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn of(name: FileName) -> Path {
        Path(name)
    }
}

#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn rfind_byte(bytes: &[u8], needle: u8) -> Option<usize> {
    let mut i = bytes.len();
    while let Some(prev) = i.checked_sub(1) {
        i = prev;
        if bytes.get(i) == Some(&needle) {
            return Some(i);
        }
    }
    None
}

impl fmt::Display for Path {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for Path {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Path({:?})", self.as_str())
    }
}

impl From<RelPath<'_>> for Path {
    #[blaze::pure]
    #[blaze::nonblocking]
    fn from(path: RelPath<'_>) -> Self {
        Self::from_rel(path)
    }
}

impl core::str::FromStr for Path {
    type Err = PathError;

    #[blaze::pure]
    #[blaze::nonblocking]
    fn from_str(raw: &str) -> Result<Self, Self::Err> {
        Self::new(raw)
    }
}

impl TryFrom<&str> for Path {
    type Error = PathError;

    #[blaze::pure]
    #[blaze::nonblocking]
    fn try_from(raw: &str) -> Result<Path, PathError> {
        Path::new(raw)
    }
}

#[cfg(test)]
mod tests {
    use super::{Path, RelPath, RelPathError};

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

    fn path(raw: &str) -> Path {
        crate::test::expect_ok(Path::new(raw))
    }

    #[test]
    fn literal_borrows_its_text_and_obeys_the_native_rule() {
        static BYTES: [u8; 8] = *b"src/\xe8\x91\x89.";
        const RAW: &str = match core::str::from_utf8(&BYTES) {
            Ok(text) => text,
            Err(_) => panic!("invalid test fixture"),
        };
        const SOURCE: Path = Path::literal(RAW);
        const MACRO: Path = crate::path!("src/葉.");
        assert_eq!(SOURCE.as_str().as_ptr(), RAW.as_ptr());
        assert_eq!(SOURCE, path(RAW));
        assert_eq!(SOURCE, MACRO);
    }

    #[test]
    #[should_panic(expected = "ConstPath must be relative (no leading `/`)")]
    fn literal_refuses_a_root() {
        let _ = Path::literal("/etc");
    }

    #[test]
    #[should_panic(expected = "ConstPath cannot contain `..` segment")]
    fn literal_refuses_a_parent() {
        let _ = Path::literal("src/../etc");
    }

    /// The accessors std's `Path` callers move onto. The law: a path is its parent, a `/`, and
    /// its file name; and stem, `.` and extension, when there is one. Each edge is said: a
    /// one-part path has no parent, a leading-dot name no extension, a sibling sharing a
    /// prefix of bytes (`a/bc` and `a/b`) is not beneath.
    #[test]
    fn parts_parent_name_and_extension_rebuild_the_path() {
        for raw in ["a", "a/b", "src/lib.rs", "x/.profile", "x/archive.tar.gz", "d/e/f."] {
            let made = path(raw);
            let name = made.file_name();
            let rebuilt = match made.parent_str() {
                Some(parent) => {
                    assert!(Path::new(parent).is_ok(), "the parent of {raw} is a path");
                    std::format!("{parent}/{name}")
                }
                None => std::string::String::from(name),
            };
            assert_eq!(rebuilt, raw);
            match made.extension() {
                Some(ext) => assert_eq!(std::format!("{}.{ext}", made.file_stem()), name),
                None => assert_eq!(made.file_stem(), name),
            }
            assert_eq!(made.parts().last(), Some(name));
        }
        assert_eq!(path("a").parent_str(), None);
        assert_eq!(path("x/.profile").extension(), None);
        assert_eq!(path("x/archive.tar.gz").extension(), Some("gz"));
        assert_eq!(path("x/archive.tar.gz").file_stem(), "archive.tar");
        assert_eq!(path("d/e/f.").extension(), Some(""));

        assert_eq!(path("a/b/c").strip_prefix(&path("a/b")), Some("c"));
        assert_eq!(path("a/bc").strip_prefix(&path("a/b")), None);
        assert_eq!(path("a/b").strip_prefix(&path("a/b")), None);
        assert!(path("a/b").starts_with(&path("a/b")));
        assert!(path("a/b/c").starts_with(&path("a")));
        assert!(!path("a/bc").starts_with(&path("a/b")));
    }
}
