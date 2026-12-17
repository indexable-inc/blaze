//! Relative paths (docs/plan/design/std.md, "Paths are relative"): a [`Path`] cannot hold
//! a root or `..`, so every open is beneath the [`crate::fs::Dir`] it is joined to. There is no
//! current directory. A path is refused as it is made, with a [`PathError`] naming it and why.

use alloc::{format, borrow::ToOwned, string::String};
use core::fmt;

use blaze_core::FileName;

/// A relative path: `/`-separated parts, each non-empty and none `.` or `..`, with no root, no
/// `\` and no NUL.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)] // clone: a refcount, no allocation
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
            PathWhy::Rooted => "starts at a root: a bstd path is relative to its directory",
            PathWhy::Parent => "has a `..`: a bstd path never leaves its directory",
            PathWhy::NotCanonical => "has a `.` or an empty part: write it as one relative path",
            PathWhy::Forbidden => "has a `\\` or a NUL",
        }
    }
}

/// Why `raw` is no path, if it is not. `parent` lets `..` through, for the test that plants it.
/// A `const fn`, so [`crate::path!`] checks a literal as the crate compiles by the same rule
/// [`Path::new`] checks at run time.
const fn refused(raw: &str, parent: bool) -> Option<PathWhy> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() {
        return Some(PathWhy::Empty);
    }
    if bytes[0] == b'/' || (bytes.len() > 1 && bytes[1] == b':') {
        return Some(PathWhy::Rooted);
    }
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] == b'\\' || bytes[at] == 0 {
            return Some(PathWhy::Forbidden);
        }
        at += 1;
    }
    // Each `/`-separated part, from `start` to the separator (or the end) at `at`.
    let (mut start, mut at) = (0, 0);
    while at <= bytes.len() {
        if at == bytes.len() || bytes[at] == b'/' {
            let len = at - start;
            if len == 2 && bytes[start] == b'.' && bytes[start + 1] == b'.' {
                if !parent {
                    return Some(PathWhy::Parent);
                }
            } else if len == 0 || (len == 1 && bytes[start] == b'.') {
                return Some(PathWhy::NotCanonical);
            }
            start = at + 1;
        }
        at += 1;
    }
    None
}

/// [`Path::new`]'s check, as a compile-time panic: what [`crate::path!`] evaluates in a
/// `const`.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn check_literal(raw: &str) {
    if let Some(why) = refused(raw, false) {
        panic!("{}", why.says());
    }
}

/// A [`Path`] from a string literal, checked as the crate compiles: `path!("data/log")`. A bad
/// literal (`path!("../x")`) is a compile error saying why.
#[macro_export]
macro_rules! path {
    ($raw:literal) => {{
        const _: () = $crate::path::check_literal($raw);
        $crate::path::Path::new($raw).expect("a path! literal was checked as the crate compiled")
    }};
}

impl Path {
    #[blaze::pure(trusted = "blaze_core::FileName::new only validates UTF-8 bytes and allocates; never blocks, suspends, or mutates ambient state")]
    #[blaze::nonblocking(trusted = "blaze_core::FileName::new never blocks")]
    pub fn new(raw: &str) -> Result<Path, PathError> {
        if let Some(why) = refused(raw, false) {
            // alloc: an error's message.
            return Err(PathError { path: raw.to_owned(), why });
        }
        let name = FileName::new(raw).expect("a path is a name of blaze-core's");
        Ok(Path(name))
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
    #[blaze::nonblocking(trusted = "formatting into a String and blaze_core::FileName::new never block")]
    pub fn join(&self, more: &Path) -> Path {
        // alloc: once per path joined.
        let joined = format!("{}/{}", self.as_str(), more.as_str());
        Path(FileName::new(&joined).expect("two paths joined are a path"))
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
    use super::Path;

    fn path(raw: &str) -> Path {
        Path::new(raw).expect("a path")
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
