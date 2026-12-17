//! [`OsString`] and [`PathBuf`] in an allocator, on unix, where an `OsStr` is any bytes.
//!
//! Their bytes are a `blaze_own::Vec<u8, A>`; `std` is named for `OsStr`, `OsStrExt` and `Path`
//! alone, the borrowed forms they deref to: a bridge kept for the callers not yet moved. The
//! forms new code takes are blaze-own's, beside it: `OsString::as_host` gives a
//! [`blaze_own::OsStr`], `PathBuf::as_host_path` a [`blaze_own::HostPath`] and
//! `PathBuf::as_rooted` a [`blaze_own::RootedPath`]; when the last std caller has moved, `Deref`
//! switches to them and std's names go.

use core::alloc::Allocator;
use core::{
    borrow::Borrow,
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    ops::Deref,
};
use std::{ffi::OsStr, os::unix::ffi::OsStrExt, path::Path};

use blaze_own::Vec;

use super::String;

/// A growable `OsStr` in `A`: std's `OsString` with an allocator.
pub struct OsString<A: Allocator> {
    bytes: Vec<u8, A>,
}

impl<A: Allocator> OsString<A> {
    /// An empty one in `alloc`; nothing is allocated until it grows.
    #[inline]
    pub fn new_in(alloc: A) -> OsString<A> {
        OsString { bytes: Vec::new_in(alloc) }
    }

    #[inline]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> OsString<A> {
        OsString { bytes: Vec::with_capacity_in(capacity, alloc) }
    }

    /// A copy of `text` in `alloc`.
    pub fn from_os_str_in(text: impl AsRef<OsStr>, alloc: A) -> OsString<A> {
        let text = text.as_ref().as_bytes();
        let mut bytes = Vec::with_capacity_in(text.len(), alloc);
        bytes.extend_from_slice(text);
        OsString { bytes }
    }

    /// Any bytes: on unix every byte string is an `OsStr`.
    #[inline]
    pub fn from_bytes(bytes: Vec<u8, A>) -> OsString<A> {
        OsString { bytes }
    }

    #[inline]
    pub fn as_os_str(&self) -> &OsStr {
        OsStr::from_bytes(&self.bytes)
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Appends `text`.
    #[inline]
    pub fn push(&mut self, text: impl AsRef<OsStr>) {
        self.bytes.extend_from_slice(text.as_ref().as_bytes());
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.bytes.reserve(additional);
    }

    /// Empties it, keeping its capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    #[inline]
    pub fn allocator(&self) -> &A {
        self.bytes.allocator()
    }

    #[inline]
    pub fn into_bytes(self) -> Vec<u8, A> {
        self.bytes
    }

    /// The same bytes as a path.
    #[inline]
    pub fn into_path_buf(self) -> PathBuf<A> {
        PathBuf { bytes: self.bytes }
    }

    /// The bytes as blaze-own's [`blaze_own::OsStr`], the form new code takes (std's `OsStr`,
    /// which `Deref` still gives, stays for the callers not yet moved). Free.
    #[inline]
    pub fn as_host(&self) -> &blaze_own::OsStr {
        blaze_own::OsStr::from_bytes(&self.bytes)
    }

    /// A copy of `text` in `alloc`; one allocation of its length, panicking with an
    /// `AllocFailure` when refused (as `from_os_str_in`).
    pub fn from_host_in(text: &blaze_own::OsStr, alloc: A) -> OsString<A> {
        let mut bytes = Vec::with_capacity_in(text.len(), alloc);
        bytes.extend_from_slice(text.as_bytes());
        OsString { bytes }
    }

    /// Appends `text`.
    #[inline]
    pub fn push_host(&mut self, text: &blaze_own::OsStr) {
        self.bytes.extend_from_slice(text.as_bytes());
    }
}

impl<A: Allocator> AsRef<blaze_own::OsStr> for OsString<A> {
    fn as_ref(&self) -> &blaze_own::OsStr {
        self.as_host()
    }
}

impl<A: Allocator> AsRef<blaze_own::HostPath> for OsString<A> {
    fn as_ref(&self) -> &blaze_own::HostPath {
        blaze_own::HostPath::from_bytes(&self.bytes)
    }
}

impl<A: Allocator> From<String<A>> for OsString<A> {
    fn from(text: String<A>) -> OsString<A> {
        OsString { bytes: text.into_bytes() }
    }
}

impl<A: Allocator> Deref for OsString<A> {
    type Target = OsStr;

    #[inline]
    fn deref(&self) -> &OsStr {
        self.as_os_str()
    }
}

impl<A: Allocator> AsRef<OsStr> for OsString<A> {
    fn as_ref(&self) -> &OsStr {
        self.as_os_str()
    }
}

impl<A: Allocator> AsRef<Path> for OsString<A> {
    fn as_ref(&self) -> &Path {
        Path::new(self.as_os_str())
    }
}

impl<A: Allocator> Borrow<OsStr> for OsString<A> {
    fn borrow(&self) -> &OsStr {
        self.as_os_str()
    }
}

impl<A: Allocator> fmt::Debug for OsString<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_os_str(), f)
    }
}

impl<A: Allocator + Clone> Clone for OsString<A> {
    fn clone(&self) -> OsString<A> {
        OsString { bytes: self.bytes.clone() }
    }
}

// Equality, order and hash are `OsStr`'s, so `Borrow<OsStr>` holds for maps and sets.

impl<A: Allocator> Hash for OsString<A> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_os_str().hash(state);
    }
}

impl<A: Allocator, B: Allocator> PartialEq<OsString<B>> for OsString<A> {
    #[inline]
    fn eq(&self, other: &OsString<B>) -> bool {
        self.as_os_str() == other.as_os_str()
    }
}

impl<A: Allocator> Eq for OsString<A> {}

impl<A: Allocator> PartialOrd for OsString<A> {
    fn partial_cmp(&self, other: &OsString<A>) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<A: Allocator> Ord for OsString<A> {
    fn cmp(&self, other: &OsString<A>) -> Ordering {
        self.as_os_str().cmp(other.as_os_str())
    }
}

impl<A: Allocator> PartialEq<OsStr> for OsString<A> {
    fn eq(&self, other: &OsStr) -> bool {
        self.as_os_str() == other
    }
}

impl<A: Allocator> PartialEq<&OsStr> for OsString<A> {
    fn eq(&self, other: &&OsStr) -> bool {
        self.as_os_str() == *other
    }
}

impl<A: Allocator> PartialEq<str> for OsString<A> {
    fn eq(&self, other: &str) -> bool {
        self.as_os_str() == other
    }
}

impl<A: Allocator> PartialEq<&str> for OsString<A> {
    fn eq(&self, other: &&str) -> bool {
        self.as_os_str() == *other
    }
}

/// A growable `Path` in `A`: std's `PathBuf` with an allocator, joining as std's does on unix.
pub struct PathBuf<A: Allocator> {
    bytes: Vec<u8, A>,
}

impl<A: Allocator> PathBuf<A> {
    /// An empty path in `alloc`; nothing is allocated until it grows.
    #[inline]
    pub fn new_in(alloc: A) -> PathBuf<A> {
        PathBuf { bytes: Vec::new_in(alloc) }
    }

    #[inline]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> PathBuf<A> {
        PathBuf { bytes: Vec::with_capacity_in(capacity, alloc) }
    }

    /// A copy of `path` in `alloc`.
    pub fn from_path_in(path: impl AsRef<Path>, alloc: A) -> PathBuf<A> {
        let path = path.as_ref().as_os_str().as_bytes();
        let mut bytes = Vec::with_capacity_in(path.len(), alloc);
        bytes.extend_from_slice(path);
        PathBuf { bytes }
    }

    #[inline]
    pub fn as_path(&self) -> &Path {
        Path::new(self.as_os_str())
    }

    #[inline]
    pub fn as_os_str(&self) -> &OsStr {
        OsStr::from_bytes(&self.bytes)
    }

    /// Extends it with `path` as std's `PathBuf::push` does on unix: a `path` with a root
    /// replaces it, and otherwise a `/` goes between unless it already ends in one or is empty.
    pub fn push(&mut self, path: impl AsRef<Path>) {
        self.push_host(blaze_own::HostPath::from_bytes(path.as_ref().as_os_str().as_bytes()));
    }

    /// Cuts it to its parent, as std's `PathBuf::pop` does; false when it has none.
    pub fn pop(&mut self) -> bool {
        match self.as_path().parent().map(|parent| parent.as_os_str().len()) {
            Some(len) => {
                self.bytes.truncate(len);
                true
            }
            None => false,
        }
    }

    /// A copy with `path` pushed, in the same allocator: `Path::join` without the global heap.
    pub fn join(&self, path: impl AsRef<Path>) -> PathBuf<A>
    where
        A: Clone,
    {
        let path = path.as_ref();
        if path.has_root() {
            return PathBuf::from_path_in(path, self.allocator().clone());
        }
        // Each byte slice is at most isize::MAX, so both lengths and one separator
        // fit in usize. The allocator still checks the resulting layout.
        let separator = usize::from(self.bytes.last().is_some_and(|&last| last != b'/'));
        let capacity = self.bytes.len() + separator + path.as_os_str().len();
        let mut out = PathBuf::with_capacity_in(capacity, self.allocator().clone());
        out.bytes.extend_from_slice(&self.bytes);
        out.push(path);
        out
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.bytes.capacity()
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.bytes.reserve(additional);
    }

    /// Empties it, keeping its capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    #[inline]
    pub fn allocator(&self) -> &A {
        self.bytes.allocator()
    }

    #[inline]
    pub fn into_os_string(self) -> OsString<A> {
        OsString { bytes: self.bytes }
    }

    /// The path as blaze-own's [`blaze_own::HostPath`], the form new code takes (std's `Path`,
    /// which `Deref` still gives, stays for the callers not yet moved). Free. Note the two
    /// compare differently: `HostPath` by bytes, std's `Path` (and so this type's `Eq`) by
    /// components, so no `Borrow<HostPath>` is offered.
    #[inline]
    pub fn as_host_path(&self) -> &blaze_own::HostPath {
        blaze_own::HostPath::from_bytes(&self.bytes)
    }

    /// The path as a [`blaze_own::RootedPath`] when it starts at the root, else the refusal
    /// naming it. One byte read.
    #[inline]
    pub fn as_rooted(&self) -> Result<&blaze_own::RootedPath, blaze_own::NotRooted<'_>> {
        blaze_own::RootedPath::new(self.as_host_path())
    }

    /// A copy of `path` in `alloc`; one allocation of its length, panicking with an
    /// `AllocFailure` when refused (as `from_path_in`).
    pub fn from_host_path_in(path: &blaze_own::HostPath, alloc: A) -> PathBuf<A> {
        let mut bytes = Vec::with_capacity_in(path.as_bytes().len(), alloc);
        bytes.extend_from_slice(path.as_bytes());
        PathBuf { bytes }
    }

    /// [`PathBuf::push`] for a [`blaze_own::HostPath`]: a rooted `path` replaces it; otherwise
    /// a `/` goes between unless it already ends in one or is empty.
    pub fn push_host(&mut self, path: &blaze_own::HostPath) {
        let bytes = path.as_bytes();
        // Obtain all room before replacing the old path or appending a separator.
        if path.is_rooted() {
            self.bytes.reserve(bytes.len().saturating_sub(self.bytes.len()));
            self.bytes.clear();
        } else if self.bytes.last().is_some_and(|&last| last != b'/') {
            self.bytes.reserve(bytes.len() + 1);
            self.bytes.push(b'/');
        }
        self.bytes.extend_from_slice(bytes);
    }

    #[inline]
    pub fn into_bytes(self) -> Vec<u8, A> {
        self.bytes
    }
}

impl<A: Allocator> From<String<A>> for PathBuf<A> {
    fn from(text: String<A>) -> PathBuf<A> {
        PathBuf { bytes: text.into_bytes() }
    }
}

impl<A: Allocator> From<OsString<A>> for PathBuf<A> {
    fn from(text: OsString<A>) -> PathBuf<A> {
        text.into_path_buf()
    }
}

impl<A: Allocator> Deref for PathBuf<A> {
    type Target = Path;

    #[inline]
    fn deref(&self) -> &Path {
        self.as_path()
    }
}

impl<A: Allocator> AsRef<Path> for PathBuf<A> {
    fn as_ref(&self) -> &Path {
        self.as_path()
    }
}

impl<A: Allocator> AsRef<OsStr> for PathBuf<A> {
    fn as_ref(&self) -> &OsStr {
        self.as_os_str()
    }
}

impl<A: Allocator> AsRef<blaze_own::HostPath> for PathBuf<A> {
    fn as_ref(&self) -> &blaze_own::HostPath {
        self.as_host_path()
    }
}

impl<A: Allocator> AsRef<blaze_own::OsStr> for PathBuf<A> {
    fn as_ref(&self) -> &blaze_own::OsStr {
        blaze_own::OsStr::from_bytes(&self.bytes)
    }
}

impl<A: Allocator> Borrow<Path> for PathBuf<A> {
    fn borrow(&self) -> &Path {
        self.as_path()
    }
}

impl<A: Allocator> fmt::Debug for PathBuf<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_path(), f)
    }
}

impl<A: Allocator + Clone> Clone for PathBuf<A> {
    fn clone(&self) -> PathBuf<A> {
        PathBuf { bytes: self.bytes.clone() }
    }
}

// Equality, order and hash are `Path`'s (by components, so `a//b` equals `a/b`), so
// `Borrow<Path>` holds for maps and sets.

impl<A: Allocator> Hash for PathBuf<A> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_path().hash(state);
    }
}

impl<A: Allocator, B: Allocator> PartialEq<PathBuf<B>> for PathBuf<A> {
    #[inline]
    fn eq(&self, other: &PathBuf<B>) -> bool {
        self.as_path() == other.as_path()
    }
}

impl<A: Allocator> Eq for PathBuf<A> {}

impl<A: Allocator> PartialOrd for PathBuf<A> {
    fn partial_cmp(&self, other: &PathBuf<A>) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<A: Allocator> Ord for PathBuf<A> {
    fn cmp(&self, other: &PathBuf<A>) -> Ordering {
        self.as_path().cmp(other.as_path())
    }
}

impl<A: Allocator> PartialEq<Path> for PathBuf<A> {
    fn eq(&self, other: &Path) -> bool {
        self.as_path() == other
    }
}

impl<A: Allocator> PartialEq<&Path> for PathBuf<A> {
    fn eq(&self, other: &&Path) -> bool {
        self.as_path() == *other
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{HostPath, Inline, OsStr};

    use super::{OsString, PathBuf};

    /// The blaze-own views see exactly the bytes std's do, and `push_host` joins as `push`:
    /// std's form is the oracle, in an inline buffer (no heap).
    #[test]
    fn host_views_match_the_std_bridge() {
        let buffer = Inline::<256>::new();
        let mut path = PathBuf::from_host_path_in(HostPath::from_text("/a"), &buffer);
        path.push_host(HostPath::from_text("b"));
        let mut theirs = PathBuf::from_path_in("/a", &buffer);
        theirs.push("b");
        assert_eq!(path.as_host_path().as_bytes(), theirs.as_os_str().as_encoded_bytes());
        assert_eq!(path.as_rooted().ok().map(|rooted| rooted.as_bytes()), Some(&b"/a/b"[..]));
        path.push_host(HostPath::from_text("/root"));
        assert_eq!(path.as_host_path().as_bytes(), b"/root");
        let relative = PathBuf::from_host_path_in(HostPath::from_text("x"), &buffer);
        assert!(relative.as_rooted().is_err());

        let mut text = OsString::from_host_in(OsStr::from_bytes(b"k\xff"), &buffer);
        text.push_host(OsStr::from_text("v"));
        assert_eq!(text.as_host().as_bytes(), text.as_os_str().as_encoded_bytes());
        assert_eq!(text.as_host().as_bytes(), b"k\xffv");
    }
}
