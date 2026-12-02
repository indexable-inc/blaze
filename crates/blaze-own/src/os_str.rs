//! Text as the host spells it, below bstd: [`OsStr`] (any bytes) and the two path views over it,
//! [`HostPath`] (a path as the host spells it: rooted or not, `..` and all) and [`RootedPath`]
//! (a [`HostPath`] proven to start at the root). bstd's own `Path` (`blaze_std::path::Path`) is
//! the third and the strict one: relative, beneath a `Dir`, no `..`; these are for the edges of a
//! program that meet the host's names (arguments, the environment, a file a person names, a
//! sandbox's scratch folder) and for code below bstd, which has no `Dir` to be beneath.
//!
//! | type | holds | made by | refuses |
//! |---|---|---|---|
//! | [`OsStr`] | any bytes | [`OsStr::from_bytes`], [`OsStr::from_text`] | nothing |
//! | [`HostPath`] | any bytes, read as `/`-separated parts | [`HostPath::from_os_str`], [`HostPath::from_bytes`] | nothing |
//! | [`RootedPath`] | a [`HostPath`] whose first byte is `/` | [`RootedPath::new`] | [`NotRooted`] |
//!
//! On unix an OS string is any bytes, which is what these hold on every target: the bytes a
//! syscall takes and gives. (On Windows std's `OsStr` is WTF-8 inside; a Windows driver converts
//! at its edge in blaze-sys, so this type does not change its meaning by target.)
//!
//! All three are unsized views (`#[repr(transparent)]` over `[u8]`), borrowed and never
//! allocated: making one is a cast, free. Owners are blaze-mem's `OsString<A>` and `PathBuf<A>`.
//! Text out is blaze-text's `Show` for [`OsStr`] (lossy: each run of bytes that is not UTF-8
//! becomes one U+FFFD, as std's `to_string_lossy`), written through [`OsStr::utf8_chunks`]; no
//! `core::fmt`.

use core::str::{self, Utf8Chunks};

/// Any bytes, as the host spells a name or a value: std's `OsStr` on unix. Unsized; borrowed as
/// `&OsStr`, made from bytes or text at no cost.
#[repr(transparent)]
#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OsStr {
    bytes: [u8],
}

/// Why [`OsStr::to_str`] gave no `&str`: the bytes stop being UTF-8 at `valid_up_to`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NotUtf8 {
    /// How many leading bytes are UTF-8.
    pub valid_up_to: usize,
    /// The length of the bad sequence there, or `None` when the bytes end inside a character.
    pub bad_len: Option<u8>,
}

impl OsStr {
    /// `bytes` as an OS string. Free (a cast); refuses nothing: on the host every byte string is
    /// one.
    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn from_bytes(bytes: &[u8]) -> &OsStr {
        // SAFETY: `OsStr` is `#[repr(transparent)]` over `[u8]`, so a `*const [u8]` and a
        // `*const OsStr` have the same layout and metadata (the length); the borrow's lifetime is
        // carried over unchanged.
        unsafe { &*(bytes as *const [u8] as *const OsStr) }
    }

    /// `text`'s bytes as an OS string. Free (a cast).
    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn from_text(text: &str) -> &OsStr {
        OsStr::from_bytes(text.as_bytes())
    }

    /// The bytes. Free.
    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The bytes as text when they are UTF-8: one validation pass over them (SIMD in core), no
    /// allocation. Not UTF-8 is a [`NotUtf8`] naming where, never a lossy copy.
    #[blaze::pure]
    #[blaze::nopanic(trusted = "core::str::from_utf8 returns Err on invalid UTF-8 and never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn to_str(&self) -> Result<&str, NotUtf8> {
        str::from_utf8(&self.bytes).map_err(|error| NotUtf8 {
            valid_up_to: error.valid_up_to(),
            // A UTF-8 error's bad sequence is 1 to 3 bytes long.
            bad_len: error.error_len().map(|len| match len {
                1 => 1,
                2 => 2,
                _ => 3,
            }),
        })
    }

    /// The bytes in runs of UTF-8 text, each followed by the bytes (possibly none) that broke
    /// it: what a lossy writer walks. Allocates nothing; each step is one validation of the run.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn utf8_chunks(&self) -> Utf8Chunks<'_> {
        self.bytes.utf8_chunks()
    }

    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// The bytes before and after the first `byte`, `None` when there is none: how a
    /// `NAME=value` pair of the environment splits. One byte search.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn split_once(&self, byte: u8) -> Option<(&OsStr, &OsStr)> {
        let at = find_byte(&self.bytes, byte)?;
        let before = self.bytes.get(..at)?;
        let rest = self.bytes.get(at.checked_add(1)?..)?;
        Some((OsStr::from_bytes(before), OsStr::from_bytes(rest)))
    }

    /// The rest after `prefix`, when the bytes start with it.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn strip_prefix(&self, prefix: &OsStr) -> Option<&OsStr> {
        strip_byte_prefix(&self.bytes, &prefix.bytes).map(OsStr::from_bytes)
    }
}

#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn find_byte(bytes: &[u8], needle: u8) -> Option<usize> {
    let mut i = 0;
    while let Some(&b) = bytes.get(i) {
        if b == needle {
            return Some(i);
        }
        let Some(next) = i.checked_add(1) else { break };
        i = next;
    }
    None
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

#[blaze::pure(trusted = "split_at_checked returns sub-slices without mutating state")]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn strip_byte_prefix<'a>(bytes: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    let (head, tail) = bytes.split_at_checked(prefix.len())?;
    (head == prefix).then_some(tail)
}

#[blaze::pure(trusted = "split_at_checked returns sub-slices without mutating state")]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn strip_byte_suffix<'a>(bytes: &'a [u8], suffix: &[u8]) -> Option<&'a [u8]> {
    let cut = bytes.len().checked_sub(suffix.len())?;
    let (init, tail) = bytes.split_at_checked(cut)?;
    (tail == suffix).then_some(init)
}

impl AsRef<OsStr> for OsStr {
    #[inline]
    fn as_ref(&self) -> &OsStr {
        self
    }
}

impl AsRef<OsStr> for str {
    #[inline]
    fn as_ref(&self) -> &OsStr {
        OsStr::from_text(self)
    }
}

impl AsRef<[u8]> for OsStr {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl<'a> From<&'a str> for &'a OsStr {
    #[inline]
    fn from(text: &'a str) -> &'a OsStr {
        OsStr::from_text(text)
    }
}

impl PartialEq<str> for OsStr {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.bytes == *other.as_bytes()
    }
}

/// A path as the host spells it: any bytes, read as parts between `/`s. Rooted or relative,
/// `.` and `..` kept as written (nothing is resolved: that takes the file system, which is
/// bstd's `Dir::canonicalize`). For a path a program was handed (an argument, a variable, a
/// sandbox's folder); code beneath a directory takes bstd's relative `Path`, which refuses all
/// of this. Unsized, borrowed, free to make.
#[repr(transparent)]
#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HostPath {
    text: OsStr,
}

/// A [`HostPath`] whose first byte is `/`: it names the same thing whatever the current
/// directory, which is what a sandbox's mount, a watch or a child's working directory needs.
/// Not canonical: `..`, `.` and links are as written. Made only by [`RootedPath::new`], so a
/// `&RootedPath` is the proof the check ran (rule 74).
#[repr(transparent)]
#[derive(PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RootedPath {
    path: HostPath,
}

/// What [`RootedPath::new`] refused: the path does not start at the root. Holds the path, so
/// its text can name it.
#[derive(Clone, Copy)]
pub struct NotRooted<'a> {
    pub path: &'a HostPath,
}

impl HostPath {
    /// `text` read as a path. Free (a cast); refuses nothing.
    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn from_os_str(text: &OsStr) -> &HostPath {
        // SAFETY: `HostPath` is `#[repr(transparent)]` over `OsStr`, itself over `[u8]`: the same
        // layout and metadata; the lifetime is carried over.
        unsafe { &*(text as *const OsStr as *const HostPath) }
    }

    /// `bytes` read as a path. Free.
    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn from_bytes(bytes: &[u8]) -> &HostPath {
        HostPath::from_os_str(OsStr::from_bytes(bytes))
    }

    /// `text` read as a path. Free.
    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn from_text(text: &str) -> &HostPath {
        HostPath::from_bytes(text.as_bytes())
    }

    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn as_os_str(&self) -> &OsStr {
        &self.text
    }

    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn as_bytes(&self) -> &[u8] {
        self.text.as_bytes()
    }

    /// Whether the first byte is `/`.
    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_rooted(&self) -> bool {
        self.as_bytes().first() == Some(&b'/')
    }

    /// The path as a [`RootedPath`], or [`NotRooted`] naming it. One byte read.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn rooted(&self) -> Result<&RootedPath, NotRooted<'_>> {
        RootedPath::new(self)
    }

    /// Its parts between `/`s, empty ones skipped (`a//b/` is `a`, `b`, as std's `components`
    /// reads it); `.` and `..` are given as written. Allocates nothing.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn parts(&self) -> impl Iterator<Item = &OsStr> + '_ {
        self.as_bytes().split(|&byte| byte == b'/').filter(|part| !part.is_empty()).map(OsStr::from_bytes)
    }

    /// The last part that is not `.`, `None` when there is none (`/`, `.`, the empty path) or it
    /// is `..` (std's `file_name`, which reads `a/.` as `a`). Trailing `/`s are skipped.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn file_name(&self) -> Option<&OsStr> {
        let mut bytes = self.as_bytes();
        loop {
            while let Some(trimmed) = strip_byte_suffix(bytes, b"/") {
                bytes = trimmed;
            }
            if bytes.is_empty() {
                return None;
            }
            let empty: &[u8] = &[];
            let (rest, part) = match rfind_byte(bytes, b'/') {
                None => (empty, bytes),
                Some(at) => match (bytes.get(..at), at.checked_add(1).and_then(|start| bytes.get(start..))) {
                    (Some(rest), Some(part)) => (rest, part),
                    _ => return None,
                },
            };
            if part == b"." {
                bytes = rest;
                continue;
            }
            return (part != b"..").then(|| OsStr::from_bytes(part));
        }
    }

    /// The path without its last part and the `/`s before it (std's `parent`, by text alone):
    /// `None` for `/` and for the empty path; `""` for a one-part relative path; `/` for a
    /// one-part rooted one.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn parent(&self) -> Option<&HostPath> {
        let mut bytes = self.as_bytes();
        while let Some(trimmed) = strip_byte_suffix(bytes, b"/") {
            bytes = trimmed;
        }
        if bytes.is_empty() {
            return None;
        }
        let cut = match rfind_byte(bytes, b'/') {
            None => 0,
            Some(at) => {
                let mut prefix = bytes.get(..at)?;
                while let Some(trimmed) = strip_byte_suffix(prefix, b"/") {
                    prefix = trimmed;
                }
                // A rooted path keeps its root.
                if prefix.is_empty() { 1 } else { prefix.len() }
            }
        };
        Some(HostPath::from_bytes(self.as_bytes().get(..cut)?))
    }

    /// The last part's bytes after its last `.`; `None` without one, or when its only `.` is its
    /// first byte (std's `extension`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn extension(&self) -> Option<&OsStr> {
        let name = self.file_name()?.as_bytes();
        match rfind_byte(name, b'.') {
            Some(0) | None => None,
            Some(at) => Some(OsStr::from_bytes(at.checked_add(1).and_then(|start| name.get(start..))?)),
        }
    }

    /// The rest after `base`'s parts, when `base`'s parts are this path's first whole parts
    /// (`/a/bc` is not beneath `/a/b`), skipping the `/`s between; `None` otherwise. The rest
    /// may be empty (the path is `base`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn strip_prefix(&self, base: &HostPath) -> Option<&HostPath> {
        let mut base_bytes = base.as_bytes();
        while base_bytes.len() > 1 {
            let Some(trimmed) = strip_byte_suffix(base_bytes, b"/") else { break };
            base_bytes = trimmed;
        }
        let mut rest = strip_byte_prefix(self.as_bytes(), base_bytes)?;
        let whole = base_bytes.is_empty() || base_bytes == b"/" || rest.is_empty() || rest.first() == Some(&b'/');
        if !whole {
            return None;
        }
        while let Some(trimmed) = strip_byte_prefix(rest, b"/") {
            rest = trimmed;
        }
        Some(HostPath::from_bytes(rest))
    }
}

impl AsRef<HostPath> for HostPath {
    #[inline]
    fn as_ref(&self) -> &HostPath {
        self
    }
}

impl AsRef<HostPath> for OsStr {
    #[inline]
    fn as_ref(&self) -> &HostPath {
        HostPath::from_os_str(self)
    }
}

impl AsRef<HostPath> for str {
    #[inline]
    fn as_ref(&self) -> &HostPath {
        HostPath::from_text(self)
    }
}

impl AsRef<OsStr> for HostPath {
    #[inline]
    fn as_ref(&self) -> &OsStr {
        &self.text
    }
}

impl RootedPath {
    /// `path` as a rooted path, when its first byte is `/`; else [`NotRooted`] naming it. One
    /// byte read, no allocation.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn new(path: &HostPath) -> Result<&RootedPath, NotRooted<'_>> {
        if !path.is_rooted() {
            return Err(NotRooted { path });
        }
        // SAFETY: `RootedPath` is `#[repr(transparent)]` over `HostPath`: the same layout and
        // metadata; the lifetime is carried over. Its one invariant (a leading `/`) was checked.
        Ok(unsafe { &*(path as *const HostPath as *const RootedPath) })
    }

    #[inline]
    #[must_use]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn as_host_path(&self) -> &HostPath {
        &self.path
    }

    /// The parent, which is rooted too (`/` keeps its root); `None` for `/` itself.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn parent(&self) -> Option<&RootedPath> {
        let parent = self.path.parent()?;
        // SAFETY: as in `new`; a rooted path's parent keeps its leading `/` (`HostPath::parent`
        // cuts no further than the root of a rooted path).
        Some(unsafe { &*(parent as *const HostPath as *const RootedPath) })
    }
}

impl core::ops::Deref for RootedPath {
    type Target = HostPath;

    #[inline]
    fn deref(&self) -> &HostPath {
        &self.path
    }
}

impl AsRef<HostPath> for RootedPath {
    #[inline]
    fn as_ref(&self) -> &HostPath {
        &self.path
    }
}

/// A snapshot of an environment for code below bstd, which has no `Env` capability to ask: the
/// caller (a driver holding bstd's `Env`, or a test) hands the pairs it chose. Borrowed; nothing
/// is read from the process. A lookup is a linear scan, which is the cost for the handful of
/// variables code below bstd reads; a caller with many builds a map.
#[derive(Clone, Copy)]
pub struct EnvView<'a> {
    /// The variables, name then value, in the order the caller gave; a name given twice is
    /// answered by its first pair.
    pub vars: &'a [(&'a OsStr, &'a OsStr)],
}

impl<'a> EnvView<'a> {
    /// The value of `name`, `None` when the view has no such variable. A scan of `vars`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get(&self, name: &OsStr) -> Option<&'a OsStr> {
        let mut i = 0;
        while let Some(&(each, value)) = self.vars.get(i) {
            if each == name {
                return Some(value);
            }
            let Some(next) = i.checked_add(1) else { break };
            i = next;
        }
        None
    }

    /// The value of `name` as text: `Ok(None)` when unset, `Err` naming where it stops being
    /// UTF-8 when it is set to bytes that are not text (never a lossy copy).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get_str(&self, name: &OsStr) -> Result<Option<&'a str>, NotUtf8> {
        match self.get(name) {
            None => Ok(None),
            Some(value) => value.to_str().map(Some),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{EnvView, HostPath, OsStr, RootedPath};

    fn bytes(path: Option<&HostPath>) -> Option<&[u8]> {
        path.map(HostPath::as_bytes)
    }

    /// Known answers for the text forms: a non-UTF-8 byte is named where it is, never replaced;
    /// the chunks a lossy writer walks cover every byte once.
    #[test]
    fn os_str_is_bytes_and_text_is_checked() {
        let text = OsStr::from_text("blaze");
        assert_eq!(text.to_str().ok(), Some("blaze"));
        let broken = OsStr::from_bytes(b"ab\xffcd");
        let refused = broken.to_str().err().expect("0xff is not UTF-8");
        assert_eq!((refused.valid_up_to, refused.bad_len), (2, Some(1)));
        let cut = OsStr::from_bytes(b"x\xe2\x82");
        let refused = cut.to_str().err().expect("a character cut short");
        assert_eq!((refused.valid_up_to, refused.bad_len), (1, None));
        let mut seen = 0;
        for chunk in broken.utf8_chunks() {
            seen += chunk.valid().len() + chunk.invalid().len();
        }
        assert_eq!(seen, broken.len());
        let (name, value) = OsStr::from_text("PATH=/bin=x").split_once(b'=').expect("a pair");
        assert!(name == "PATH" && value == "/bin=x");
        assert!(OsStr::from_text("NAME").split_once(b'=').is_none());
        assert!(OsStr::from_text("").is_empty());
    }

    /// std's `Path` as the oracle for the lexical readings, over the shapes that differ: roots,
    /// repeated and trailing `/`, `..`, leading-dot names.
    #[test]
    fn host_path_reads_like_std_path() {
        use std::path::Path;
        for raw in ["/", "", "a", "/a", "a/b", "/a/b/", "a//b", "//a", "/a/..", "a/.", ".", "x/.profile", "x/a.tar.gz", "./a", "../a"] {
            let ours = HostPath::from_text(raw);
            let theirs = Path::new(raw);
            assert_eq!(
                ours.file_name().map(OsStr::as_bytes),
                theirs.file_name().map(|name| name.as_encoded_bytes()),
                "file_name of {raw:?}"
            );
            assert_eq!(
                ours.extension().map(OsStr::as_bytes),
                theirs.extension().map(|ext| ext.as_encoded_bytes()),
                "extension of {raw:?}"
            );
            assert_eq!(ours.is_rooted(), theirs.has_root(), "rooted of {raw:?}");
        }
        assert_eq!(bytes(HostPath::from_text("/a/b").parent()), Some(&b"/a"[..]));
        assert_eq!(bytes(HostPath::from_text("/a").parent()), Some(&b"/"[..]));
        assert_eq!(bytes(HostPath::from_text("a").parent()), Some(&b""[..]));
        assert_eq!(bytes(HostPath::from_text("a//b//").parent()), Some(&b"a"[..]));
        assert_eq!(bytes(HostPath::from_text("/").parent()), None);
        assert_eq!(bytes(HostPath::from_text("").parent()), None);
        let parts: std::vec::Vec<&[u8]> = HostPath::from_text("/a//b/../c/").parts().map(OsStr::as_bytes).collect();
        assert_eq!(parts, [&b"a"[..], b"b", b"..", b"c"]);

        let base = HostPath::from_text("/a/b");
        assert_eq!(bytes(HostPath::from_text("/a/b/c").strip_prefix(base)), Some(&b"c"[..]));
        assert_eq!(bytes(HostPath::from_text("/a/b").strip_prefix(base)), Some(&b""[..]));
        assert_eq!(bytes(HostPath::from_text("/a/bc").strip_prefix(base)), None);
        assert_eq!(bytes(HostPath::from_text("/a/b//c").strip_prefix(HostPath::from_text("/a/b/"))), Some(&b"c"[..]));
        assert_eq!(bytes(HostPath::from_text("/x").strip_prefix(HostPath::from_text("/"))), Some(&b"x"[..]));
    }

    /// The rooted check refuses a relative path and names it; a rooted path's parents stay rooted
    /// down to `/`, which has none.
    #[test]
    fn rooted_path_is_a_proof_of_the_root() {
        let refused = RootedPath::new(HostPath::from_text("a/b")).err().expect("relative is refused");
        assert_eq!(refused.path.as_bytes(), b"a/b");
        assert!(RootedPath::new(HostPath::from_text("")).is_err());
        let mut at = RootedPath::new(HostPath::from_text("/a/b/c")).ok().expect("rooted");
        let mut seen = std::vec::Vec::new();
        while let Some(parent) = at.parent() {
            assert!(parent.is_rooted());
            seen.push(parent.as_bytes());
            at = parent;
        }
        assert_eq!(seen, [&b"/a/b"[..], b"/a", b"/"]);
    }

    /// A view answers by its pairs alone, the first of a name given twice; a value that is not
    /// text is refused by `get_str`, not replaced.
    #[test]
    fn env_view_answers_from_its_pairs() {
        let vars = [
            (OsStr::from_text("HOME"), OsStr::from_text("/home/b")),
            (OsStr::from_text("RAW"), OsStr::from_bytes(b"\xff")),
            (OsStr::from_text("HOME"), OsStr::from_text("/second")),
        ];
        let view = EnvView { vars: &vars };
        assert_eq!(view.get_str(OsStr::from_text("HOME")).ok().flatten(), Some("/home/b"));
        assert!(view.get(OsStr::from_text("PATH")).is_none());
        assert!(view.get_str(OsStr::from_text("RAW")).is_err());
        assert_eq!(view.get(OsStr::from_text("RAW")).map(OsStr::as_bytes), Some(&b"\xff"[..]));
    }

    /// Reduction 1 of [`env_view_answers_from_its_pairs`]'s signal 11 under blaze (run 19; bstd's
    /// `env::tests::pairs_hand_down_exactly_what_the_env_allows` reads `None` through the same
    /// `EnvView::get`): the derived `PartialEq` of an unsized struct, `OsStr { bytes: [u8] }`,
    /// alone, no slice scan. Passing while the view's test crashes puts the fault in the scan.
    #[test]
    fn the_derived_eq_of_an_unsized_os_str_compares_its_bytes() {
        let name = OsStr::from_text("HOME");
        assert!(name == OsStr::from_bytes(b"HOME"));
        assert!(name != OsStr::from_text("HOMe"), "same length, one byte differs");
        assert!(name != OsStr::from_text("HOM"), "a prefix: the lengths differ");
        assert!(OsStr::from_text("") == OsStr::from_bytes(b""));
    }

    /// Reduction 2: the view's scan (`iter().find` over pairs of fat references, the closure
    /// destructuring `&(&OsStr, &OsStr)`) with the comparison done on `&[u8]`, not by the derived
    /// eq. Passing while reduction 1 fails puts the fault in the derived eq of a DST.
    #[test]
    fn a_scan_of_fat_reference_pairs_finds_by_bytes() {
        let vars = [(OsStr::from_text("A"), OsStr::from_text("1")), (OsStr::from_text("HOME"), OsStr::from_text("/home/b"))];
        let hit = vars.iter().find(|(each, _)| each.as_bytes() == b"HOME").map(|(_, value)| value.as_bytes());
        assert_eq!(hit, Some(&b"/home/b"[..]));
        let by_eq = vars.iter().find(|(each, _)| *each == OsStr::from_text("HOME")).map(|(_, value)| value.as_bytes());
        assert_eq!(by_eq, Some(&b"/home/b"[..]), "the same scan by the derived eq");
    }
}
