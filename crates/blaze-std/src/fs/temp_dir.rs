//! A temporary folder made beneath a directory its caller holds ([`Dir::temp_dir`], the
//! `tempfile::tempdir_in` of the tree): never beneath an ambient `$TMPDIR` or `/tmp` (an
//! `Env::temp_dir` answer is a path a caller may open as a [`Dir`] first and name here).
//!
//! - **Its name is unique without a retry**: `.<prefix>.<tag>.bstd-tmp`, the tag the one that
//!   names a publish's temporary file (the world's nonce, unique across processes sharing the
//!   folder on a native world, and its sequence). Something there already is
//!   [`FsKind::Exists`](super::FsKind::Exists), an error, never a second try under another
//!   name.
//! - **It must be finished** (`#[blaze::linear]`, std.md "Values that must be finished"):
//!   [`TempDir::finish`] removes it and all beneath it within the caller's bounds, and
//!   [`TempDir::keep`] hands it over to stay. A drop cannot wait under a `Cx`, so none removes
//!   it: blaze refuses the program that drops one, and a debug build of rustc's stops naming
//!   it.
//! - **Nothing is synced**: a temporary folder is derived data; a crash may leave it or take
//!   it, and whoever owns the parent sweeps `*.bstd-tmp` names it finds.

use core::convert::Infallible;

use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

use super::{Dir, FsError, ReadWrite, RemoveAllOpts, RemovedAll, TempTag, Unsynced, WalkError};
use crate::{
    Stopped,
    cx::Cx,
    mem::Bytes,
    path::{Path, PathError},
    unfinished::Unfinished,
};

/// The longest prefix [`Dir::temp_dir`] takes, in bytes.
pub const TEMP_PREFIX_MOST: usize = 64;

/// Why [`Dir::temp_dir`] made no folder.
pub enum TempDirError {
    /// The prefix is empty, longer than [`TEMP_PREFIX_MOST`], or holds a byte no one part of a
    /// name may (`/`, `\`, NUL, a leading `.`).
    Prefix { prefix: &'static str },
    /// The task's frame had no room for the name.
    Stopped(Stopped),
    /// The name made is no path (a prefix this check missed: a bug, named).
    Name(PathError),
    /// The driver's refusal to make it, naming it.
    Fs(FsError),
}

impl Show for TempDirError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("bstd::fs temp_dir: ");
        match self {
            TempDirError::Prefix { prefix } => {
                out.str("the prefix \"").str(prefix).str("\" is empty, longer than ").int(TEMP_PREFIX_MOST).str(" bytes, or no one part of a name");
            }
            TempDirError::Stopped(stopped) => {
                out.str("no room for its name: ").put_display(stopped);
            }
            TempDirError::Name(error) => {
                out.str("its name is no path: ").put_display(error);
            }
            TempDirError::Fs(error) => {
                out.put_display(error);
            }
        }
    }
}

/// A temporary folder beneath a directory held: finished with [`TempDir::finish`] (removed)
/// or [`TempDir::keep`] (left).
#[blaze::linear]
#[must_use = "a temporary folder is finished with finish(cx, opts) or keep()"]
pub struct TempDir<'p> {
    parent: &'p Dir<ReadWrite>,
    path: Path,
    dir: Dir<ReadWrite>,
    unfinished: Unfinished,
}

/// What [`TempDir::keep`] hands over: the folder, and its path beneath the parent.
pub struct KeptDir {
    pub path: Path,
    pub dir: Dir<ReadWrite>,
}

impl Dir<ReadWrite> {
    /// A new, empty folder beneath this directory, named `.<prefix>.<tag>.bstd-tmp`
    /// (`Effect::MakeDir`, once; nothing synced, [`Unsynced::Started`] begins this directory's
    /// sync). Cost: the name joined in the task's frame, one effect. A bad prefix is
    /// [`TempDirError::Prefix`] before any effect; a refusal is [`TempDirError::Fs`].
    #[track_caller]
    pub fn temp_dir(&self, cx: &Cx, prefix: &'static str, unsynced: Unsynced) -> Result<TempDir<'_>, TempDirError> {
        let refused = prefix.is_empty() || prefix.len() > TEMP_PREFIX_MOST || prefix.starts_with('.') || prefix.bytes().any(|b| matches!(b, b'/' | b'\\' | 0));
        if refused {
            return Err(TempDirError::Prefix { prefix });
        }
        let TempTag(nonce, sequence) = TempTag(self.io.fresh_nonce(), self.io.fresh());
        let mut name = Bytes::new_in(cx.frame(), "bstd::fs temp_dir: its name");
        name.try_extend(b".").map_err(TempDirError::Stopped)?;
        name.try_extend(prefix.as_bytes()).map_err(TempDirError::Stopped)?;
        name.try_extend(b".").map_err(TempDirError::Stopped)?;
        if let Some(nonce) = nonce {
            let mut hex = [0u8; 16];
            for (i, digit) in hex.iter_mut().enumerate() {
                let nibble = (nonce >> (60 - 4 * i)) & 0xf;
                *digit = b"0123456789abcdef"[nibble as usize];
            }
            name.try_extend(&hex).map_err(TempDirError::Stopped)?;
            name.try_extend(b".").map_err(TempDirError::Stopped)?;
        }
        let mut decimal = [0u8; 20];
        let mut at = decimal.len();
        let mut rest = sequence;
        loop {
            at -= 1;
            decimal[at] = b'0' + (rest % 10) as u8;
            rest /= 10;
            if rest == 0 {
                break;
            }
        }
        name.try_extend(&decimal[at..]).map_err(TempDirError::Stopped)?;
        name.try_extend(b".bstd-tmp").map_err(TempDirError::Stopped)?;
        // The prefix was checked UTF-8 text; the rest is ASCII.
        let text = core::str::from_utf8(name.as_slice()).expect("a checked prefix and ASCII digits are UTF-8");
        let path = Path::new(text).map_err(TempDirError::Name)?;
        let dir = self.make_dir_unsynced(cx, &path, unsynced).map_err(TempDirError::Fs)?;
        Ok(TempDir { parent: self, path, dir, unfinished: Unfinished::new("fs::TempDir", "finish(cx, opts) or keep()") })
    }
}

impl<'p> TempDir<'p> {
    /// The folder, to make files in.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn dir(&self) -> &Dir<ReadWrite> {
        &self.dir
    }

    /// Its path beneath the directory it was made in.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// The folder and all beneath it removed ([`Dir::remove_dir_all_unsynced`], within
    /// `opts.limits`), nothing synced. A failure names where, and what was removed before it
    /// stays removed; the rest is left for the parent's owner to sweep.
    #[blaze::consumes]
    pub fn finish(self, cx: &Cx, opts: RemoveAllOpts<'_>) -> Result<RemovedAll, WalkError<Infallible>> {
        let TempDir { parent, path, dir, unfinished } = self;
        unfinished.finished();
        drop(dir);
        parent.remove_dir_all_unsynced(cx, &path, opts, Unsynced::No)
    }

    /// The folder left where it is, handed over with its path. Free.
    #[blaze::consumes]
    pub fn keep(self) -> KeptDir {
        let TempDir { parent: _, path, dir, unfinished } = self;
        unfinished.finished();
        KeptDir { path, dir }
    }
}

/// On the simulation: two folders made with one prefix are two names, a folder finished is
/// gone with what was made in it, one kept stays, and a bad prefix makes nothing.
#[cfg(test)]
mod tests {
    use core::time::Duration;

    use super::TempDirError;
    use crate::{
        fs::{Content, RemoveAllOpts, Unsynced, WalkLimits},
        io::Io,
        mem::TASK_FRAME,
        path::Path,
    };

    const WIDE: WalkLimits = WalkLimits { folders: 16, entries: 256, depth: 8 };

    fn path(raw: &str) -> Path {
        match Path::new(raw) {
            Ok(path) => path,
            Err(_) => panic!("a test's path is relative and plain"),
        }
    }

    #[test]
    fn a_temp_dir_is_fresh_and_goes_whole() {
        let io = Io::sim(41);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let root = fs.root();
        let Ok(one) = root.temp_dir(&cx, "work", Unsynced::No) else { panic!("a temporary folder is made") };
        let Ok(two) = root.temp_dir(&cx, "work", Unsynced::No) else { panic!("a second is made") };
        assert_ne!(one.path().as_str(), two.path().as_str(), "two folders, two names");
        assert!(one.path().as_str().starts_with(".work.") && one.path().as_str().ends_with(".bstd-tmp"));
        if one.dir().publish_synced(&cx, &path("inside"), Content::bytes(b"x")).is_err() {
            panic!("a file is made inside");
        }
        let gone = one.path().as_str().to_owned();
        assert!(one.finish(&cx, RemoveAllOpts { limits: WIDE, frame: cx.frame() }).is_ok());
        assert!(matches!(root.stat(&cx, &path(&gone)), Ok(None)), "a finished folder is gone");
        let kept = two.keep();
        assert!(matches!(root.stat(&cx, &kept.path), Ok(Some(_))), "a kept folder stays");
    }

    #[test]
    fn a_bad_prefix_makes_nothing() {
        let io = Io::sim(42);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let root = fs.root();
        for prefix in ["", "a/b", ".hidden"] {
            assert!(matches!(root.temp_dir(&cx, prefix, Unsynced::No), Err(TempDirError::Prefix { .. })), "{prefix:?} is refused");
        }
    }
}
