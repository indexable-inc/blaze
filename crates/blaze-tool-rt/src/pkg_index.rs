//! Shared package overlay for the run picker and interactive shell completions.

use blaze_fetch::pkg_index::{MAX_INDEX_BYTES, PkgIndexView};
use bstd::Cx;
use bstd::env::Env;
use bstd::fs::{EntryKind, Fs, FsKind};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

/// Filename of the optional live `BZIX01` package index under the resolved Blaze home.
pub const PKG_INDEX_NAME: &str = "pkg-index.bzix";

#[derive(Clone, Copy)]
enum Ignore {
    PkgIndexEnv,
    PkgIndexIo,
    PkgIndexDecode,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::PkgIndexEnv => {
                "pkg-index-env: home environment unavailable while probing optional pkg-index.bzix; continuing with curated built-in package seed"
            }
            Ignore::PkgIndexIo => {
                "pkg-index-io: optional pkg-index.bzix could not be opened or read; continuing with curated built-in package seed"
            }
            Ignore::PkgIndexDecode => {
                "pkg-index-decode: optional pkg-index.bzix failed BZIX01 verification; ignoring corrupt overlay and continuing with curated built-in package seed"
            }
        }
    }
}

/// Extracts the package query from a `blaze run` target when it has the `~<query>` form.
///
/// Returns `None` for OS home-directory paths (`"~"`, `"~/foo"`, `"~\\foo"`) and for all
/// non-tilde targets (`"./foo"`, `"github:owner/repo"`, etc.).
#[must_use]
pub fn parse_tilde_query(raw_dir: &str) -> Option<&str> {
    let rest = raw_dir.strip_prefix('~')?;
    if rest.is_empty() || rest.starts_with('/') || rest.starts_with('\\') {
        return None;
    }
    Some(rest)
}

/// Loads optional `pkg-index.bzix` from the resolved Blaze home into `frame` if present and within
/// [`MAX_INDEX_BYTES`]. Returns `None` when absent or unreadable so callers transparently serve
/// the curated built-in seed.
pub fn load_home_pkg_index_bytes<'f>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    frame: &'f Frame,
) -> Option<Bytes<'f>> {
    let home = match crate::home::HomeRoot::from_env(env) {
        Ok(Some(h)) => h,
        Ok(None) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexEnv);
            return None;
        }
    };
    let blaze_dir = match home.open_dir(cx, fs) {
        Ok(d) => d,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            return None;
        }
    };
    let leaf = match Path::new(PKG_INDEX_NAME) {
        Ok(path) => path,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            return None;
        }
    };
    let stamp = match blaze_dir.look(cx, &leaf) {
        Ok(stamp) => stamp,
        Err(err) if err.kind == FsKind::NotFound => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            return None;
        }
    };
    if stamp.look.kind != EntryKind::File {
        return None;
    }
    let len = match usize::try_from(stamp.look.len) {
        Ok(len) if len <= MAX_INDEX_BYTES => len,
        Ok(_) | Err(_) => return None,
    };
    let mut raw = Bytes::new_in(frame, "pkg-index.bzix read");
    // Read one extra byte to detect growth without allocating for an unbounded replacement.
    match blaze_dir.read_range_confined(cx, &leaf, 0, len.checked_add(1)?, &mut raw) {
        Ok(read) if read == len && raw.len() == len => match blaze_dir.look(cx, &leaf) {
            Ok(after) => (after == stamp).then_some(raw),
            Err(err) => {
                bstd::error::ignored(err, Ignore::PkgIndexIo);
                None
            }
        },
        Ok(_) => None,
        Err(err) if err.kind == FsKind::NotFound => None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            None
        }
    }
}

/// Verifies `bytes` as a `BZIX01` package index view once (Rule 74), logging and ignoring any
/// corrupt local overlay so interactive completions and the picker never break on a stale file.
pub fn open_home_pkg_index(bytes: &[u8]) -> Option<PkgIndexView<'_>> {
    match PkgIndexView::open(bytes) {
        Ok(view) => Some(view),
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexDecode);
            None
        }
    }
}
