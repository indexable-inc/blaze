//! Shared package overlay for the run picker and interactive shell completions.

use blaze_fetch::pkg_index::{MAX_INDEX_BYTES, PkgIndexView};
use bstd::Cx;
use bstd::env::Env;
use bstd::fs::{Fs, FsKind};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

/// Filename of the optional live `BZIX01` package index stored under `$HOME/.blaze/`.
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
                "pkg-index-env: HOME environment variable unavailable while probing optional ~/.blaze/pkg-index.bzix; continuing with curated built-in package seed"
            }
            Ignore::PkgIndexIo => {
                "pkg-index-io: optional ~/.blaze/pkg-index.bzix could not be opened or read; continuing with curated built-in package seed"
            }
            Ignore::PkgIndexDecode => {
                "pkg-index-decode: optional ~/.blaze/pkg-index.bzix failed BZIX01 verification; ignoring corrupt overlay and continuing with curated built-in package seed"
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

/// Loads optional `$HOME/.blaze/pkg-index.bzix` into `frame` if present and within
/// [`MAX_INDEX_BYTES`]. Returns `None` when absent or unreadable so callers transparently serve
/// the curated built-in seed.
pub fn load_home_pkg_index_bytes<'f>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    frame: &'f Frame,
) -> Option<Bytes<'f>> {
    let home = match crate::cli_util::user_home(env) {
        Ok(Some(h)) if !h.is_empty() => h,
        Ok(_) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexEnv);
            return None;
        }
    };
    let root_rel = Path::new(blaze_paths::home::ROOT).ok()?;
    let blaze_dir = match fs.home(cx, home, &root_rel) {
        Ok(d) => d,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            return None;
        }
    };
    let leaf = Path::new(PKG_INDEX_NAME).ok()?;
    match blaze_dir.stat(cx, &leaf) {
        Ok(Some(meta)) if !meta.dir && usize::try_from(meta.len).is_ok_and(|len| len <= MAX_INDEX_BYTES) => {}
        Ok(_) => return None,
        Err(err) if matches!(err.kind, FsKind::NotFound) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            return None;
        }
    }
    let mut raw = Bytes::new_in(frame, "pkg-index.bzix read");
    match blaze_dir.read_all(cx, &leaf, &mut raw) {
        Ok(_) if raw.as_slice().len() <= MAX_INDEX_BYTES => Some(raw),
        Ok(_) => None,
        Err(err) if matches!(err.kind, FsKind::NotFound) => None,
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
