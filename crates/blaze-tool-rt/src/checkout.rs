//! The checkout argument as a person writes it, made once into what the inside takes: a bstd
//! [`Path`] beneath the start directory, or the start directory itself. `./x`, `x/`, `x//y` and
//! `x/./y` name `x` and `x/y`; `.`, `./` and no argument name the start directory; a root or a
//! `..` is refused with the path as it was written.

use core::alloc::Allocator;

use blaze_own::{Alloc, AllocFailure, Erased, cap::String};
use bstd::Cx;
use bstd::fs::{Dir, Fs, ReadWrite};
use bstd::path::{Path, PathError, PathWhy};
use bstd::vfs::{MAX_NAME_LEN, MAX_PATH_LEN};

use crate::entry::CliError;
use crate::guarded::{Scratch, guard};

/// What the checkout argument names.
#[derive(Debug, PartialEq, Eq)]
pub enum Checkout {
    /// The directory blaze was started in.
    Here,
    /// A directory beneath it.
    Under(Path),
}

/// `raw` (the argument, if one was given) as a [`Checkout`]. Spellings of one directory give
/// one value; a refusal names `raw` itself, not the normalised form.
/// `alloc` holds the canonical spelling while it is checked.
pub fn checkout<A: Allocator>(raw: Option<&str>, alloc: A) -> Result<Checkout, PathError> {
    let Some(raw) = raw else { return Ok(Checkout::Here) };
    let refused = |why| PathError { path: raw.into(), why };
    if raw.is_empty() {
        return Err(refused(PathWhy::Empty));
    }
    if raw.starts_with('/') {
        return Err(refused(PathWhy::Rooted));
    }
    if raw.len() > MAX_PATH_LEN {
        return Err(refused(PathWhy::Forbidden));
    }
    let erased = Erased::new(alloc);
    let mut canonical = guard(String::new(), erased.handle());
    with alloc = erased.handle() {
        for part in raw.split('/').filter(|part| !part.is_empty() && *part != ".") {
            if !canonical.is_empty() {
                canonical.0.push('/');
            }
            canonical.0.push_str(part);
        }
    }
    if canonical.is_empty() {
        return Ok(Checkout::Here);
    }
    checked_path(canonical.as_str()).map(Checkout::Under).map_err(|error| refused(error.why))
}

/// Check drive prefixes in every component, including ones that become the first
/// component when a caller opens a subdirectory or strips a checkout prefix.
pub fn checked_path(raw: &str) -> Result<Path, PathError> {
    if raw.len() > MAX_PATH_LEN || raw.split('/').any(|part| part.len() > MAX_NAME_LEN) {
        return Err(PathError { path: raw.into(), why: PathWhy::Forbidden });
    }
    let path = Path::new(raw)?;
    if raw.split('/').any(|part| part.as_bytes().get(1) == Some(&b':')
        && part.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)) {
        return Err(PathError { path: raw.into(), why: PathWhy::Rooted });
    }
    // Windows also aliases device names, trailing spaces/dots and alternate data streams.
    if cfg!(windows) && bstd::path::SafeRelPath::parse(raw).is_err() {
        return Err(PathError { path: raw.into(), why: PathWhy::Forbidden });
    }
    Ok(path)
}

/// Resolve a file beneath the workspace or an explicit filesystem root.
/// Validate both sides of an absolute path before opening its parent directory.
pub fn file_location(cx: &Cx, fs: &Fs, raw: &str, alloc: Alloc<'_>) -> Result<(Dir<ReadWrite>, Path), CliError> {
    if raw.len() > MAX_PATH_LEN {
        return Err(CliError::Usage("file path exceeds the VFS path limit"));
    }
    let is_separator = |ch| ch == '/' || (cfg!(windows) && ch == '\\');
    if let None | Some("" | "." | "..") = raw.rsplit(is_separator).next() {
        return Err(CliError::Usage("expected a file path"));
    }
    let absolute = blaze_paths::strip_absolute_prefix(raw)
        .filter(|_| cfg!(windows) || raw.starts_with('/'));
    if cfg!(windows) && raw.starts_with(['/', '\\']) {
        return Err(CliError::Usage("use a workspace-relative or drive-absolute path"));
    }
    let relative = absolute.unwrap_or(raw);
    let normalized = with alloc = alloc {
        let mut normalized = guard(String::new(), alloc);
        // Confined drivers may retain each directory prefix during the walk.
        let mut remaining = 128usize;
        for part in relative.split(is_separator).filter(|part| !part.is_empty() && *part != ".") {
            remaining = remaining.checked_sub(1)
                .ok_or(CliError::Usage("file path exceeds 128 components"))?;
            if !normalized.is_empty() {
                normalized.0.push('/');
            }
            normalized.0.push_str(part);
        }
        normalized
    };
    let Some(relative) = absolute else {
        return Ok((fs.root(), checked_path(normalized.as_str())?));
    };
    let root = raw.strip_suffix(relative)
        .ok_or(CliError::Usage("invalid absolute path prefix"))?;
    let Some((folder, leaf)) = normalized.as_str().rsplit_once('/') else {
        return Err(CliError::Usage("absolute paths must name a file below a directory"));
    };
    let folder = checked_path(folder)?;
    let leaf = checked_path(leaf)?;
    let dir = fs.home(cx, root, &folder)
        .map_err(|err| CliError::UsageText(crate::cli_util::format_usage_text(&err)))?;
    Ok((dir, leaf))
}

/// A missing directory at any depth invalidates the walk, even after a successful listing
/// of its parent. No caller may mistake a partial walk for a complete checkout.
#[derive(Debug)]
pub enum WalkFailure<E> {
    Fs(bstd::fs::FsError),
    Path(PathError),
    Missing(bstd::io::Missing),
    Visit(E),
    Absent(Path),
    Limit(&'static str),
}

/// Visit paths relative to `dir` in depth-first order. Return true to descend into a directory.
/// Open each listing with no-follow semantics, since a directory seen in a parent listing may
/// have been replaced by a link before its turn comes.
pub fn walk_confined<E>(
    cx: &bstd::cx::Cx,
    dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    start: Option<&Path>,
    limits: bstd::fs::WalkLimits,
    frame: &bstd::mem::Frame,
    mut visit: impl FnMut(Path, bstd::fs::EntryKind, u64) -> Result<bool, E>,
) -> Result<(), WalkFailure<E>> {
    use WalkFailure::{Absent, Fs, Limit, Missing, Visit};

    let mut folders = limits.folders.checked_sub(1).ok_or(Limit("checkout folder limit exceeded"))?;
    let mut remaining = limits.entries;
    let erased = Erased::new(frame);
    let mut pending = with alloc = erased.handle() { Scratch::new() };
    let base = dir.name().name().map(|base| checked_path(base.as_str()))
        .transpose().map_err(WalkFailure::Path)?;
    let start = start.map(|path| checked_path(path.as_str())).transpose().map_err(WalkFailure::Path)?;
    let mut current = (start, 0);
    loop {
        let (folder, depth) = current;
        let entries = match (&folder, &base) {
            (Some(path), Some(_) | None) => dir.entries_confined(cx, path).map_err(Fs)?
                .ok_or_else(|| Absent(path.clone()))?,
            (None, Some(path)) => {
                // A named capability (including an absolute project opened via Fs::home)
                // must itself be checked from its own world's root.
                dir.world().need_fs().map_err(Missing)?.root()
                    .entries_confined(cx, path).map_err(Fs)?.ok_or_else(|| Absent(path.clone()))?
            }
            (None, None) => dir.own_entries(cx).map_err(Fs)?,
        };
        let Ok(count) = u64::try_from(entries.len()) else {
            return Err(Limit("checkout entry count exceeds u64"));
        };
        remaining = remaining.checked_sub(count)
            .ok_or(Limit("checkout entry limit exceeded"))?;
        let below = pending.len();
        for i in 0..entries.len() {
            let leaf = checked_path(entries.name(i)).map_err(WalkFailure::Path)?;
            let path = match &folder {
                Some(parent) => {
                    let len = parent.as_str().len().saturating_add(1).saturating_add(leaf.as_str().len());
                    if len > MAX_PATH_LEN {
                        return Err(Limit("checkout path length limit exceeded"));
                    }
                    parent.join(&leaf)
                }
                None => leaf,
            };
            let kind = entries.kind(i);
            if visit(path.clone(), kind, entries.len_of(i)).map_err(Visit)?
                && kind == bstd::fs::EntryKind::Dir
            {
                if depth >= limits.depth {
                    return Err(Limit("checkout depth limit exceeded"));
                }
                folders = folders.checked_sub(1).ok_or(Limit("checkout folder limit exceeded"))?;
                with alloc = erased.handle() {
                    pending.try_push((Some(path), depth + 1)).map_err(|error| match error.why {
                        AllocFailure::CapacityOverflow { .. } => Limit("checkout pending folder count overflowed"),
                        AllocFailure::Refused { .. } => Limit("checkout walk exhausted its frame"),
                    })?;
                }
            }
        }
        pending.as_mut_slice().get_mut(below..)
            .ok_or(Limit("checkout walk lost pending folders"))?
            .reverse();
        let Some(next) = pending.pop() else { return Ok(()) };
        current = next;
    }
}

#[cfg(test)]
mod tests {
    use super::{Checkout, MAX_NAME_LEN, MAX_PATH_LEN, Path, PathError, PathWhy, checked_path, checkout};

    fn under(raw: &str) -> Checkout {
        let Ok(path) = Path::new(raw) else { panic!("invalid canonical path {raw}") };
        Checkout::Under(path)
    }

    fn of(raw: Option<&str>) -> Result<Checkout, PathError> {
        checkout(raw, blaze_own::testing::heap().alloc())
    }

    #[test]
    fn checkout_enforces_path_and_component_byte_limits() {
        let Ok(name) = core::str::from_utf8(&[b'x'; MAX_NAME_LEN + 1]) else { panic!("ASCII component") };
        assert!(checked_path(name).is_err());
        let Some(at_limit) = name.strip_suffix('x') else { panic!("suffix") };
        assert!(checked_path(at_limit).is_ok());
        let Ok(dots) = core::str::from_utf8(&[b'.'; MAX_PATH_LEN + 1]) else { panic!("ASCII path") };
        assert!(of(Some(dots)).is_err());
    }

    #[test]
    fn no_argument_is_here() {
        assert!(of(None) == Ok(Checkout::Here));
    }

    #[test]
    fn empty_argument_does_not_select_the_working_directory() {
        assert!(of(Some("")).is_err_and(|error| error.why == PathWhy::Empty));
    }

    #[test]
    fn dot_is_here() {
        assert!(of(Some(".")) == Ok(Checkout::Here));
        assert!(of(Some("./")) == Ok(Checkout::Here));
        assert!(of(Some("./.")) == Ok(Checkout::Here));
    }

    #[test]
    fn spellings_of_one_directory_are_one_path() {
        for raw in ["hello", "./hello", "hello/", "./hello/", "hello/."] {
            assert!(of(Some(raw)) == Ok(under("hello")), "{raw}");
        }
        for raw in ["a/b", "./a/b", "a//b", "a/./b/", "a/b/"] {
            assert!(of(Some(raw)) == Ok(under("a/b")), "{raw}");
        }
    }

    #[test]
    fn parent_is_refused_by_its_written_name() {
        for raw in ["..", "../x", "./a/../b", "a/.."] {
            let Err(error) = of(Some(raw)) else { panic!("{raw}") };
            assert!((error.path.as_str(), error.why) == (raw, PathWhy::Parent));
        }
    }

    #[test]
    fn root_is_refused_by_its_written_name() {
        for raw in ["/etc", "repo/C:/src", "./repo//d:relative/file"] {
            let Err(error) = of(Some(raw)) else { panic!("{raw}") };
            assert!((error.path.as_str(), error.why) == (raw, PathWhy::Rooted));
        }
    }

    #[cfg(windows)]
    #[test]
    fn streams_are_not_checkout_files() {
        for raw in ["main.rs:stream", "src/main.rs::$DATA", "repo:stream/src", "aux.txt", "src/dir./item"] {
            assert!(of(Some(raw)).is_err_and(|error| error.why == PathWhy::Forbidden), "{raw}");
        }
    }
}
