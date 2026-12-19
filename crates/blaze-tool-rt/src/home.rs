//! The shared home directory used by core and sibling commands.
#![blaze::host_glue]

#[cfg(feature = "host-path")]
use bstd::bridge::{StdPath, StdPathBuf};

use blaze_paths::ROOT as HOME_FOLDER;
use bstd::cx::Cx;
use bstd::fs::{Confined, Dir, EntryKind, Fs, FsError, FsKind, FsOp, HomeError, HomeWhy, ReadWrite};
use bstd::path::{Path, PathError, PathWhy};

use crate::cli_util::{EnvReadError, blaze_home, user_home};

/// Where blaze's `.blaze` home root lives, resolved at the command's edge (rule 75, rule 30):
/// - [`HomeRoot::BlazeHome`]: explicit non-empty `$BLAZE_HOME`, used directly as the `.blaze` root
///   (matching `docs/plan/design/caches.md` and `site/install.sh`).
/// - [`HomeRoot::UserHome`]: user `$HOME` (`%USERPROFILE%` / `%LOCALAPPDATA%` on Windows),
///   opening `<home>/.blaze`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HomeRoot<'a> {
    BlazeHome(&'a str),
    UserHome(&'a str),
}

impl<'a> HomeRoot<'a> {
    /// Resolves the canonical `.blaze` root: non-empty `blaze_home` (`$BLAZE_HOME`) overrides
    /// `user_home` (`$HOME`); otherwise falls back to `<user_home>/.blaze`.
    pub fn resolve(blaze_home: Option<&'a str>, user_home: Option<&'a str>) -> Option<Self> {
        if let Some(bh) = blaze_home.filter(|s| !s.is_empty()) {
            return Some(Self::BlazeHome(bh));
        }
        user_home.filter(|s| !s.is_empty()).map(Self::UserHome)
    }

    /// Resolves the canonical `.blaze` root from the command's environment capability (rule 75):
    /// `$BLAZE_HOME` first (when set and non-empty), else `user_home(env)` (`$HOME`).
    pub fn from_env(env: Option<&'a bstd::env::Env>) -> Result<Option<Self>, EnvReadError> {
        if let Some(bh) = blaze_home(env)? {
            return Ok(Some(Self::BlazeHome(bh)));
        }
        Ok(user_home(env)?.filter(|s| !s.is_empty()).map(Self::UserHome))
    }

    /// Splits this root into `(parent_abs, leaf_folder)` for `Fs::home` / `Fs::private_home`.
    pub fn split_for_fs(self) -> Result<(&'a str, &'a str), bstd::fs::HomeError> {
        let raw = self.anchor_for_fs();
        let refused = |why| bstd::fs::HomeError { home: raw.into(), why };
        let below = blaze_paths::strip_absolute_prefix(raw)
            .ok_or_else(|| refused(bstd::fs::HomeWhy::NotAbsolute))?;
        let separators = ['/', blaze_paths::preferred_sep(raw)];
        if below.split(separators).any(|part| part == "." || part == "..") {
            return Err(refused(bstd::fs::HomeWhy::Dotted));
        }
        match self {
            HomeRoot::UserHome(home) => Ok((home, HOME_FOLDER)),
            HomeRoot::BlazeHome(raw) => {
                let trimmed = raw.trim_end_matches(separators);
                let Some((parent, leaf)) = blaze_paths::split_parent(trimmed) else {
                    return Err(refused(bstd::fs::HomeWhy::Dotted));
                };
                let parent_root = if blaze_paths::strip_absolute_prefix(parent).is_none() {
                    // Direct child of / or a drive root. Keep the root separator.
                    raw.strip_suffix(below).ok_or_else(|| refused(bstd::fs::HomeWhy::NotAbsolute))?
                } else {
                    parent
                };
                Ok((parent_root, leaf))
            }
        }
    }

    /// Returns the host filesystem path of blaze's `.blaze` root directory:
    /// - [`HomeRoot::BlazeHome`]: `<blaze_home>` directly.
    /// - [`HomeRoot::UserHome`]: `<user_home>/.blaze`.
    #[cfg(feature = "host-path")]
    pub fn store_dir(self) -> StdPathBuf {
        match self {
            HomeRoot::BlazeHome(bh) => StdPathBuf::from(bh),
            HomeRoot::UserHome(uh) => StdPath::new(uh).join(HOME_FOLDER),
        }
    }

    /// Returns an absolute path anchor for opening the filesystem root capability (`open_fs_root`).
    pub fn anchor_for_fs(self) -> &'a str {
        match self {
            HomeRoot::BlazeHome(bh) => bh,
            HomeRoot::UserHome(uh) => uh,
        }
    }

    fn invalid_path(self, error: PathError) -> HomeError {
        let why = match error.why {
            PathWhy::Empty | PathWhy::Parent | PathWhy::NotCanonical => HomeWhy::Dotted,
            PathWhy::Rooted | PathWhy::Forbidden => {
                HomeWhy::Open(crate::cli_util::format_usage_text(&error).as_str().into())
            }
        };
        HomeError { home: self.anchor_for_fs().into(), why }
    }

    fn parent_and_path(self) -> Result<(&'a str, Path), bstd::fs::HomeError> {
        let (parent, folder) = self.split_for_fs()?;
        let path = Path::new(folder).map_err(|error| self.invalid_path(error))?;
        Ok((parent, path))
    }

    /// Private credentials and store data require an owner-only home.
    pub fn open_private(self, cx: &Cx, fs: &Fs) -> Result<Dir<ReadWrite>, bstd::fs::HomeError> {
        let (parent, path) = self.parent_and_path()?;
        self.checked_dir(cx, fs.private_home(cx, parent, &path)?)
    }

    /// Open the home directory for operations that do not require a private home.
    pub fn open_dir(self, cx: &Cx, fs: &Fs) -> Result<Dir<ReadWrite>, bstd::fs::HomeError> {
        let (parent, path) = self.parent_and_path()?;
        self.checked_dir(cx, fs.home(cx, parent, &path)?)
    }

    // Fs::home checks directory metadata through links. Inspect each component
    // beneath its actual driver root before handing the grant to a caller.
    // Missing directories are created lazily by the first publication.
    fn checked_dir(self, cx: &Cx, dir: Dir<ReadWrite>) -> Result<Dir<ReadWrite>, HomeError> {
        let refused = |why| HomeError { home: self.anchor_for_fs().into(), why };
        let fs = dir.world().fs().ok_or_else(|| refused(HomeWhy::NoSecondTree))?;
        let mut parent = fs.root();
        let name = dir.name().name().ok_or_else(|| refused(HomeWhy::Dotted))?;
        for part in name.as_str().split('/') {
            let path = Path::new(part).map_err(|error| self.invalid_path(error))?;
            let stamp = parent.look(cx, &path).map_err(|err| refused(HomeWhy::Fs(err)))?;
            match stamp.look.kind {
                EntryKind::Gone => break,
                EntryKind::Dir => parent = parent.subdir(&path),
                EntryKind::Link | EntryKind::File | EntryKind::Other | EntryKind::Unknown => {
                    return Err(refused(HomeWhy::Fs(FsError {
                        op: FsOp::OpenDir,
                        path: dir.name().clone(),
                        kind: FsKind::Confined(Confined::NotADirectory),
                    })));
                }
            }
        }
        Ok(dir)
    }

    /// Strips a leading `.blaze/` (or `.blaze`) prefix from a `blaze_paths::home::*` constant so
    /// callers can pass canonical path constants directly without duplicating relative literals.
    fn strip_root_prefix(rel: &str) -> &str {
        let trimmed = rel.trim_start_matches(['/', '\\']);
        if trimmed == HOME_FOLDER {
            ""
        } else if let Some(rest) = trimmed.strip_prefix(HOME_FOLDER)
            .filter(|rest| rest.starts_with('/') || rest.starts_with('\\'))
        {
            rest.trim_start_matches(['/', '\\'])
        } else {
            trimmed
        }
    }

    fn subpath_parent_and_path(
        self,
        rel: &str,
        frame: &bstd::mem::Frame,
    ) -> Result<(&'a str, Path), bstd::fs::HomeError> {
        let (parent, folder) = self.split_for_fs()?;
        if rel.starts_with(['/', '\\']) || rel.contains(':') {
            return Err(HomeError { home: self.anchor_for_fs().into(), why: HomeWhy::Dotted });
        }
        let rel = Self::strip_root_prefix(rel);
        let path = if rel.is_empty() {
            Path::new(folder)
        } else {
            let erased = blaze_own::Erased::new(frame);
            let joined = crate::guarded::format_scratch(erased.handle(), format_args!("{folder}/{rel}"));
            Path::new(joined.as_str())
        }.map_err(|error| self.invalid_path(error))?;
        Ok((parent, path))
    }

    /// Opens a subdirectory `rel` beneath blaze's `.blaze` root through `Fs::home`, honoring
    /// `$BLAZE_HOME`. Accepts either bare subpaths (`"run/records"`) or `blaze_paths::home::*`
    /// constants (`".blaze/run/records"`).
    pub fn open_subpath(
        self,
        cx: &Cx,
        fs: &Fs,
        rel: &str,
        frame: &bstd::mem::Frame,
    ) -> Result<Dir<ReadWrite>, bstd::fs::HomeError> {
        let (parent, path) = self.subpath_parent_and_path(rel, frame)?;
        self.checked_dir(cx, fs.home(cx, parent, &path)?)
    }

    /// Opens a private owner-only subdirectory `rel` beneath blaze's `.blaze` root through
    /// `Fs::private_home`, honoring `$BLAZE_HOME`. Accepts either bare subpaths (`"checkouts"`)
    /// or `blaze_paths::home::*` constants (`".blaze/checkouts"`).
    pub fn open_private_subpath(
        self,
        cx: &Cx,
        fs: &Fs,
        rel: &str,
        frame: &bstd::mem::Frame,
    ) -> Result<Dir<ReadWrite>, bstd::fs::HomeError> {
        let (parent, path) = self.subpath_parent_and_path(rel, frame)?;
        self.checked_dir(cx, fs.private_home(cx, parent, &path)?)
    }

    /// Formats `<blaze_home>/<rel>` or `<user_home>/.blaze/<rel>` into `frame`. Accepts either
    /// bare subpaths (`"run/records"`) or `blaze_paths::home::*` constants (`".blaze/run/records"`).
    pub fn format_subpath<'f>(
        self,
        rel: &str,
        frame: &'f bstd::mem::Frame,
    ) -> blaze_own::String<&'f bstd::mem::Frame> {
        let rel = Self::strip_root_prefix(rel);
        match self {
            HomeRoot::BlazeHome(bh) => {
                let base = bh.trim_end_matches(['/', blaze_paths::preferred_sep(bh)]);
                if rel.is_empty() {
                    blaze_own::text::format(frame, format_args!("{base}"))
                } else {
                    blaze_own::text::format(frame, format_args!("{base}/{rel}"))
                }
            }
            HomeRoot::UserHome(uh) => {
                let base = uh.trim_end_matches(['/', blaze_paths::preferred_sep(uh)]);
                if rel.is_empty() {
                    blaze_own::text::format(frame, format_args!("{base}/{HOME_FOLDER}"))
                } else {
                    blaze_own::text::format(frame, format_args!("{base}/{HOME_FOLDER}/{rel}"))
                }
            }
        }
    }

    /// Returns the user `$HOME` path when rooted under `$HOME/.blaze`, or `None` for `$BLAZE_HOME`.
    pub fn user_home_dir(self) -> Option<&'a str> {
        match self {
            HomeRoot::UserHome(uh) => Some(uh),
            HomeRoot::BlazeHome(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::HomeRoot;
    use bstd::fs::HomeWhy;

    #[test]
    fn home_requires_relative_subpaths_and_no_linked_components() {
        let io = bstd::Io::sim(42);
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("filesystem") };
        let home = HomeRoot::BlazeHome("/home");
        for path in ["/outside", "../outside", r"\outside", "C:/outside", "run/../outside"] {
            let result = home.open_subpath(&cx, &fs, path, cx.frame());
            assert!(result.is_err_and(|error| error.why == HomeWhy::Dotted), "{path}");
        }
        let Ok(dir) = home.open_dir(&cx, &fs) else { panic!("lazy home") };
        let Some(link) = dir.name().child("run") else { panic!("child") };
        assert!(io.with_sim(|sim| sim.symlink(&link, "/outside")).is_some(), "simulation");
        assert!(home.open_subpath(&cx, &fs, "run/live", cx.frame()).is_err());
    }

    #[test]
    fn open_private_subpath_honors_blaze_home_and_rejects_symlinks() {
        let io = bstd::Io::sim(43);
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("filesystem") };
        let home = HomeRoot::BlazeHome("/custom/blaze-home");
        for path in ["/outside", "../outside", r"\outside", "C:/outside", "checkouts/../outside"] {
            let result = home.open_private_subpath(&cx, &fs, path, cx.frame());
            assert!(result.is_err_and(|error| error.why == HomeWhy::Dotted), "{path}");
        }
        let Ok(checkouts) = home.open_private_subpath(&cx, &fs, "checkouts", cx.frame()) else {
            panic!("private subpath under BLAZE_HOME");
        };
        assert_eq!(checkouts.name().name().map(|n| n.as_str()), Some("custom/blaze-home/checkouts"));
        let Ok(stripped) = home.open_private_subpath(&cx, &fs, ".blaze/checkouts", cx.frame()) else {
            panic!("private subpath stripping .blaze prefix");
        };
        assert_eq!(stripped.name().name().map(|n| n.as_str()), Some("custom/blaze-home/checkouts"));
        let Ok(dir) = home.open_dir(&cx, &fs) else { panic!("lazy home") };
        let Some(link) = dir.name().child("linked") else { panic!("child") };
        assert!(io.with_sim(|sim| sim.symlink(&link, "/outside")).is_some(), "simulation");
        assert!(home.open_private_subpath(&cx, &fs, "linked/sub", cx.frame()).is_err());
    }

    #[test]
    fn validate_both_home_sources_before_splitting() {
        assert!(HomeRoot::UserHome("relative").split_for_fs().is_err_and(|e| e.why == HomeWhy::NotAbsolute));
        assert!(HomeRoot::BlazeHome("/a/../b").split_for_fs().is_err_and(|e| e.why == HomeWhy::Dotted));
        assert!(HomeRoot::BlazeHome("/b").split_for_fs().is_ok_and(|pair| pair == ("/", "b")));
        assert!(HomeRoot::BlazeHome(r"C:\b\").split_for_fs().is_ok_and(|pair| pair == (r"C:\", "b")));
        #[cfg(unix)]
        assert!(HomeRoot::BlazeHome(r"/a/b\").split_for_fs().is_ok_and(|pair| pair == ("/a", r"b\")));
    }
}
