//! Disposable filesystem hints. Only a verified scan can acknowledge lost coverage.
//! Watch the directory before listing it so edits during registration remain queued.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};

use super::server::identity;

pub(super) const MAX_TRACKED_DIRTY_PATHS: usize = 4096;
const MAX_ROOTS: usize = 16;
const MAX_PATH: usize = blaze_core::FileName::JOINED_MOST;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum RescanReason {
    QueueOverflow,
    DirtyLimitExceeded,
    WatcherError(String),
    OsWatcherUnavailable,
    UnregisteredRoot,
    CoverageLost,
}

#[derive(Debug, PartialEq, Eq)]
enum WatchState {
    Exact,
    FullRescanNeeded { reason: RescanReason },
}

#[derive(Debug)]
pub(super) enum WatchEvent {
    PathModified(PathBuf),
    #[cfg(any(test, target_os = "linux"))]
    PathCreated(PathBuf),
    #[cfg(any(test, target_os = "linux"))]
    PathRemoved(PathBuf),
    #[cfg(any(test, target_os = "linux"))]
    PathRenamed { from: PathBuf, to: PathBuf },
    QueueOverflow { root: Option<PathBuf> },
    WatcherError { root: Option<PathBuf>, detail: String },
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum DirtySnapshot {
    Clean { epoch: u64 },
    Dirty { epoch: u64, paths: BTreeSet<PathBuf> },
    FullRescan { epoch: u64, reason: RescanReason },
}

struct WorkspaceWatch {
    epoch: u64,
    paths: BTreeSet<PathBuf>,
    state: WatchState,
}

impl WorkspaceWatch {
    fn invalidate(&mut self, reason: RescanReason) {
        self.epoch = self.epoch.saturating_add(1);
        self.paths.clear();
        self.state = WatchState::FullRescanNeeded { reason };
    }

    fn record(&mut self, relative: &Path) {
        if self.epoch == u64::MAX || relative.as_os_str().is_empty() || relative.as_os_str().len() > MAX_PATH {
            self.invalidate(RescanReason::CoverageLost);
            return;
        }
        // Even a repeated write during a scan must invalidate its completion.
        self.epoch += 1;
        if self.state != WatchState::Exact || self.paths.contains(relative) {
            return;
        }
        if self.paths.len() >= MAX_TRACKED_DIRTY_PATHS {
            self.paths.clear();
            self.state = WatchState::FullRescanNeeded { reason: RescanReason::DirtyLimitExceeded };
        } else {
            self.paths.insert(relative.to_path_buf());
        }
    }
}

#[derive(Default)]
pub(super) struct DirtyWatchSet {
    roots: BTreeMap<PathBuf, WorkspaceWatch>,
}

impl DirtyWatchSet {
    /// Registration and events use absolute, canonical names, including the old name on removal.
    pub(super) fn register_root(&mut self, root: PathBuf) -> io::Result<()> {
        if !root.is_absolute() || root.as_os_str().len() > MAX_PATH || root.components().any(|c| c == std::path::Component::ParentDir) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a canonical workspace root"));
        }
        if self.roots.len() >= MAX_ROOTS && !self.roots.contains_key(&root) {
            return Err(io::Error::other("blazed workspace watch limit reached"));
        }
        self.roots.entry(root).or_insert_with(|| WorkspaceWatch {
            epoch: 0,
            paths: BTreeSet::new(),
            state: WatchState::Exact,
        });
        Ok(())
    }

    fn invalidate(&mut self, root: Option<&Path>, reason: &RescanReason) {
        for (name, watch) in &mut self.roots {
            if root.is_none_or(|r| r == name.as_path()) {
                watch.invalidate(reason.clone());
            }
        }
    }

    fn changed(&mut self, path: &Path) {
        if !path.is_absolute() || path.components().any(|c| c == std::path::Component::ParentDir) {
            self.invalidate(None, &RescanReason::CoverageLost);
            return;
        }
        for (root, watch) in &mut self.roots {
            if let Ok(relative) = path.strip_prefix(root) {
                watch.record(relative);
            } else if root.starts_with(path) {
                watch.invalidate(RescanReason::CoverageLost);
            }
        }
    }

    pub(super) fn apply_event(&mut self, event: WatchEvent) {
        match event {
            #[cfg(not(any(test, target_os = "linux")))]
            WatchEvent::PathModified(path) => self.changed(&path),
            #[cfg(any(test, target_os = "linux"))]
            WatchEvent::PathModified(path) | WatchEvent::PathCreated(path) | WatchEvent::PathRemoved(path) => self.changed(&path),
            #[cfg(any(test, target_os = "linux"))]
            WatchEvent::PathRenamed { from, to } => {
                self.changed(&from);
                self.changed(&to);
            }
            WatchEvent::QueueOverflow { root } => self.invalidate(root.as_deref(), &RescanReason::QueueOverflow),
            WatchEvent::WatcherError { root, detail } => {
                let reason = if detail.len() <= MAX_PATH {
                    RescanReason::WatcherError(detail)
                } else {
                    RescanReason::WatcherError(String::from("watch error exceeded diagnostic size limit"))
                };
                self.invalidate(root.as_deref(), &reason);
            }
        }
    }

    /// Drain exact changes. Lost coverage stays visible until a successful scan.
    pub(super) fn take_dirty(&mut self, root: &Path) -> DirtySnapshot {
        let Some(watch) = self.roots.get_mut(root) else {
            return DirtySnapshot::FullRescan { epoch: 0, reason: RescanReason::UnregisteredRoot };
        };
        let epoch = watch.epoch;
        match &watch.state {
            WatchState::Exact if watch.paths.is_empty() => DirtySnapshot::Clean { epoch },
            WatchState::Exact => DirtySnapshot::Dirty { epoch, paths: core::mem::take(&mut watch.paths) },
            WatchState::FullRescanNeeded { reason } => DirtySnapshot::FullRescan { epoch, reason: reason.clone() },
        }
    }

    /// A saturated epoch can no longer distinguish concurrent edits. Keep it invalid forever.
    pub(super) fn mark_rescan_complete(&mut self, root: &Path, scanned_epoch: u64) {
        if let Some(watch) = self.roots.get_mut(root)
            && scanned_epoch != u64::MAX && scanned_epoch == watch.epoch
            && matches!(watch.state, WatchState::FullRescanNeeded { .. })
        {
            watch.state = WatchState::Exact;
        }
    }

    pub(super) fn counts(&self) -> (u64, u64, u64) {
        let mut dirty = 0;
        let mut full = 0;
        for watch in self.roots.values() {
            dirty += u64::try_from(watch.paths.len()).unwrap_or(u64::MAX);
            full += u64::from(watch.state != WatchState::Exact);
        }
        (u64::try_from(self.roots.len()).unwrap_or(u64::MAX), dirty, full)
    }
}

pub(super) struct OsWatcher {
    trees: BTreeMap<PathBuf, RegisteredTree>,
}

struct RegisteredTree {
    root_id: (u64, u64),
    native: Native,
}

impl OsWatcher {
    pub(super) fn new() -> Self {
        Self { trees: BTreeMap::new() }
    }

    pub(super) fn register(&mut self, set: &mut DirtyWatchSet, root: &Path) -> io::Result<()> {
        set.register_root(root.to_path_buf())?;
        let watch = set.roots.get(root).ok_or_else(|| io::Error::other("missing registered root"))?;
        if watch.state == WatchState::Exact && self.trees.contains_key(root) {
            return Ok(());
        }
        // A complete walk rebuilds only watch coverage. Content verification
        // belongs to the command. Drain edits made during the walk before
        // acknowledging the epoch, even if the previous tree was discarded.
        let epoch = watch.epoch;
        drop(self.trees.remove(root));
        match arm(root) {
            Ok(mut tree) => {
                if poll_tree(set, root, &mut tree.native) {
                    drop(self.trees.insert(root.to_path_buf(), tree));
                    set.mark_rescan_complete(root, epoch);
                }
            }
            Err(error) => report(set, root, &error),
        }
        Ok(())
    }

    pub(super) fn poll(&mut self, set: &mut DirtyWatchSet) {
        self.trees.retain(|root, tree| poll_tree(set, root, &mut tree.native));
    }

    /// Moving an ancestor can replace the directory at this name without
    /// notifying a watch on the old inode. Check identity at request entry.
    pub(super) fn poll_root(&mut self, set: &mut DirtyWatchSet, root: &Path) {
        let Some(tree) = self.trees.get_mut(root) else { return };
        match root.symlink_metadata() {
            Ok(meta) if meta.is_dir() && identity(&meta) == tree.root_id => {
                if poll_tree(set, root, &mut tree.native) {
                    return;
                }
            }
            Ok(_) => set.invalidate(Some(root), &RescanReason::CoverageLost),
            Err(error) => report(set, root, &error),
        }
        drop(self.trees.remove(root));
    }
}

fn poll_tree(set: &mut DirtyWatchSet, root: &Path, tree: &mut Native) -> bool {
    match tree.poll(set) {
        Ok(None) => true,
        Ok(Some(reason)) => {
            if reason == RescanReason::QueueOverflow {
                set.apply_event(WatchEvent::QueueOverflow { root: Some(root.to_path_buf()) });
            } else {
                set.invalidate(Some(root), &reason);
            }
            false
        }
        Err(error) => {
            report(set, root, &error);
            false
        }
    }
}

fn report(set: &mut DirtyWatchSet, root: &Path, error: &io::Error) {
    if error.kind() == io::ErrorKind::Unsupported {
        set.invalidate(Some(root), &RescanReason::OsWatcherUnavailable);
    } else {
        set.apply_event(WatchEvent::WatcherError { root: Some(root.to_path_buf()), detail: error.to_string() });
    }
}

// A partial walk never counts as exact. Drop all its descriptors on error and
// retry registration at the next request. Refuse symlink entries during the walk.
fn arm(root: &Path) -> io::Result<RegisteredTree> {
    let meta = root.symlink_metadata()?;
    if !meta.is_dir() {
        return Err(io::Error::other("workspace watch root must be a directory"));
    }
    let root_id = identity(&meta);
    let mut tree = Native::new()?;
    let mut dirs = vec![root.to_path_buf()];
    let mut remaining = 16_384;
    while let Some(dir) = dirs.pop() {
        tree.add(&dir, true)?;
        for entry in std::fs::read_dir(dir)? {
            if remaining == 0 {
                return Err(io::Error::other("workspace watch walk limit reached"));
            }
            remaining -= 1;
            let entry = entry?;
            let kind = entry.file_type()?;
            let path = entry.path();
            if kind.is_dir() {
                if dirs.len() >= blaze_sys::fs_watch::MAX_WATCHED_FDS {
                    return Err(io::Error::other("workspace directory watch limit reached"));
                }
                dirs.push(path);
            } else if kind.is_file() {
                tree.add(&path, false)?;
            } else {
                return Err(io::Error::other(format!("non-regular watch entry {}", path.display())));
            }
        }
    }
    if identity(&root.symlink_metadata()?) != root_id {
        return Err(io::Error::other("workspace root changed during watch registration"));
    }
    Ok(RegisteredTree { root_id, native: tree })
}

#[cfg(target_os = "macos")]
struct Native {
    watcher: blaze_sys::fs_watch::FsWatcher,
    paths: Vec<(PathBuf, bool)>,
}

#[cfg(target_os = "macos")]
impl Native {
    fn new() -> io::Result<Self> {
        let watcher = blaze_sys::fs_watch::FsWatcher::new().map_err(io::Error::other)?;
        Ok(Self { watcher, paths: Vec::new() })
    }

    fn add(&mut self, path: &Path, directory: bool) -> io::Result<()> {
        let mut buf = [0; MAX_PATH + 1];
        let name = blaze_sys::Path::in_buffer(path.as_os_str().as_encoded_bytes(), &mut buf).map_err(io::Error::other)?;
        let token = blaze_sys::fs_watch::WatchToken(u32::try_from(self.paths.len()).map_err(io::Error::other)?);
        self.watcher.watch_path(name, token).map_err(io::Error::other)?;
        self.paths.push((path.to_path_buf(), directory));
        Ok(())
    }

    fn poll(&mut self, set: &mut DirtyWatchSet) -> io::Result<Option<RescanReason>> {
        let mut events = [blaze_sys::fs_watch::WatchEvent::EMPTY; 64];
        let n = self.watcher.wait(blaze_sys::Timespec::ZERO, &mut events).map_err(io::Error::other)?;
        for event in &events[..n] {
            let index = usize::try_from(event.token.0).map_err(io::Error::other)?;
            let Some((path, directory)) = self.paths.get(index) else {
                return Ok(Some(RescanReason::CoverageLost));
            };
            // kqueue reports the directory inode without naming changed children.
            if *directory || event.needs_rearm {
                return Ok(Some(RescanReason::CoverageLost));
            }
            set.apply_event(WatchEvent::PathModified(path.clone()));
        }
        Ok((n == events.len()).then_some(RescanReason::QueueOverflow))
    }
}

// Use the named events from blaze-sys on Linux. FsWatcher's token-only view
// discards IN_Q_OVERFLOW (wd = -1) and the two sides of a directory rename.
#[cfg(target_os = "linux")]
struct Native {
    fd: blaze_sys::linux::OwnedFd,
    dirs: BTreeMap<i32, PathBuf>,
}

#[cfg(target_os = "linux")]
impl Native {
    fn new() -> io::Result<Self> {
        use blaze_sys::linux::{InotifyFlags, inotify_init1};
        let fd = inotify_init1(InotifyFlags::NONBLOCK.with(InotifyFlags::CLOSE_ON_EXEC)).map_err(io::Error::other)?;
        Ok(Self { fd, dirs: BTreeMap::new() })
    }

    fn add(&mut self, path: &Path, directory: bool) -> io::Result<()> {
        use blaze_sys::linux::{InotifyMask as M, inotify_add_watch};
        if !directory {
            return Ok(());
        }
        if self.dirs.len() >= blaze_sys::fs_watch::MAX_WATCHED_FDS {
            return Err(io::Error::other("workspace inotify limit reached"));
        }
        let mut buf = [0; MAX_PATH + 1];
        let name = blaze_sys::Path::in_buffer(path.as_os_str().as_encoded_bytes(), &mut buf).map_err(io::Error::other)?;
        let mask = M::ONLY_DIR.with(M::NO_FOLLOW).with(M::CREATE).with(M::DELETE)
            .with(M::MODIFY).with(M::ATTRIB).with(M::CLOSE_WRITE).with(M::MOVED_FROM)
            .with(M::MOVED_TO).with(M::DELETE_SELF).with(M::MOVE_SELF);
        let wd = inotify_add_watch(self.fd.fd(), name, mask).map_err(io::Error::other)?;
        if self.dirs.insert(wd.0, path.to_path_buf()).is_some() {
            return Err(io::Error::other("workspace contains aliased inotify directories"));
        }
        Ok(())
    }

    fn poll(&mut self, set: &mut DirtyWatchSet) -> io::Result<Option<RescanReason>> {
        use blaze_sys::linux::{InotifyEvents, InotifyMask as M, read};
        use std::os::unix::ffi::OsStrExt;
        let mut buf = [0; 8192];
        // A short read can leave a longer record queued. Drain through EAGAIN,
        // with a bounded work budget so a busy writer cannot stall the server.
        for _ in 0..16 {
            let n = match read(self.fd.fd(), &mut buf) {
                Ok(0) => return Ok(Some(RescanReason::CoverageLost)),
                Ok(n) => n,
                Err(blaze_sys::Errno::Again) => return Ok(None),
                Err(error) => return Err(io::Error::other(error)),
            };
            let mut moved = None;
            for event in InotifyEvents::new(&buf[..n]) {
                if event.mask.contains(M::OVERFLOW) {
                    return Ok(Some(RescanReason::QueueOverflow));
                }
                if event.name.is_empty() || event.mask.contains(M::IS_DIR) {
                    return Ok(Some(RescanReason::CoverageLost));
                }
                let Some(dir) = self.dirs.get(&event.watch.0) else {
                    return Ok(Some(RescanReason::CoverageLost));
                };
                let path = dir.join(std::ffi::OsStr::from_bytes(event.name));
                if let Some((cookie, from)) = moved.take() {
                    if event.mask.contains(M::MOVED_TO) && cookie == event.cookie {
                        set.apply_event(WatchEvent::PathRenamed { from, to: path });
                        continue;
                    }
                    set.apply_event(WatchEvent::PathRemoved(from));
                }
                if event.mask.contains(M::MOVED_FROM) {
                    moved = Some((event.cookie, path));
                } else if event.mask.contains(M::DELETE) {
                    set.apply_event(WatchEvent::PathRemoved(path));
                } else if event.mask.contains(M::MOVED_TO) || event.mask.contains(M::CREATE) {
                    set.apply_event(WatchEvent::PathCreated(path));
                } else {
                    set.apply_event(WatchEvent::PathModified(path));
                }
            }
            // The destination may arrive in a later read or lie outside this tree.
            if let Some((_, from)) = moved {
                set.apply_event(WatchEvent::PathRemoved(from));
            }
        }
        Ok(Some(RescanReason::QueueOverflow))
    }
}
