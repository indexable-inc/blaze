//! A flushed OS watch can vouch only for the interval starting at the
//! persisted answer’s cursor. A new stream starts with a full sweep.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use super::server::identity;
use crate::journal_driver::{HelperStart, Me, ReplayPolicy};
use crate::journal_sweep::{ChangedSince, JournalPlant, Stored, Taken, Where, judge};
use bstd::fs::{Cursor, Dir, Fs, Lost, ReadWrite};
use bstd::mem::Frame;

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
    #[cfg(test)]
    PathCreated(PathBuf),
    #[cfg(test)]
    PathRemoved(PathBuf),
    #[cfg(test)]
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
        self.epoch = self.epoch.saturating_add(1);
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
            if root.map_or(true, |r| r == name.as_path()) {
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
            #[cfg(not(test))]
            WatchEvent::PathModified(path) => self.changed(&path),
            #[cfg(test)]
            WatchEvent::PathModified(path) | WatchEvent::PathCreated(path) | WatchEvent::PathRemoved(path) => self.changed(&path),
            #[cfg(test)]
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
        let Some(watch) = self.roots.get_mut(root) else { return };
        if scanned_epoch != u64::MAX && scanned_epoch == watch.epoch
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
    os: &'static bstd::entry::Os,
    trees: BTreeMap<PathBuf, RegisteredTree>,
}

struct RegisteredTree {
    root_id: (u64, u64),
    native: Native,
    consumed: Cursor,
}

impl OsWatcher {
    pub(super) fn new(os: &'static bstd::entry::Os) -> Self {
        Self { os, trees: BTreeMap::new() }
    }

    pub(super) fn register(&mut self, set: &mut DirtyWatchSet, root: &Path) -> io::Result<()> {
        set.register_root(root.to_path_buf())?;
        let watch = set.roots.get(root).ok_or_else(|| io::Error::other("missing registered root"))?;
        if watch.state == WatchState::Exact && self.trees.contains_key(root) {
            return Ok(());
        }
        // Rebuilding coverage cannot certify the preceding gap. The caller
        // already took that full-sweep decision before registration.
        let epoch = watch.epoch;
        drop(self.trees.remove(root));
        match arm(self.os, root) {
            Ok(mut tree) => {
                if poll_tree(set, root, &mut tree.native) {
                    if !root.symlink_metadata().is_ok_and(|meta| meta.is_dir() && identity(&meta) == tree.root_id) {
                        set.invalidate(Some(root), &RescanReason::CoverageLost);
                        return Ok(());
                    }
                    drop(self.trees.insert(root.to_path_buf(), tree));
                    set.mark_rescan_complete(root, epoch);
                }
            }
            Err(error) => report(set, root, &error),
        }
        Ok(())
    }

    // A cursor names the lower bound of the dirty set until take_dirty
    // consumes it. A status poll must never advance that lower bound.
    pub(super) fn checkpoint(&mut self, root: &Path) -> (Cursor, Cursor) {
        let Some(tree) = self.trees.get_mut(root) else { return (Cursor::None, Cursor::None) };
        let now = tree.native.cursor;
        (core::mem::replace(&mut tree.consumed, now), now)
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
                    if root.symlink_metadata().is_ok_and(|meta| meta.is_dir() && identity(&meta) == tree.root_id) {
                        return;
                    }
                    set.invalidate(Some(root), &RescanReason::CoverageLost);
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

// Start from a canonical directory and recheck its identity after the flush.
fn arm(os: &'static bstd::entry::Os, root: &Path) -> io::Result<RegisteredTree> {
    let meta = root.symlink_metadata()?;
    if !meta.is_dir() {
        return Err(io::Error::other("workspace watch root must be a directory"));
    }
    let root_id = identity(&meta);
    let tree = Native::new(os, root)?;
    if identity(&root.symlink_metadata()?) != root_id {
        return Err(io::Error::other("workspace root changed during watch registration"));
    }
    Ok(RegisteredTree { root_id, native: tree, consumed: Cursor::None })
}

// The native driver owns FSEvents or fanotify (inotify on unprivileged
// Linux). Wait for history AND a flush barrier before trusting a batch.
struct Native {
    driver: blaze_core::Native,
    base: PathBuf,
    root: PathBuf,
    caught_up: bool,
    cursor: Cursor,
}

impl Native {
    fn new(os: &bstd::entry::Os, root: &Path) -> io::Result<Self> {
        use blaze_core::{DirName, Driver, Effect, Tag};
        #[cfg(target_os = "macos")]
        let (base, dir, cursor) = (root, DirName::Root, Cursor::None);
        #[cfg(target_os = "linux")]
        let (base, dir, cursor) = {
            // Linux journals named directories only. A new stream gets
            // a fresh sequence domain, never continued after a restart.
            let base = root.parent().ok_or(io::ErrorKind::Unsupported)?;
            let name = root.file_name().and_then(|s| s.to_str()).and_then(blaze_core::FileName::new)
                .ok_or(io::ErrorKind::InvalidInput)?;
            let mut bytes = [0; 8];
            use blaze_sys::linux::{RandomFlags, getrandom};
            if getrandom(&mut bytes, RandomFlags::NONE).map_err(io::Error::other)? != bytes.len() {
                return Err(io::Error::other("short blazed journal identifier"));
            }
            // The existing cursor codec calls its (journal ID, sequence)
            // representation Sim. Only this live stream can vouch for it.
            let cursor = Cursor::Sim { journal: u64::from_le_bytes(bytes), next: 0 };
            (base, DirName::Named(name), cursor)
        };
        let mut driver = blaze_core::native_in(os, base, 1)?;
        driver.submit(&mut vec![Effect::Journal { dir, since: Cursor::None, tag: Tag(1) }]);
        Ok(Self { driver, base: base.to_owned(), root: root.to_owned(), caught_up: false, cursor })
    }

    fn poll(&mut self, set: &mut DirtyWatchSet) -> io::Result<Option<RescanReason>> {
        use blaze_core::{Done, Driver, Effect, Tag, wait::Deadline};
        let deadline = Deadline::after(self.driver.now(), crate::journal_sweep::JOURNAL_WAIT);
        let mut completions = Vec::new();
        let mut flushing = false;
        let mut flushed = false;
        while !flushed {
            if deadline.passed(self.driver.now()) {
                return Ok(Some(RescanReason::CoverageLost));
            }
            if self.caught_up && !flushing {
                self.driver.submit(&mut vec![Effect::Flush { watch: Tag(1), tag: Tag(2) }]);
                flushing = true;
            }
            if self.driver.poll(&mut completions, deadline) == 0 {
                return Ok(Some(RescanReason::CoverageLost));
            }
            for reply in completions.drain(..) {
                match reply.done {
                    Done::Journaled(batch) if reply.tag == Tag(1) => {
                        if batch.whole == Some(Lost::Dropped) || batch.lost.iter().any(|(_, why)| *why == Lost::Dropped) {
                            return Ok(Some(RescanReason::QueueOverflow));
                        }
                        if batch.whole.is_some() || !batch.lost.is_empty() || batch.itself
                            || (self.caught_up && !batch.caught_up)
                        {
                            return Ok(Some(RescanReason::CoverageLost));
                        }
                        self.caught_up = batch.caught_up;
                        #[cfg(target_os = "macos")]
                        {
                            // Check every transition, including status polls. A dirty
                            // batch must advance the cursor. Otherwise a command that
                            // fails after draining it could leave a matching old answer.
                            if !matches!(batch.cursor, Cursor::FsEvents { .. })
                                || (!batch.files.is_empty() && batch.cursor == self.cursor)
                                || (self.cursor != Cursor::None
                                    && judge(Some(self.cursor), batch.cursor, None, JournalPlant::None).is_some())
                            {
                                return Ok(Some(RescanReason::CoverageLost));
                            }
                            self.cursor = batch.cursor;
                        }
                        #[cfg(target_os = "linux")]
                        if batch.cursor != Cursor::None {
                            return Ok(Some(RescanReason::CoverageLost));
                        }
                        #[cfg(target_os = "linux")]
                        if !batch.files.is_empty() {
                            let Cursor::Sim { next, .. } = &mut self.cursor else {
                                return Ok(Some(RescanReason::CoverageLost));
                            };
                            *next = next.checked_add(1).ok_or_else(|| io::Error::other("watch sequence exhausted"))?;
                        }
                        for name in &batch.files {
                            let path = self.base.join(name.as_str());
                            if !path.starts_with(&self.root) {
                                return Ok(Some(RescanReason::CoverageLost));
                            }
                            set.apply_event(WatchEvent::PathModified(path));
                        }
                    }
                    Done::Flushed if flushing && !flushed && reply.tag == Tag(2) => flushed = true,
                    Done::Failed(error) => return Err(io::Error::other(error.0)),
                    unexpected => return Err(io::Error::other(format!("unexpected watch reply {}", unexpected.kind().name()))),
                }
            }
        }
        Ok(None)
    }
}

pub(super) struct Coverage {
    pub(super) watcher: OsWatcher,
    pub(super) dirty: DirtyWatchSet,
}

impl Coverage {
    pub(super) fn take(&mut self, root: &Path) -> Batch {
        // Remember any gap before rearming. A new stream only certifies
        // future intervals, even if its first flush succeeds.
        self.watcher.poll_root(&mut self.dirty, root);
        let dirty = self.dirty.take_dirty(root);
        if let Err(error) = self.watcher.register(&mut self.dirty, root) {
            return Batch {
                root: root.to_path_buf(),
                dirty: DirtySnapshot::FullRescan {
                    epoch: 0, reason: RescanReason::WatcherError(error.to_string()),
                },
                cursors: (Cursor::None, Cursor::None),
            };
        }
        Batch { root: root.to_path_buf(), dirty, cursors: self.watcher.checkpoint(root) }
    }
}

pub(super) struct Batch {
    pub(super) root: PathBuf,
    pub(super) dirty: DirtySnapshot,
    pub(super) cursors: (Cursor, Cursor),
}

// Only the serialized command and its scoped threads may consult these
// watches. Each query takes a fresh batch after its own marker probes.
#[derive(Clone)]
struct Active {
    cwd: PathBuf,
    coverage: Option<Arc<Mutex<Coverage>>>,
}

static CURRENT: Mutex<Option<Active>> = Mutex::new(None);

pub(super) fn in_request<T>(request: super::Request, execute: impl FnOnce() -> T) -> io::Result<T> {
    struct Clear;
    impl Drop for Clear {
        fn drop(&mut self) {
            drop(CURRENT.lock().unwrap_or_else(|error| error.into_inner()).take());
        }
    }
    let mut slot = CURRENT.lock().map_err(|_| io::Error::other("blazed watch batch poisoned"))?;
    if slot.is_some() {
        return Err(io::Error::other("overlapping blazed requests"));
    }
    *slot = Some(Active { cwd: request.cwd, coverage: request.coverage });
    drop(slot);
    let _clear = Clear;
    Ok(execute())
}

pub(crate) struct Shipped<'a> {
    pub(crate) me: Me,
    pub(crate) start: HelperStart<'a>,
    pub(crate) replay: ReplayPolicy,
}

impl ChangedSince for Shipped<'_> {
    const NAME: &'static str = "blazed";

    fn changed_since<'f>(
        &self, cx: &bstd::Cx, fs: &Fs, root: &Dir<ReadWrite>, home: &Dir<ReadWrite>,
        clock: &bstd::clock::Clock, stored: Stored<'_>, frame: &'f Frame,
    ) -> Result<Taken<'f>, crate::CliError> {
        let current = CURRENT.lock().map_err(|_| crate::CliError::Text { what: "blazed watch batch poisoned" })?.clone();
        let Some(Active { cwd, coverage }) = current else {
            let start = match &self.start {
                HelperStart::None => HelperStart::None,
                HelperStart::Detached { spawner, exe, root, home } => HelperStart::Detached {
                    spawner: spawner.clone(), exe, root, home: *home,
                },
            };
            return crate::journal_driver::Shipped { me: self.me, start, replay: self.replay }
                .changed_since(cx, fs, root, home, clock, stored, frame);
        };
        // A remote command still owns the caller's cwd for guest paths. It
        // cannot certify the checkout with that directory's journal.
        let Some(coverage) = coverage else {
            return Ok(Taken::direct_sweep(clock, frame));
        };
        if cwd.to_str().map(crate::journal_driver::checkout_key_of) != Some(self.me.checkout) {
            return Ok(Taken::direct_sweep(clock, frame));
        }
        // The ignore and target marker reads must fall inside the interval
        // certified by the flush, including when a request asks twice.
        let cx = cx.until(clock.after(crate::journal_sweep::JOURNAL_WAIT));
        let mut taken = Taken::begin_for(&cx, fs, root, clock, stored, frame)?;
        let batch = coverage.lock().map_err(|_| crate::CliError::Text { what: "blazed watch coverage poisoned" })?.take(&cwd);
        let now = batch.cursors.1;
        if now == Cursor::None || batch.root != cwd {
            return Ok(Taken::direct_sweep(clock, frame));
        }
        let exact = batch.covers(stored);
        let mut names: &[&str] = &[];
        if exact {
            if let DirtySnapshot::Dirty { paths, .. } = &batch.dirty {
                let slots = frame.alloc_slice_fill_with(paths.len(), |_| "");
                for (slot, path) in slots.iter_mut().zip(paths) {
                    let Some(name) = path.to_str() else { return Ok(Taken::direct_sweep(clock, frame)) };
                    *slot = frame.alloc_str(name);
                }
                names = slots;
            }
        }
        // A cold/overflowed stream can issue a fresh cursor, but never
        // vouch for the interval preceding it. NoCursor marks every row.
        let since = if exact { stored } else { Stored::NONE };
        taken.vouched(since, names, now);
        Ok(taken)
    }
}

impl Batch {
    pub(super) fn covers(&self, stored: Stored<'_>) -> bool {
        let (before, now) = self.cursors;
        // Taken::vouched reads the first checkout unit. An ambiguous stored
        // answer must never select a different start from the one it reads.
        let mut checkout = stored.units().filter(|(kind, name, _)| *kind == Where::Checkout.byte() && name.is_empty());
        !matches!(self.dirty, DirtySnapshot::FullRescan { .. })
            && (before != now || matches!(self.dirty, DirtySnapshot::Clean { .. }))
            && judge(Some(before), now, None, JournalPlant::None).is_none()
            && checkout.next().map_or(false, |(_, _, cursor)| cursor == before)
            && checkout.next().is_none()
    }
}
