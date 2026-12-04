//! A folder removed with everything beneath it ([`Dir::remove_dir_all`], std's
//! `fs::remove_dir_all`), built on what is here already: a bounded [`Dir::walk`] lists each
//! folder once (`Effect::Entries`), each file, link or other entry is removed as it is listed
//! (`Effect::Remove`: a link is removed itself, never followed), and the folders are then
//! removed deepest first (`Effect::RemoveDir`), the start last.
//!
//! - **Bounded by its caller.** The walk's [`WalkLimits`] have no default: a tree larger than
//!   the caller said stops with [`WalkError::Limit`] naming where, with what was removed
//!   before it removed (the removal is not a transaction; nothing is put back).
//! - **The folders' stack is in the caller's frame**: one [`Path`] (a refcount) a folder,
//!   no recursion, constant native stack however deep.
//! - **Durability is the start's.** Every removal beneath the start is unsynced; the start's
//!   own removal is as durable as the call says ([`Dir::remove_dir_synced`] syncs the names of
//!   the folder it was in). Once the start's name is durably gone nothing beneath it can be
//!   reached, so a crash after a `_synced` call returned keeps the whole tree gone; after an
//!   `_unsynced` one, any part of it may come back.
//! - **Nothing there is done**, as a remove of a file is; a file at the start is
//!   [`FsKind::NotADirectory`] naming it, from the walk, and nothing is removed.
//! - **No retry, nothing skipped.** A removal the driver refuses (a file made in a folder
//!   after its listing, so the folder is not empty) stops the call with that error, naming the
//!   folder.

use core::convert::Infallible;

use blaze_mem::Frame;

use super::{Dir, Durable, EntryKind, FsError, FsKind, FsOp, ReadWrite, Unsynced, WalkError, WalkLimits};
use crate::{
    Stopped,
    cx::Cx,
    path::{Path, PathError},
};

/// What [`Dir::remove_dir_all`] takes besides the folder.
#[blaze::args]
pub struct RemoveAllOpts<'f> {
    /// The bounds of the walk that finds what to remove: no default.
    pub limits: WalkLimits,
    /// Where the walk's stack and the folders still to remove are kept.
    pub frame: &'f Frame,
}

/// What a [`Dir::remove_dir_all`] removed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RemovedAll {
    /// Files, links and other entries removed.
    pub entries: u64,
    /// Folders removed, the start included; 0 when nothing was there.
    pub folders: u32,
}

impl Dir<ReadWrite> {
    /// The folder `path` and everything beneath it removed, as durably as `durable` says for
    /// the folder's own name ([`Dir::remove_dir_all_unsynced`] or
    /// [`Dir::remove_dir_all_synced`], chosen at run time). Cost: one listing a folder, one
    /// removal an entry and a folder, within `opts.limits`.
    pub fn remove_dir_all(&self, cx: &Cx, path: &Path, opts: RemoveAllOpts<'_>, durable: Durable) -> Result<RemovedAll, WalkError<Infallible>> {
        match durable {
            Durable::No => self.remove_dir_all_unsynced(cx, path, opts, Unsynced::No),
            Durable::Started => self.remove_dir_all_unsynced(cx, path, opts, Unsynced::Started),
            Durable::Barrier => self.remove_all_in(cx, path, opts, Durable::Barrier),
            Durable::Yes => self.remove_dir_all_synced(cx, path, opts),
        }
    }

    /// The folder `path` and everything beneath it removed, with nothing synced (the start's
    /// directory's sync begun for [`Unsynced::Started`]): a crash may bring any of it back.
    pub fn remove_dir_all_unsynced(&self, cx: &Cx, path: &Path, opts: RemoveAllOpts<'_>, unsynced: Unsynced) -> Result<RemovedAll, WalkError<Infallible>> {
        self.remove_all_in(cx, path, opts, Durable::from(unsynced))
    }

    /// The folder `path` and everything beneath it removed, and the names of the folder it was
    /// in synced: a crash keeps it gone, and with it all that was beneath it.
    pub fn remove_dir_all_synced(&self, cx: &Cx, path: &Path, opts: RemoveAllOpts<'_>) -> Result<RemovedAll, WalkError<Infallible>> {
        self.remove_all_in(cx, path, opts, Durable::Yes)
    }

    fn remove_all_in(&self, cx: &Cx, path: &Path, opts: RemoveAllOpts<'_>, durable: Durable) -> Result<RemovedAll, WalkError<Infallible>> {
        let RemoveAllOpts { limits, frame } = opts;
        // Each folder listed beneath the start, in the walk's pre-order: a folder before any
        // folder beneath it, so the reverse removes the deepest first.
        let mut folders: blaze_own::Vec<Path, &Frame> = blaze_own::Vec::new_in(frame);
        let mut entries = 0u64;
        let walked = self
            .walk(cx, Some(path), limits, frame, |listed, enter| {
                if let Some(folder) = listed.folder()
                    && folder.as_str() != path.as_str()
                {
                    // clone: the folder's path, a refcount.
                    if folders.try_push(folder.clone()).is_err() {
                        let stopped = Stopped::OutOfMemory { arena: "bstd::fs remove_dir_all", asked: size_of::<Path>() };
                        return Err(Stop::Fs(FsError::new(FsOp::RemoveDir, &self.beneath(folder), FsKind::Stopped(stopped))));
                    }
                }
                for i in 0..listed.len() {
                    match listed.kind(i) {
                        EntryKind::Dir => enter.enter(i),
                        // Gone between its listing and its stamp: already what this call makes.
                        EntryKind::Gone => {}
                        EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Unknown => {
                            let entry = listed.path(i).map_err(Stop::Name)?;
                            self.remove_unsynced(cx, &entry, Unsynced::No).map_err(Stop::Fs)?;
                            entries += 1;
                        }
                    }
                }
                Ok(())
            })
            .map_err(flatten)?;
        if walked.folders == 0 {
            return Ok(RemovedAll { entries: 0, folders: 0 });
        }
        let mut removed = RemovedAll { entries, folders: 0 };
        while let Some(folder) = folders.pop() {
            self.remove_dir_unsynced(cx, &folder, Unsynced::No).map_err(WalkError::Fs)?;
            removed.folders += 1;
        }
        self.remove_dir(cx, path, durable).map_err(WalkError::Fs)?;
        removed.folders += 1;
        Ok(removed)
    }
}

/// Why the removing visitor stopped the walk.
enum Stop {
    Fs(FsError),
    Name(PathError),
}

/// The walk's error with the visitor's folded into the walk's own variants: a removal's
/// failure is [`WalkError::Fs`], a name no path holds [`WalkError::Name`], so the visitor's
/// variant is never made.
fn flatten(error: WalkError<Stop>) -> WalkError<Infallible> {
    match error {
        WalkError::Visit(Stop::Fs(fs)) | WalkError::Fs(fs) => WalkError::Fs(fs),
        WalkError::Visit(Stop::Name(name)) | WalkError::Name(name) => WalkError::Name(name),
        WalkError::Limit { folder, limit } => WalkError::Limit { folder, limit },
        WalkError::NotAFolder { entry, kind } => WalkError::NotAFolder { entry, kind },
        WalkError::NoSuchEntry { folder, index } => WalkError::NoSuchEntry { folder, index },
    }
}

/// On the simulation: a tree is removed whole and counted, nothing beside it is touched, a
/// tree past its bound is refused naming the limit, and nothing there is done.
#[cfg(test)]
mod tests {
    use core::time::Duration;

    use super::{RemoveAllOpts, RemovedAll};
    use crate::{
        fs::{Content, Durable, WalkError, WalkLimit, WalkLimits},
        io::Io,
        mem::TASK_FRAME,
        path::Path,
    };

    const WIDE: WalkLimits = WalkLimits { folders: 64, entries: 1024, depth: 16 };

    fn path(raw: &str) -> Path {
        match Path::new(raw) {
            Ok(path) => path,
            Err(_) => panic!("a test's path is relative and plain"),
        }
    }

    #[test]
    fn a_tree_goes_whole_and_its_neighbour_stays() {
        let io = Io::sim(21);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let dir = fs.root();
        for folder in ["t", "t/b", "t/b/d", "keep"] {
            if dir.make_dir_synced(&cx, &path(folder)).is_err() {
                panic!("the simulated disk makes {folder}");
            }
        }
        for raw in ["t/a", "t/b/c", "t/b/d/e", "t/b/d/f", "keep/x"] {
            if dir.publish_synced(&cx, &path(raw), Content::bytes(raw.as_bytes())).is_err() {
                panic!("the simulated disk takes {raw}");
            }
        }
        let removed = dir.remove_dir_all_synced(&cx, &path("t"), RemoveAllOpts { limits: WIDE, frame: cx.frame() });
        assert!(matches!(removed, Ok(RemovedAll { entries: 4, folders: 3 })), "four files and t, t/b, t/b/d");
        assert!(matches!(dir.stat(&cx, &path("t")), Ok(None)), "the tree is gone");
        assert!(matches!(dir.stat(&cx, &path("keep/x")), Ok(Some(_))), "its neighbour stays");
        let again = dir.remove_dir_all(&cx, &path("t"), RemoveAllOpts { limits: WIDE, frame: cx.frame() }, Durable::No);
        assert!(matches!(again, Ok(RemovedAll { entries: 0, folders: 0 })), "nothing there is done");
    }

    #[test]
    fn a_tree_past_its_bound_is_refused_naming_the_limit() {
        let io = Io::sim(22);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let dir = fs.root();
        for folder in ["deep", "deep/1", "deep/1/2", "deep/1/2/3"] {
            if dir.make_dir_synced(&cx, &path(folder)).is_err() {
                panic!("the simulated disk makes {folder}");
            }
        }
        if dir.publish_synced(&cx, &path("deep/1/2/3/f"), Content::bytes(b"f")).is_err() {
            panic!("the simulated disk takes a file");
        }
        let shallow = WalkLimits { folders: 64, entries: 1024, depth: 1 };
        let refused = dir.remove_dir_all_synced(&cx, &path("deep"), RemoveAllOpts { limits: shallow, frame: cx.frame() });
        assert!(matches!(refused, Err(WalkError::Limit { limit: WalkLimit::Depth(1), .. })), "a depth past the bound is refused");
        assert!(matches!(dir.stat(&cx, &path("deep/1/2/3/f")), Ok(Some(_))), "nothing below the refusal was removed");
    }
}
