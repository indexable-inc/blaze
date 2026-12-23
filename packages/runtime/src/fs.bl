//! Files (packages/runtime/std.md, "Capabilities" and "Files: whether bytes reached the
//! disk is in the type"): [`Fs`] gives directories, a [`Dir<P>`] gives files beneath it by
//! relative [`Path`] only, a [`File<P>`] gives positional reads and writes. `P` is
//! [`ReadOnly`] or [`ReadWrite`]; the methods that change anything are on `Dir<ReadWrite>`
//! and `File<ReadWrite>` only, and narrowing ([`Dir::subdir`], [`Dir::read_only`],
//! [`File::read_only`]) never widens.
//! Resolve names through the supplied directory. A validated relative name can still cross a symlink.
//!
//! **Durability is said at every call, and nothing syncs unasked.** Every call that changes a
//! file or a name comes in three forms:
//!
//! | form | takes | waits for the device |
//! |---|---|---|
//! | `x_unsynced` | [`Unsynced`] (`No`, or `Started`: write-back begun, nothing waited for) | never |
//! | `x_synced` | nothing more | yes: the file's bytes, then its directory's names |
//! | `x` | [`Durable`], the policy as a value | when it is `Durable::Yes` |
//!
//! The first two exist because an effect cannot depend on a run-time value: code that must
//! not wait for the device calls `_unsynced` and cannot reach a sync. There is no default.
//!
//! **Whether a file's bytes reached the disk is its type.** A [`Written`] may hold bytes
//! still in the page cache; [`Written::flush`] is the wait and gives a [`Flushed`].
//! [`Flushed::clone_to`] exists on `Flushed` alone (a clone of a file with unflushed bytes
//! makes the kernel write them out first, hundreds of times the clone's own cost);
//! `copy_to`, a plain write of the bytes, is on both. A `Flushed` says its bytes had reached
//! the disk when it was made: a write through another handle after that makes them unflushed
//! again, which no type sees and the simulation counts
//! ([`crate::disk::DiskCounts::forced_writeback`]).
//!
//! **Say what a path should hold.** [`Dir::publish`] makes a path hold a [`Content`] (bytes,
//! a clone of a flushed file, a copy of any file, a flushed file with ranges changed),
//! replaced all at once by a rename, and says [`How`] it did it. [`Dir::publish_new`] makes a
//! path that is its content's digest hold it once, never replacing it, so that several
//! processes may publish one name at once: what is there already is the content ([`Put`]).
//!
//! **What a crash keeps**, on the simulated disk ([`crate::disk`]):
//!
//! | call | after a crash the path holds |
//! |---|---|
//! | `publish_synced` returned | exactly the content |
//! | `publish_unsynced` returned | what it held durably before, or any prefix of the content |
//! | `publish_new_synced` returned (made or held) | exactly the content |
//! | `publish_new_unsynced` returned | nothing, or any prefix of the content (or the content, if it was durable before) |
//! | `remove_synced` returned | nothing |
//! | `remove_unsynced` returned | nothing, or what it held |
//! | an append, a write at an offset or a cut, then `flush` returned | every byte of them |
//! | the same with no flush | a prefix of them |
//!
//! **No hidden buffer.** Every append and write is handed to the driver by the call that
//! makes it. A writer that keeps bytes back is another type, [`Buffered`], whose buffer its
//! maker sized, whose pushes say whether they kept or wrote ([`Pushed`]), and which is linear:
//! it cannot be dropped with bytes it never wrote.
//!
//! **Finishing.** A `File<ReadWrite>` is linear: it holds a [`ReadWrite`], which is
//! `#[blaze::linear]`, so leaving one is a compile error. It ends with
//! [`File::close_synced`] (a [`Flushed`]), [`File::close_unsynced`] (a [`Written`]) or
//! [`File::close`] with a [`Durable`]: closing never syncs unasked and never skips a sync
//! unasked. A panic that unwinds past one closes nothing and flushes nothing: there is no
//! handle to close (effects name files), so its abandonment path is its writes left
//! unflushed, as a crash would find them. A `File<ReadOnly>`, a `Written`, a `Flushed` and a
//! [`Dir`] of either rights are not linear: dropping one loses nothing. The positional ops in
//! flight, [`File::read_into`] and [`File::write_from`], are [`Pending`] values.
//!
//! **What blaze-core's effects decide for runtime today.**
//!
//! - Each file is a name under the driver's root and an `Io`: effects name files, not
//!   handles. So a read-only narrowing is the type's alone, not the OS's, and an open is
//!   beneath its directory by the name's form (no root, no `..`), not by the kernel's
//!   resolution: a symbolic link inside a directory is followed by the driver. Both need an
//!   open that returns a handle with rights, resolved beneath a directory.
//! - A rename is one of two effects: an `_unsynced` call's is `Effect::RenameUnsynced`,
//!   which syncs nothing; a `_synced` call's is `Effect::Rename`, which syncs both
//!   directories (`F_FULLFSYNC` on macOS; the simulation as the drivers do) before it
//!   completes, so its `sync_names` pays no second sync. Which one goes is the call's types: the unsynced
//!   rename takes the caller's [`Unsynced`], the synced one gives the proof `sync_names`
//!   takes.
//! - A directory's names are synced by an effect (`Effect::SyncDir`), which every `_synced`
//!   name change and [`Dir::sync_names`] wait for; the driver's root is named
//!   `DirName::Root` there, so a name directly beneath it is synced as any other.
//! - [`Unsynced::Started`] begins the file's write-back (`Effect::WriteBack`) once the
//!   change is made, and for a name change its directory's sync (`Effect::SyncDir`), and
//!   waits for neither: their ends are dropped as they arrive. A write-back makes no file, so
//!   one still in flight brings nothing back of a file removed or renamed away meanwhile.
//! - A directory is there once made, by [`Dir::make_dir`] (`Effect::MakeDir`) or by a file's
//!   making under it. One made by a file's making is durable as it is made, whichever effect
//!   made it (blaze-core's folders rule, on `Effect`): so a `_synced` call, whose last steps
//!   sync its file and its name into its directory, is durable from the root down, in a
//!   directory an earlier `_unsynced` call or `create` made too. Before 2026-11-20 it was not:
//!   `publish_synced` placed its temporary file with a truncate that made the directory and
//!   synced only the names in it, so a crash lost the published file with the directory. One
//!   made by `make_dir` is durable once its parent is synced (`make_dir_synced`). A directory
//!   stays until [`Dir::remove_dir`] removes it, which it does only when
//!   it is empty: the last file under it going leaves it there, as on a real disk (the
//!   conformance suite, blaze-core's `conform/fs.rs`, holds the simulated disk to that).
//! - A read's bytes come back in a buffer the driver made (`Done::Read`), so
//!   [`File::read_all`] and `copy_to` pass through one global allocation each read; the page
//!   pool (std.md, S1f) replaces it with a view.

use alloc::{format, string::String, sync::Arc, vec::Vec};
use core::{fmt, marker::PhantomData, num::NonZero};

use blaze_core::{DirName, Done, Effect, FileName, Tag};
use blaze_mem::Frame;
use crate::mem::scratch_oom;
use blaze_own::{Alloc, DropWith, LinearGuard, Share as _, cap::Vec as CapVec};

use blaze_budget::{Budget, Over};
use blaze_int::Cast;
use crate::{
    Plant, Stopped,
    cx::Cx,
    disk::dir_of,
    io::{Ends, Io},
    mem::Bytes,
    path::Path,
    pending::{self, Pending},
    unfinished::Unfinished,
};

#[cfg(test)]
pub(crate) fn test_path(raw: &str) -> Path {
    match Path::new(raw) {
        Ok(path) => path,
        Err(_) => panic!("a test's path is relative and plain"),
    }
}

// The folders above the start folder, read-only.
mod ancestors;
pub use ancestors::{AboveShown, Ancestor, AncestorError, AncestorKind};

// Many paths looked at in one effect: the batched stat; and sorted paths of many folders, each
// folder listed whole or its paths stamped, chosen by a count (`Dir::facts_of`).
mod looks;
pub use looks::{ByCount, EachPath, Facts, FactsError, Look, Looks, Strategy, Whole};
#[cfg(test)]
pub(crate) use looks::SkipsLast;

// A file read whose length the caller knows: one read of len + 1, no stat before it.
mod read_sized;
pub use read_sized::SizedError;

// A whole file mapped read-only (`Dir::map_read`, `Dir::open_map_read`, `Dir::map_read_advised`):
// a large plain array read in place.
mod map_read;
pub use map_read::MapRead;

// Writing a large record once, in place (`Dir::reserve`): backed by `Effect::MapWrite`.
mod reserve;

// The boot the files are read in (`Fs::boot`): the files capability's own fact (D104 B1).
mod boot;

// A walk over folders, bounded by its caller: the visitor chooses each folder's sub-folders.
mod walk;

// Directories made empty and removed empty (`Dir::make_dir`, `Dir::remove_dir`).
mod dirs;

// A folder removed with all beneath it, bounded by a walk (`Dir::remove_dir_all`).
mod remove_all;
pub use remove_all::{RemoveAllOpts, RemovedAll};

// A file's permission bits set (`Dir::set_mode`) and one path looked at itself (`Dir::look`).
mod mode;
pub use mode::{FileMode, LookAt, ModeError};

// A temporary folder made beneath a directory held, finished linearly (`Dir::temp_dir`).
mod temp_dir;
pub use temp_dir::{KeptDir, TEMP_PREFIX_MOST, TempDir, TempDirError};

// What changed beneath a folder since a saved place in the system's journal of changes, asked
// with no process having been alive in between (`Dir::changes_since`).
mod journal;
pub use journal::{CHANGES_MOST, Changes, HeldChanges, JournalError, ReplayTimes};

// A folder made the user's alone (`Dir::make_private`): the journal helper's socket folder.
mod private;
pub use private::PrivateError;

// Linear group-commit file transactions (`Dir::txn`): N publishes/renames/removals, 1 dir sync.
mod txn;
pub use txn::{Committed, Txn};

// Zero-alloc typed linear filesystem requests, handles, and sans-IO machines (`blaze_core::request`).
pub mod req;
pub use req::{
    AtomicPublishError, AtomicPublishMachine, AtomicPublishOpts, DirectAtomicPublishError,
    DirectAtomicPublishOpts, publish_atomic_direct, publish_atomic_machine,
};
// Filesystem-aware optimization capabilities, typed sans-IO planners, and thin runtime mount probe.
pub mod opts;
pub mod probe;
pub use opts::{
    AlignBytes, BlockSize, ByteRange, CaseSensitivity, CopyPlan, CopyPolicy, CowCommitSyncPlan,
    DioRange, DirScanPlan, DirectIoPolicy, FileLen, FileOffset, FsCapFlags, FsCaps, FsCapsOpts,
    FsOptError, PreallocPlan, PreallocPolicy, ReadAccess, ReadPlan, SyncPlan, TrimPlan, TrimPolicy,
};
pub use probe::{FsProbeError, probe_dir_caps};
#[cfg(any(target_os = "macos", target_os = "linux"))]
pub use probe::probe_fd_caps;
pub use blaze_core::{Cursor, Lost, MapAdvice, Mapping};
#[cfg(test)]
pub(crate) use dirs::DirsPlant;
#[cfg(test)]
pub(crate) use walk::WalkPlant;
pub use walk::{Enter, WalkError, WalkLimit, WalkLimits, Walked};

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::ReadOnly {}
    impl Sealed for super::ReadWrite {}
    impl Sealed for super::Subtree {}
    impl Sealed for super::Flat {}
}

/// What a holder may do: [`ReadOnly`] or [`ReadWrite`].
pub trait Rights: sealed::Sealed {
    const WRITE: bool;
}

/// How far beneath a directory a [`Dir`] may reach: [`Subtree`] (this folder and every descendant
/// beneath it) or [`Flat`] (this folder's direct children only; no `subdir`, no `walk`, no `/`
/// in a [`Leaf`]). Narrowing (`Dir::flat`) is monotone and never widens.
pub trait Scope: sealed::Sealed {
    const RECURSIVE: bool;
}

/// This folder and every descendant beneath it (the default scope of [`Dir`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Subtree;

/// Direct children of this folder only: cannot traverse into subdirectories (`subdir` and `walk`
/// do not exist on `Dir<P, Flat>`), and operations accept only single-segment [`Leaf`] names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Flat;

impl Scope for Subtree {
    const RECURSIVE: bool = true;
}

impl Scope for Flat {
    const RECURSIVE: bool = false;
}

/// A single-segment entry name inside one folder: a valid [`Path`] containing no `/` separator.
/// Used by [`Dir<P, Flat>`] so directory traversal is ruled out by the type system.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)] // clone: refcount over FileName
pub struct Leaf(Path);

/// Why [`Leaf::new`] refused a name.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum LeafError {
    /// Not a valid relative [`Path`] (empty, rooted, `.`, `..`, `\`, or NUL).
    Path(crate::path::PathError),
    /// Contains a `/` separator and therefore names a nested path rather than a direct child.
    Nested { raw: Path },
}

impl fmt::Display for LeafError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LeafError::Path(e) => fmt::Display::fmt(e, f),
            LeafError::Nested { raw } => {
                write!(f, "leaf name {:?} contains `/`: a flat Dir accesses only direct children", raw.as_str())
            }
        }
    }
}

impl core::error::Error for LeafError {}

impl Leaf {
    /// Parses `raw` as a single-segment leaf name with no `/` separator.
    pub fn new(raw: &str) -> Result<Leaf, LeafError> {
        let path = Path::new(raw).map_err(LeafError::Path)?;
        if path.as_str().as_bytes().contains(&b'/') {
            return Err(LeafError::Nested { raw: path });
        }
        Ok(Leaf(path))
    }

    /// This leaf as a single-segment [`Path`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_path(&self) -> &Path {
        &self.0
    }

    /// This leaf's UTF-8 text.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

/// Reads only.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReadOnly;

/// Reads and changes. Linear (`#[blaze::linear]`), so a `File<ReadWrite>`, which holds one, is
/// finished with one of [`File::close`]'s forms (see the module's doc): neither `Copy` nor `Clone`, and made
/// only here. A `Dir<ReadWrite>` uses `PhantomData<fn() -> ReadWrite>` to name the
/// permission without owning a token.
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct ReadWrite(Unfinished);

impl ReadWrite {
    /// The right to change a file, held by the `File` its caller's caller opened.
    #[track_caller]
    fn held() -> ReadWrite {
        ReadWrite(Unfinished::new("fs::File<ReadWrite>", "close(cx, durable), close_synced(cx) or close_unsynced(unsynced)"))
    }

    /// The file it was held by was closed: the one way a `ReadWrite` ends.
    #[blaze::consumes]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn finished(self) {
        let ReadWrite(unfinished) = self;
        unfinished.finished();
    }
}

impl Rights for ReadOnly {
    const WRITE: bool = false;
}
impl Rights for ReadWrite {
    const WRITE: bool = true;
}

/// What an entry of a listing is ([`Entries::kind`]): blaze-core's, one byte each.
pub use blaze_core::Kind as EntryKind;

/// What is directly in one folder ([`Dir::entries`], or the directory itself,
/// [`Dir::own_entries`]): each entry's own name, kind and length as columns, sorted by the
/// names' bytes, read by index (`0..len()`) or found by name. No `Vec` of pairs is made: a
/// caller that wants one entry's path asks for that one ([`Entries::path`]).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: a test keeping what it saw
pub struct Entries {
    listing: blaze_core::Listing,
    /// The folder listed, beneath the directory it was asked of; `None` for that directory.
    path: Option<Path>,
}

impl Entries {
    /// The folder listed, beneath the directory it was asked of; `None` when the listing is of
    /// that directory itself.
    pub fn folder(&self) -> Option<&Path> {
        self.path.as_ref()
    }

    pub fn len(&self) -> usize {
        self.listing.len()
    }

    pub fn is_empty(&self) -> bool {
        self.listing.is_empty()
    }

    /// Entry `i`'s own name: one part, UTF-8, never `.` or `..`.
    #[track_caller]
    pub fn name(&self, i: usize) -> &str {
        self.listing.leaf(i).as_str()
    }

    #[track_caller]
    pub fn kind(&self, i: usize) -> EntryKind {
        self.listing.kind(i)
    }

    /// Entry `i`'s length in bytes (a symbolic link's own, not followed).
    #[track_caller]
    pub fn len_of(&self, i: usize) -> u64 {
        self.listing.stamp(i).size
    }

    /// Whether entry `i` has an execute bit set (of its own mode, a link not followed).
    #[track_caller]
    pub fn executable(&self, i: usize) -> bool {
        self.listing.stamp(i).executable()
    }

    /// Entry `i`'s full [`Look`] metadata from the directory listing (`getattrlistbulk` on macOS).
    #[track_caller]
    pub fn look(&self, i: usize) -> Look {
        Look::of(&self.listing.stamp(i))
    }

    /// Entry `i`'s raw Unix mode bits from the directory listing (a link not followed).
    #[track_caller]
    pub fn mode(&self, i: usize) -> u32 {
        self.listing.stamp(i).mode
    }

    /// The kinds, in the names' order: a walk that wants the folders reads a byte each.
    pub fn kinds(&self) -> &[EntryKind] {
        self.listing.kinds()
    }

    /// The index of the entry named `name` (one part), by binary search.
    pub fn find(&self, name: &str) -> Option<usize> {
        self.listing.find(name)
    }

    /// Each entry's own name and kind, in order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, EntryKind)> + '_ {
        self.listing.iter().zip(self.listing.kinds()).map(|((leaf, _), kind)| (leaf.as_str(), *kind))
    }

    /// Entry `i`'s path beneath the directory the listing was asked of (`folder/name`, or
    /// `name` for that directory's own listing), made; refused for a name a [`Path`] cannot
    /// hold (one with a `\`, which Unix allows).
    #[track_caller]
    pub fn path(&self, i: usize) -> Result<Path, crate::path::PathError> {
        match &self.path {
            Some(folder) => {
                // alloc: one path made, the caller's.
                let joined = format!("{}/{}", folder.as_str(), self.name(i));
                Path::new(&joined)
            }
            None => Path::new(self.name(i)),
        }
    }
}

/// What a file or directory is, and the [`Stamp`] of this version of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Meta {
    pub len: u64,
    pub dir: bool,
    pub stamp: Stamp,
}

/// What identifies one version of a file, from the call that found it: equal stamps of one
/// name at two looks say its bytes did not change between them, with one exception below.
/// Compared whole, for equality only; nothing of it is ordered or read alone.
///
/// macOS fills it from the `getattrlistbulk` that lists a directory (`ATTR_CMN_DEVID`,
/// `FILEID`, `MODTIME`, `CHGTIME`: one call per buffer of entries, where a `stat` each costs
/// a call each), Linux from `fstatat`/`statx` of each entry; the simulation's change on every
/// write, as each write moves its times.
///
/// What it cannot prove: a write that keeps the length and lands within the file system's
/// clock step of the look before it (a racy write) leaves the stamp equal. A caller trusts an
/// equal stamp only when its times are more than that step before the first look began (the
/// sweep's `settled`); a file system with no inode numbers, or none that are stable (some
/// network mounts, FAT), gives stamps that prove nothing, which `ino == 0` says.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Stamp {
    pub len: u64,
    /// The content's last change, in ns since the epoch on the file system's clock.
    pub modified_ns: u64,
    /// The inode's last change (a chmod, a rename, a link): every change moves it.
    pub changed_ns: u64,
    /// The inode and the device it is on: a file replaced by a rename, or one on another
    /// mount, has another pair.
    pub ino: u64,
    pub dev: u64,
}

impl Meta {
    fn of(meta: &blaze_core::Meta) -> Meta {
        let stamp = Stamp {
            len: meta.len,
            modified_ns: meta.modified_ns,
            changed_ns: meta.changed_ns,
            ino: meta.ino,
            dev: meta.dev,
        };
        Meta { len: meta.len, dir: meta.dir, stamp }
    }
}


/// Replace a whole file beneath `dir`. A single-component path uses `dir` itself.
/// On Linux and macOS the native world's root must exist. The worker creates
/// missing subdirectories and an exclusive sibling, syncs its bytes, closes
/// it, renames it over the destination and syncs the parent. Other drivers
/// own the same operation through [`Effect::Write`]. Windows requires a
/// portable name for the directory and file to exclude device aliases and
/// alternate data streams. Windows checks parent links before publication,
/// so callers must prevent concurrent changes to the parent chain during
/// the path-based IOCP operation. The IOCP driver removes its temporary file
/// on ordinary errors but can leave it behind on panic. A failed directory
/// sync or stopped wait can be reported after the new name has become visible.
pub fn write_atomic(cx: &Cx, dir: &Dir<ReadWrite>, path: &Path, data: &[u8]) -> Result<(), FsError> {
    let name = dir.beneath(path);
    // A stopped request must not debit the quota or stamp an unsubmitted write.
    cx.stopped(&dir.io).map_err(|stop| FsError::new(FsOp::Publish, &name, FsKind::Stopped(stop)))?;
    #[cfg(target_os = "windows")]
    crate::path::RelPath::parse(name.as_str()).map_err(|err| driver_error(FsOp::Publish, &name, &err))?;

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    if dir.io.is_native_driver() {
        let root = dir.io.native_root_dir()
            .ok_or_else(|| FsError::new(FsOp::Publish, &name, FsKind::NoRootDescriptor))?;
        return publish_native(cx, dir, crate::rt::IoRoot::Pinned(&root), &name, data, true);
    }

    // Both drivers create missing parents by name. Check even a narrowed
    // directory's own prefix, which may already contain a link or junction.
    if dir.io.is_sim() || cfg!(target_os = "windows") {
        let root = Fs::new(dir.io.share()).root();
        match root.check_confined_leaf(cx, FsOp::Publish, &name, &Path::of(name.share()))? {
            Some(EntryKind::File | EntryKind::Gone | EntryKind::Link) => {}
            Some(EntryKind::Dir) => return Err(FsError::new(FsOp::Publish, &name, FsKind::IsADirectory)),
            Some(EntryKind::Other | EntryKind::Unknown) | None => {
                return Err(FsError::new(FsOp::Publish, &name, FsKind::Confined(Confined::NotADirectory)));
            }
        }
    }
    let len = u64::try_from(data.len()).map_err(|err| driver_error(FsOp::Publish, &name, &err))?;
    within(&dir.io, dir.quota.as_deref(), FsOp::Publish, &name, len, || {
        // alloc: the driver owns the payload until the effect completes.
        let bytes = data.to_vec();
        let file = name.share();
        match call(&dir.io, cx, FsOp::Publish, &name, |tag| Effect::Write { file, bytes, tag })? {
            Done::Written => {
                dir.io.waited_for_device();
                dir.io.names_synced();
                Ok(())
            }
            done => Err(unexpected(FsOp::Publish, &name, done)),
        }
    })
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn publish_native(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    root: crate::rt::IoRoot<'_>,
    name: &FileName,
    data: &[u8],
    synced: bool,
) -> Result<(), FsError> {
    let len = u64::try_from(data.len()).map_err(|err| driver_error(FsOp::Publish, name, &err))?;
    within(&dir.io, dir.quota.as_deref(), FsOp::Publish, name, len, || {
        dir.io.stamp_native_publish(name, data, synced);
        crate::rt::publish_off_thread(cx, root, name.as_str(), data, synced).map_err(|err| match err {
            crate::rt::NativeLockErr::Stopped(s) => FsError::new(FsOp::Publish, name, FsKind::Stopped(s)),
            crate::rt::NativeLockErr::Driver(msg) => driver_error(FsOp::Publish, name, &msg),
        })
    })
}

/// An exclusive file lock acquired through [`Dir::lock_exclusive`]: call [`FileLock::unlock`] on
/// the result-bearing path so unlock failures surface as typed [`FsError`]s; `Drop` performs a
/// bounded fallback unlock only if the lock was dropped early (e.g. on error/unwind).
enum FileLockKind {
    Sim { io: Io, tag: blaze_core::Tag },
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    Native(crate::rt::NativeLock),
}

/// Outcome of a bounded read performed through a held [`FileLock`]'s root capability.
pub enum BoundedRead<'a> {
    Absent,
    Oversized,
    Grew,
    Whole(blaze_own::Vec<u8, blaze_own::Alloc<'a>>),
}

pub struct FileLock {
    kind: FileLockKind,
    dir: Dir<ReadWrite>,
    name: FileName,
    unlocked: bool,
}

impl FileLock {
    /// Reads `path` (bounded at `max_bytes` before allocating) through the exact directory and
    /// root capability that acquired this lock — eliminating both cross-world misuse and any
    /// TOCTOU window if the root pathname is renamed or replaced while the lock is held.
    pub fn read_bounded<'a>(
        &self,
        cx: &Cx,
        path: &Path,
        max_bytes: u64,
        single_read_plant: bool,
        alloc: blaze_own::Alloc<'a>,
    ) -> Result<BoundedRead<'a>, FsError> {
        let name = self.dir.beneath(path);
        match &self.kind {
            FileLockKind::Sim { .. } => {
                let file = match self.dir.open_read(cx, path) {
                    Ok(file) => file,
                    Err(error) if error.kind == FsKind::NotFound => return Ok(BoundedRead::Absent),
                    Err(error) => return Err(error),
                };
                let len_u64 = match file.len(cx) {
                    Ok(len) => len,
                    Err(error) if error.kind == FsKind::NotFound => return Ok(BoundedRead::Absent),
                    Err(error) => return Err(error),
                };
                if len_u64 > max_bytes {
                    return Ok(BoundedRead::Oversized);
                }
                let too_long = || FsError::new(FsOp::Read, &name, FsKind::TooLong { len: len_u64 });
                let len = usize::try_from(len_u64).map_err(|_| too_long())?;
                let cap = len.checked_add(1).ok_or_else(too_long)?;
                let mut bytes = blaze_own::Vec::with_capacity_in(cap, alloc);
                bytes.resize(cap, 0u8);
                let mut filled = 0usize;
                while filled < cap {
                    let step_off = Cast::<usize, u64>::widen(filled);
                    let Some(dst) = bytes.as_mut_slice().get_mut(filled..) else {
                        break;
                    };
                    let n = file.read_into(dst, step_off).wait(cx)?;
                    if n == 0 {
                        break;
                    }
                    filled += n;
                    if single_read_plant {
                        break;
                    }
                }
                if filled > len {
                    return Ok(BoundedRead::Grew);
                }
                bytes.truncate(filled);
                Ok(BoundedRead::Whole(bytes))
            }
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            FileLockKind::Native(native) => {
                match crate::rt::read_bounded_under_lock_off_thread(cx, native, name.as_str(), max_bytes, single_read_plant, alloc) {
                    Ok(crate::rt::NativeBoundedRead::Absent) => Ok(BoundedRead::Absent),
                    Ok(crate::rt::NativeBoundedRead::Oversized) => Ok(BoundedRead::Oversized),
                    Ok(crate::rt::NativeBoundedRead::Grew) => Ok(BoundedRead::Grew),
                    Ok(crate::rt::NativeBoundedRead::Whole(bytes)) => Ok(BoundedRead::Whole(bytes)),
                    Err(crate::rt::NativeLockErr::Stopped(s)) => Err(FsError::new(FsOp::Read, &name, FsKind::Stopped(s))),
                    Err(crate::rt::NativeLockErr::Driver(msg)) => Err(driver_error(FsOp::Read, &name, &msg)),
                }
            }
        }
    }

    /// Atomically publishes `whole` at `path` (unsynced, [`Durable::No`]) through the exact
    /// directory and root capability that acquired this lock — never waiting for device flush and
    /// eliminating both cross-world misuse and post-lock root-rename TOCTOU windows.
    pub fn publish_unsynced(&self, cx: &Cx, path: &Path, whole: &[u8]) -> Result<(), FsError> {
        match &self.kind {
            FileLockKind::Sim { .. } => self.dir.publish(cx, path, Content::bytes(whole), Durable::No).map(|_| ()),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            FileLockKind::Native(native) => {
                let name = self.dir.beneath(path);
                publish_native(cx, &self.dir, crate::rt::IoRoot::Locked(native), &name, whole, false)
            }
        }
    }

    /// Atomically publishes `whole` at `path` (synced, [`Durable::Yes`]: file synced before rename
    /// and parent directory synced after) through the exact directory and root capability that
    /// acquired this lock.
    pub fn publish_synced(&self, cx: &Cx, path: &Path, whole: &[u8]) -> Result<(), FsError> {
        match &self.kind {
            FileLockKind::Sim { .. } => self.dir.publish_synced(cx, path, Content::bytes(whole)).map(|_| ()),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            FileLockKind::Native(native) => {
                let name = self.dir.beneath(path);
                publish_native(cx, &self.dir, crate::rt::IoRoot::Locked(native), &name, whole, true)
            }
        }
    }

    /// Explicitly releases the file lock under `cx`, surfacing any `Done::Failed` or stop error.
    /// Marks the lock released ONLY after receiving confirmation so `Drop` still performs its
    /// bounded fallback unlock if an explicit unlock fails or times out.
    pub fn unlock(mut self, cx: &Cx) -> Result<(), FsError> {
        match &mut self.kind {
            FileLockKind::Sim { io, tag } => {
                let lock = *tag;
                match call(io, cx, FsOp::Publish, &self.name, |t| Effect::Unlock { lock, tag: t })? {
                    Done::Unlocked => {
                        self.unlocked = true;
                        Ok(())
                    }
                    Done::Failed(error) => Err(FsError::new(FsOp::Publish, &self.name, FsKind::Driver(error.0))),
                    other => Err(unexpected(FsOp::Publish, &self.name, other)),
                }
            }
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            FileLockKind::Native(native) => {
                crate::rt::unlock_off_thread(cx, native).map_err(|err| match err {
                    crate::rt::NativeLockErr::Stopped(s) => FsError::new(FsOp::Publish, &self.name, FsKind::Stopped(s)),
                    crate::rt::NativeLockErr::Driver(msg) => driver_error(FsOp::Publish, &self.name, &msg),
                })?;
                self.unlocked = true;
                Ok(())
            }
        }
    }
}

impl Drop for FileLock {
    fn drop(&mut self) {
        if self.unlocked {
            return;
        }
        if let FileLockKind::Sim { io, tag } = &self.kind {
            let lock = *tag;
            let req = io.submit(|t| Effect::Unlock { lock, tag: t });
            let until = blaze_core::wait::Deadline::after(io.now(), core::time::Duration::from_secs(5));
            let _ = io.settle(req, until, "blaze_runtime::fs::FileLock unlock");
        }
    }
}

/// How durable a change must be when its call returns. A required argument: no file call has
/// a default (packages/runtime/std.md, "Files").
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Durable {
    /// Nothing is asked of the device: derived data, lost or torn by a power failure and
    /// made again.
    No,
    /// Writeback of the bytes is begun and not waited for (`Effect::WriteBack`; for a name
    /// change, its directory's `Effect::SyncDir`). It promises nothing a crash keeps; a
    /// later flush has less to wait for, and a file whose write-back has ended is clean.
    Started,
    /// Ordering barrier without a full drive-cache flush (`Effect::Barrier`: `F_BARRIERFSYNC`
    /// on macOS, `fdatasync` on Linux). Writes before the barrier are ordered before any later
    /// write or rename (so a crash never exposes a torn replacement), without paying a full
    /// `F_FULLFSYNC`. Does not guarantee survival of a sudden power loss until a later
    /// `Durable::Yes` / `Effect::Sync` / `Effect::SyncDir`.
    Barrier,
    /// Synced: the bytes, then the name. The one that waits for the device.
    Yes,
}

/// A [`Durable`] that does not wait for the device: what the `_unsynced` form of each file
/// call takes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Unsynced {
    /// As [`Durable::No`].
    No,
    /// As [`Durable::Started`].
    Started,
}

impl Durable {
    /// The policy as the `_unsynced` forms take it; `None` for [`Durable::Barrier`] and
    /// [`Durable::Yes`], which wait for ordering or durability.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn unsynced(self) -> Option<Unsynced> {
        match self {
            Durable::No => Some(Unsynced::No),
            Durable::Started => Some(Unsynced::Started),
            Durable::Barrier | Durable::Yes => None,
        }
    }
}

impl From<Unsynced> for Durable {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn from(unsynced: Unsynced) -> Durable {
        match unsynced {
            Unsynced::No => Durable::No,
            Unsynced::Started => Durable::Started,
        }
    }
}

/// How a publish made its path hold its content: which of its paths it took, each a
/// different cost.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum How {
    /// The bytes were written.
    Written,
    /// A flushed file's blocks were shared: no bytes moved.
    Cloned,
    /// A file's bytes were read and written, a chunk at a time.
    Copied,
    /// A flushed file's blocks were shared, then the ranges that differ written.
    Derived,
}

impl How {
    /// What a publish records in its span for the path it took.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn says(self) -> &'static str {
        match self {
            How::Written => "blaze_runtime::fs publish: wrote the bytes",
            How::Cloned => "blaze_runtime::fs publish: cloned a flushed file",
            How::Copied => "blaze_runtime::fs publish: copied a file's bytes",
            How::Derived => "blaze_runtime::fs publish: cloned a flushed file and wrote the ranges that differ",
        }
    }
}

/// One range of a [`Content::patch_of`]: `bytes` in place of what the base holds at `at`,
/// past its end making the file longer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Patch<'a> {
    pub at: u64,
    pub bytes: &'a [u8],
}

/// What a path should hold ([`Dir::publish`]). Each constructor is one cost, said by its
/// argument's type: bytes are written, a [`Flushed`] is cloned, any other file is copied.
#[derive(Clone, Copy, Debug)]
pub struct Content<'a> {
    kind: Kind<'a>,
}

#[derive(Clone, Copy, Debug)]
enum Kind<'a> {
    Bytes(&'a [u8]),
    CloneOf(&'a Flushed),
    CopyOf { of: &'a File<ReadOnly>, chunk: NonZero<usize> },
    PatchOf { base: &'a Flushed, patches: &'a [Patch<'a>] },
    Parts { parts: &'a [&'a [u8]], most: NonZero<usize> },
    PartsOf { parts: &'a [FilePart<'a>], then: &'a [u8], chunk: NonZero<usize> },
}

/// One range of a [`Content::parts_of`]: the `len` bytes `of` holds from `at`.
#[derive(Clone, Copy, Debug)]
pub struct FilePart<'a> {
    pub of: &'a File<ReadOnly>,
    pub at: u64,
    pub len: u64,
}

impl<'a> Content<'a> {
    /// These ranges of files end to end, then `then`, read and appended through one buffer of
    /// `chunk` bytes: a file made of pieces of other files with memory for one chunk, never
    /// for the sum (a merge of files larger than any frame). A range its file does not hold
    /// whole fails the publish, naming the file; the path then holds what it held before.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn parts_of(parts: &'a [FilePart<'a>], then: &'a [u8], chunk: NonZero<usize>) -> Content<'a> {
        Content { kind: Kind::PartsOf { parts, then, chunk } }
    }

    /// These slices end to end, written in order by appends of at most `most` bytes each: a
    /// gathered write. Each byte is copied once, into the effect that writes it (blaze-core's
    /// `Effect` owns its bytes); nothing is joined into one buffer first, so a file of many
    /// pieces costs its maker no second copy of them. The path holds all of it or what it held
    /// before, as with [`Content::bytes`]: the appends go to the temporary file.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn parts(parts: &'a [&'a [u8]], most: NonZero<usize>) -> Content<'a> {
        Content { kind: Kind::Parts { parts, most } }
    }

    /// These bytes, written.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn bytes(bytes: &'a [u8]) -> Content<'a> {
        Content { kind: Kind::Bytes(bytes) }
    }

    /// What `base` holds, by sharing its blocks: no bytes move and, `base` being flushed,
    /// none are forced out. A file system that cannot share blocks fails the publish, naming
    /// both volumes; nothing copies in its place ([`Content::copy_of`] is the copy).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn file(base: &'a Flushed) -> Content<'a> {
        Content { kind: Kind::CloneOf(base) }
    }

    /// What `of` holds, read and written `chunk` bytes at a time: the path for a file whose
    /// bytes may not have reached the disk ([`Written::as_file`]), which a clone would force
    /// out, and for a file system that cannot share blocks. Each chunk passes through one
    /// buffer of the driver's.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn copy_of(of: &'a File<ReadOnly>, chunk: NonZero<usize>) -> Content<'a> {
        Content { kind: Kind::CopyOf { of, chunk } }
    }

    /// What `base` holds with each of `patches` written over it, in order: a clone, then the
    /// ranges that differ.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn patch_of(base: &'a Flushed, patches: &'a [Patch<'a>]) -> Content<'a> {
        Content { kind: Kind::PatchOf { base, patches } }
    }
}

/// What [`Dir::publish_new`] found at its path: it made the name, or the name held the content
/// already (put by another process, or by this one before).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Put {
    Made,
    Held,
}

/// A [`Dir::publish_new`] cut in two: its content in this process's temporary file, the name
/// not yet made ([`Dir::stage`], [`Dir::commit_new`]).
pub(crate) struct Staged {
    temp: FileName,
    name: FileName,
    how: How,
}

/// What a publish made: the file at its path, typed by whether its bytes reached the disk,
/// and how it was made.
#[derive(Clone, Debug)] // clone: authority held, copied: refcounts
pub struct Published<F> {
    pub file: F,
    pub how: How,
}

/// A file whose state the [`Durable`] of its call decided at run time.
#[derive(Clone, Debug)] // clone: authority held, copied: refcounts
pub enum Placed {
    Written(Written),
    Flushed(Flushed),
}

impl Placed {
    /// The file, to read.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_file(&self) -> &File<ReadOnly> {
        match self {
            Placed::Written(written) => written.as_file(),
            Placed::Flushed(flushed) => flushed.as_file(),
        }
    }

    /// The file as flushed, if its call synced it.
    pub fn flushed(self) -> Option<Flushed> {
        match self {
            Placed::Flushed(flushed) => Some(flushed),
            Placed::Written(_) => None,
        }
    }
}

/// What a file call was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FsOp {
    OpenDir,
    Open,
    Create,
    Stat,
    Read,
    Append,
    WriteAt,
    SetLen,
    Flush,
    Publish,
    Remove,
    Rename,
    CloneTo,
    CopyTo,
    SyncNames,
    Close,
    List,
    Entries,
    MakeDir,
    RemoveDir,
    /// What changed beneath a folder since a saved place in the system's journal
    /// ([`Dir::changes_since`]).
    Journal,
    /// A folder made the user's alone ([`Dir::make_private`]).
    Private,
    /// A file's permission bits set ([`Dir::set_mode`]).
    SetMode,
    /// Contiguous disk space preallocated for a file ([`File::preallocate`], [`Dir::preallocate`]).
    Preallocate,
    /// A hole punched in a file ([`File::punch_hole`], [`Dir::punch_hole`]).
    PunchHole,
    /// Asynchronous kernel read-ahead requested ([`File::read_advise`], [`Dir::read_advise`]).
    ReadAdvise,
    /// Page-cache prewarm from a sibling file ([`Dir::prewarm`]).
    Prewarm,
    /// Two names atomically exchanged ([`Dir::swap`]).
    Swap,
    /// Kernel memory access advice on a read-only mapping ([`MapRead::advise`]).
    Advise,
}

impl FsOp {
    fn name(self) -> &'static str {
        match self {
            FsOp::OpenDir => "open_dir",
            FsOp::Open => "open",
            FsOp::Create => "create",
            FsOp::Stat => "stat",
            FsOp::Read => "read",
            FsOp::Append => "append",
            FsOp::WriteAt => "write_at",
            FsOp::SetLen => "set_len",
            FsOp::Flush => "flush",
            FsOp::Publish => "publish",
            FsOp::Remove => "remove",
            FsOp::Rename => "rename_replacing",
            FsOp::CloneTo => "clone_to",
            FsOp::CopyTo => "copy_to",
            FsOp::SyncNames => "sync_names",
            FsOp::Close => "close",
            FsOp::List => "list",
            FsOp::Entries => "entries",
            FsOp::MakeDir => "make_dir",
            FsOp::RemoveDir => "remove_dir",
            FsOp::Journal => "changes_since",
            FsOp::Private => "make_private",
            FsOp::SetMode => "set_mode",
            FsOp::Preallocate => "preallocate",
            FsOp::PunchHole => "punch_hole",
            FsOp::ReadAdvise => "read_advise",
            FsOp::Prewarm => "prewarm",
            FsOp::Swap => "swap",
            FsOp::Advise => "advise",
        }
    }
}

/// How a file call failed.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum FsKind {
    NotFound,
    /// A file was asked for and a directory is there.
    IsADirectory,
    /// A directory was asked for and a file is there.
    NotADirectory,
    /// A new file was to be made (`clone_to`, `copy_to`) and something is there: neither
    /// replaces. [`Dir::publish`] is the call that replaces.
    Exists,
    /// The wait stopped first.
    Stopped(Stopped),
    /// The directory it came from has a quota ([`Dir::quota`]) with no room for it.
    OverQuota(Over),
    /// A [`Flushed`] was to be cloned and its file was changed after the flush it stands
    /// for (by effect `changed_at` of this world; the flush saw `flushed_at`): the clone
    /// would make the kernel write the new bytes out first. Nothing was cloned.
    Stale { flushed_at: u64, changed_at: u64 },
    /// A whole-file read ([`File::read_all`]) found the file's length moved while it read: the
    /// open file's `fstat` said `stated` bytes and the read found `read` (one more: it grew).
    /// Nothing was added.
    Moved { stated: u64, read: u64 },
    /// The driver failed it, saying this (blaze-core's `IoError`, the driver's words).
    Driver(String),
    /// The driver answered what the call cannot take: a driver's bug, named.
    Answered(Answered),
    /// A record written in place ([`Dir::reserve`]) was refused by its state machine:
    /// blaze-core's error, the step and why.
    Reserve(blaze_core::reserve::ReserveError),
    /// The write in place lost its order on runtime's side: a runtime bug, named.
    Reserving(Reserving),
    /// A file of `len` bytes is longer than this machine's memory can index.
    TooLong { len: u64 },
    /// A confined call ([`Dir`] confined beneath its root) met a part of the path it refuses.
    Confined(Confined),
    /// A native world has no open descriptor of its root to lock beneath.
    NoRootDescriptor,
    /// [`Dir::publish_new`]'s name is there with another length than this publish wrote
    /// (`wrote`, `None` when its own temporary file is gone): two contents under one name,
    /// which a name that is its content's digest never has. Nothing was replaced.
    TwoContents { there: u64, wrote: Option<u64> },
}

/// What a driver answered that a call cannot take ([`FsKind::Answered`]).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum Answered {
    /// A completion of another kind than the call makes, as its `Debug` shows it (owed:
    /// blaze-core's `Done::kind`, which names a completion with no message made).
    Other(String),
    /// A listing held `name`, which is no path beneath the folder listed.
    NotBeneath { name: FileName },
    /// A listing of `listed`, not of the folder asked.
    OtherListing { listed: DirName },
    /// A part's read gave `read` bytes at `at` of a part that ends at `end` (none, or more
    /// than asked).
    ShortPart { read: usize, at: u64, end: u64 },
}

impl fmt::Display for Answered {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Answered::Other(done) => f.write_str(done),
            Answered::NotBeneath { name } => write!(f, "a listing with {name}, which is no path beneath it"),
            Answered::OtherListing { listed } => write!(f, "a listing of {listed}, not of the folder asked"),
            Answered::ShortPart { read, at, end } => write!(f, "{read} bytes read at {at} of a part that ends at {end}"),
        }
    }
}

/// Where [`Dir::reserve`]'s own order broke ([`FsKind::Reserving`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reserving {
    /// The mapping to write was not held when the write came.
    MappingMissing,
    /// The write was asked for a second time.
    WriteTwice,
    /// The reservation was abandoned while it was being stored.
    Abandoned,
}

/// What a confined call refused ([`FsKind::Confined`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Confined {
    /// A folder above the leaf is no path of its own.
    PrefixNotPath,
    /// A part of the path is a symbolic link or a file, not a directory.
    NotADirectory,
}

/// A file call that failed: the call, the file (under the driver's root) and how.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct FsError {
    pub op: FsOp,
    /// The file or directory, under the driver's root; the root itself shows as `.`.
    pub path: DirName,
    pub kind: FsKind,
}

/// What an [`FsError`] names: a file's name, or a directory's that may be the root.
trait Named {
    fn named(&self) -> DirName;
}

impl Named for FileName {
    fn named(&self) -> DirName {
        // clone: an error's name of its file, a refcount.
        DirName::Named(self.clone())
    }
}

impl Named for DirName {
    fn named(&self) -> DirName {
        // clone: an error's name of its directory, a refcount.
        self.clone()
    }
}

impl fmt::Display for FsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (op, path) = (self.op.name(), &self.path);
        match &self.kind {
            FsKind::NotFound => write!(f, "blaze_runtime::fs {op} of {path}: not found"),
            FsKind::IsADirectory => write!(f, "blaze_runtime::fs {op} of {path}: is a directory"),
            FsKind::NotADirectory => write!(f, "blaze_runtime::fs {op} of {path}: is a file, not a directory"),
            FsKind::Exists => write!(
                f,
                "blaze_runtime::fs {op} of {path}: something is there, and {op} makes a new file, never replaces one \
                 (Dir::publish replaces)"
            ),
            FsKind::Stopped(stopped) => write!(f, "blaze_runtime::fs {op} of {path}: {stopped}"),
            FsKind::OverQuota(over) => write!(f, "blaze_runtime::fs {op} of {path}: its directory's quota: {over}"),
            FsKind::Stale { flushed_at, changed_at } => write!(
                f,
                "blaze_runtime::fs {op} of {path}: the file was changed after it was flushed (the flush saw \
                 change {flushed_at}, and change {changed_at} came after), so a clone would wait for \
                 its writeback: nothing was cloned (flush it again, `Written::from(flushed).flush(cx)`, \
                 or copy it)"
            ),
            FsKind::Moved { stated, read } => write!(
                f,
                "blaze_runtime::fs {op} of {path}: the file's length moved while it was read ({stated} bytes at its open, \
                 {read} read): it is being written; nothing was read"
            ),
            FsKind::Driver(said) => write!(f, "blaze_runtime::fs {op} of {path}: {said}"),
            FsKind::Answered(done) => {
                write!(f, "blaze_runtime::fs {op} of {path}: the driver answered {done} (a driver's bug)")
            }
            FsKind::Reserve(error) => write!(f, "blaze_runtime::fs {op} of {path}: {error}"),
            FsKind::Reserving(why) => write!(f, "blaze_runtime::fs {op} of {path}: the write in place lost its order ({why:?}, a runtime bug)"),
            FsKind::TooLong { len } => write!(f, "blaze_runtime::fs {op} of {path}: {len} bytes is more than this machine's memory indexes"),
            FsKind::Confined(Confined::PrefixNotPath) => write!(f, "blaze_runtime::fs {op} of {path}: a folder above it is no path"),
            FsKind::Confined(Confined::NotADirectory) => {
                write!(f, "blaze_runtime::fs {op} of {path}: a symbolic link (or a file) where a confined call needs a directory")
            }
            FsKind::NoRootDescriptor => write!(f, "blaze_runtime::fs {op} of {path}: the native world has no open descriptor of its root"),
            FsKind::TwoContents { there, wrote } => match wrote {
                Some(len) => write!(
                    f,
                    "blaze_runtime::fs {op} of {path}: it holds {there} bytes and this publish's content is not that (it wrote {len}): \
                     two contents under one name, which publish_new never replaces"
                ),
                None => write!(
                    f,
                    "blaze_runtime::fs {op} of {path}: it holds {there} bytes and this publish's content is not that (its temporary file is gone): \
                     two contents under one name, which publish_new never replaces"
                ),
            },
        }
    }
}

impl core::error::Error for FsError {}

/// The user's home could not be opened as a second tree ([`Fs::home`]): the home and why.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct HomeError {
    pub home: String,
    pub why: HomeWhy,
}

/// Why [`Fs::home`] refused.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum HomeWhy {
    /// The home's path does not start at the filesystem's root.
    NotAbsolute,
    /// A part of it is `.` or `..`, or empty.
    Dotted,
    /// No driver could be made over it, the driver saying this.
    Open(String),
    /// The folder in it could not be opened: a file is there, or the wait stopped.
    Fs(FsError),
    /// The folder is not private to this user (wrong owner, group/other write bits, or a macOS
    /// extended ACL; issue #1617).
    NotPrivate { at: String, access: blaze_core::Access },
    /// This world has no second tree (a hosted guest).
    NoSecondTree,
}

impl fmt::Display for HomeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let home = &self.home;
        match &self.why {
            HomeWhy::NotAbsolute => write!(f, "the home `{home}` is not an absolute path"),
            HomeWhy::Dotted => write!(f, "the home `{home}` has an empty, `.` or `..` part"),
            HomeWhy::Open(why) => write!(f, "no driver over the home `{home}`: {why}"),
            HomeWhy::Fs(error) => write!(f, "in the home `{home}`: {error}"),
            HomeWhy::NotPrivate { at, access: blaze_core::Access::ExtendedAcl } => write!(
                f,
                "in the home `{home}`: `{at}` {} (remove the extended ACL with `chmod -N {at}` and run again)",
                blaze_core::Access::ExtendedAcl
            ),
            HomeWhy::NotPrivate { at, access } => write!(
                f,
                "in the home `{home}`: `{at}` {access}, so BLAZE_HOME is not private to this user \
                 (fix permissions with `chmod 0700 {at}` and run again)"
            ),
            HomeWhy::NoSecondTree => write!(f, "the home `{home}`: this world has no tree beside its root"),
        }
    }
}

impl core::error::Error for HomeError {}

impl FsError {
    fn new(op: FsOp, path: &(impl Named + ?Sized), kind: FsKind) -> FsError {
        FsError { op, path: path.named(), kind }
    }

    /// The stop, if the wait stopped.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn stopped(&self) -> Option<&Stopped> {
        match &self.kind {
            FsKind::Stopped(stopped) => Some(stopped),
            FsKind::NotFound | FsKind::IsADirectory | FsKind::NotADirectory | FsKind::Exists | FsKind::OverQuota(..) | FsKind::Stale { .. } | FsKind::Moved { .. } | FsKind::Driver(..) | FsKind::Answered(..) | FsKind::Reserve(..) | FsKind::Reserving(..) | FsKind::TooLong { .. } | FsKind::Confined(..) | FsKind::NoRootDescriptor | FsKind::TwoContents { .. } => None,
        }
    }
}

fn positional_span(op: FsOp, name: &FileName, at: u64, len: usize) -> Result<(), FsError> {
    if blaze_core::valid_positional_span(at, len) {
        Ok(())
    } else {
        Err(driver_error(op, name, &format_args!("invalid positional span at {at} of length {len}")))
    }
}

/// Builds an `FsError` carrying a formatted `Display` message as `FsKind::Driver`.
fn driver_error(op: FsOp, path: &(impl Named + ?Sized), value: &dyn fmt::Display) -> FsError {
    FsError::new(op, path, FsKind::Driver(format!("{value}")))
}

/// `done`, which was not what `op` expects, as its error.
fn unexpected(op: FsOp, path: &(impl Named + ?Sized), done: Done) -> FsError {
    let kind = match done {
        // The driver's words, moved (blaze-core's `IoError`).
        Done::Failed(error) => FsKind::Driver(error.0),
        // alloc: an error's message, until blaze-core names a completion's kind (`Done::kind`).
        done => FsKind::Answered(Answered::Other(format!("{done:?}"))),
    };
    FsError::new(op, path, kind)
}

/// One call of `op` on `path`: the effect `effect` makes, waited for.
fn call(
    io: &Io,
    cx: &Cx,
    op: FsOp,
    path: &(impl Named + ?Sized),
    effect: impl FnOnce(Tag) -> Effect,
) -> Result<Done, FsError> {
    io.call(cx, effect).map_err(|stopped| FsError::new(op, path, FsKind::Stopped(stopped)))
}

/// Only an initial truncate may materialize a missing file. A flush always requires one.
enum Missing {
    Create,
    Refuse,
}

/// The one place runtime waits for a file's bytes to reach the device: everything written to
/// `name` before this was asked has, once it returns.
fn flush_wait(io: &Io, cx: &Cx, op: FsOp, name: &FileName) -> Result<(), FsError> {
    // clone: the effect's name, a refcount.
    let file = name.clone();
    match call(io, cx, op, name, |tag| Effect::SyncExisting { file, tag })? {
        Done::Synced => {
            io.waited_for_device();
            Ok(())
        }
        done => Err(unexpected(op, name, done)),
    }
}

/// Orders writes to `name` before any subsequent write or rename without a full drive-cache
/// flush (`Effect::Barrier`: `F_BARRIERFSYNC` on macOS, `fdatasync` on Linux).
fn barrier_wait(io: &Io, cx: &Cx, op: FsOp, name: &FileName) -> Result<(), FsError> {
    // clone: the effect's name, a refcount.
    let file = name.clone();
    match call(io, cx, op, name, |tag| Effect::Barrier { file, tag })? {
        Done::Ordered => Ok(()),
        done => Err(unexpected(op, name, done)),
    }
}

/// A flush of `name` handed to the driver and not waited for: its end, and its failure, are
/// dropped as they arrive. Only [`Plant::FlushedBeforeFlush`] does this: it issues a proof
/// before the driver has confirmed the flush.
fn flush_start(io: &Io, name: &FileName) {
    // clone: the effect's name, a refcount.
    let file = name.clone();
    let tag = io.submit(|tag| Effect::SyncExisting { file, tag });
    io.forget(tag, Ends::Once);
}

/// What an `_unsynced` call does once its change to `name`'s bytes is made:
/// [`Unsynced::No`] asks nothing of the device; [`Unsynced::Started`] begins the file's
/// write-back ([`Effect::WriteBack`]) and waits for nothing. The write-back's end, and its
/// failure (the file removed meanwhile; a write-back makes no file), are dropped as they
/// arrive: `Started` promises only that the bytes are on their way.
fn started(io: &Io, name: &FileName, unsynced: Unsynced) {
    match unsynced {
        Unsynced::No => {}
        Unsynced::Started => {
            // clone: the effect's name, a refcount.
            let file = name.clone();
            let tag = io.submit(|tag| Effect::WriteBack { file, tag });
            io.forget(tag, Ends::Once);
        }
    }
}

/// What an `_unsynced` call does once its change to a name (a rename, a remove) is made:
/// for [`Unsynced::Started`] the sync of `name`'s directory is begun ([`Effect::SyncDir`])
/// and not waited for; of a name directly beneath the driver's root, the root's.
fn names_started(io: &Io, name: &FileName, unsynced: Unsynced) {
    match unsynced {
        Unsynced::Started => {
            let dir = FileName::new(dir_of(name)).map_or(DirName::Root, DirName::Named);
            let tag = io.submit(|tag| Effect::SyncDir { dir, tag });
            io.forget(tag, Ends::Once);
        }
        Unsynced::No => {}
    }
}

/// The names of `name`'s directory made durable and waited for, for a `_synced` call: the
/// directory's sync ([`Effect::SyncDir`]). `renamed` is the proof that the name change was
/// a syncing rename ([`rename_synced`]): every driver's, the simulation's included, has synced
/// its directories itself by the time it completes, so no second sync is paid. A name
/// directly beneath the driver's root syncs the root ([`DirName::Root`]).
fn sync_names(io: &Io, cx: &Cx, op: FsOp, name: &FileName, renamed: Option<Renamed>) -> Result<(), FsError> {
    if io.plant() == Plant::DurableSkipsNameSync {
        return Ok(());
    }
    if let Some(Renamed(())) = renamed {
        // The syncing rename synced its directories and was waited for: one wait for the names,
        // counted as a directory sync would be.
        io.names_synced();
        return Ok(());
    }
    sync_dir(io, cx, op, name, dir_of(name))
}

/// The directory `dir`'s names synced and waited for, on behalf of the call `op` on `path`.
fn sync_dir(io: &Io, cx: &Cx, op: FsOp, path: &(impl Named + ?Sized), dir: &str) -> Result<(), FsError> {
    // The driver's root (`dir` empty) is synced as any directory: `DirName::Root`.
    let named = FileName::new(dir).map_or(DirName::Root, DirName::Named);
    match call(io, cx, op, path, |tag| Effect::SyncDir { dir: named, tag })? {
        Done::Synced => {
            io.names_synced();
            Ok(())
        }
        done => Err(unexpected(op, path, done)),
    }
}

/// `bytes` added at the end of `name`, making it; not flushed.
fn append(io: &Io, cx: &Cx, op: FsOp, name: &FileName, bytes: Vec<u8>) -> Result<(), FsError> {
    // clone: the effect's name, a refcount.
    let file = name.clone();
    match call(io, cx, op, name, |tag| Effect::Append { file, bytes, tag })? {
        Done::Appended => Ok(()),
        done => Err(unexpected(op, name, done)),
    }
}

/// `name` cut or grown to `len`, without flushing.
fn truncate(io: &Io, cx: &Cx, op: FsOp, name: &FileName, len: u64, missing: Missing) -> Result<(), FsError> {
    // clone: the effect's name, a refcount.
    let file = name.clone();
    match call(io, cx, op, name, |tag| match missing {
        Missing::Create => Effect::Truncate { file, len, tag },
        Missing::Refuse => Effect::TruncateExisting { file, len, tag },
    })? {
        Done::Truncated => Ok(()),
        done => Err(unexpected(op, name, done)),
    }
}

/// Proof that a durable call's rename completed through [`Effect::Rename`], which on a real
/// driver syncs the directories of both names before it completes: what [`sync_names`] takes
/// to skip a second sync there. Only [`rename_synced`] makes one, so an `_unsynced` call that
/// reached for the syncing rename holds a proof it has no use for (`must_use`), and an
/// `_unsynced` call that renames at all must hand over its [`Unsynced`] ([`rename_unsynced`]).
#[must_use = "a durable rename's names are made durable only through `sync_names`, which takes this"]
struct Renamed(());

/// `from` renamed over `to` with nothing synced ([`Effect::RenameUnsynced`]): a reader sees
/// the old `to` or the new, and a crash may undo it. Its `Unsynced` is the caller's own
/// policy, which only an `_unsynced` call holds: a durable call cannot reach this rename
/// without making one up, nor an unsynced call the syncing one without dropping a
/// [`Renamed`].
fn rename_unsynced(io: &Io, cx: &Cx, op: FsOp, from: &FileName, to: &FileName, _: Unsynced) -> Result<(), FsError> {
    if io.plant() == Plant::UnsyncedRenameSyncs {
        return rename_by(io, cx, op, from, to, |from, to, tag| Effect::Rename { from, to, tag });
    }
    rename_by(io, cx, op, from, to, |from, to, tag| Effect::RenameUnsynced { from, to, tag })
}

/// `from` renamed over `to` by [`Effect::Rename`]: on a real driver both directories' names
/// are synced by the time it completes (`F_FULLFSYNC` on macOS), which the [`Renamed`] it
/// gives says to [`sync_names`].
fn rename_synced(io: &Io, cx: &Cx, op: FsOp, from: &FileName, to: &FileName) -> Result<Renamed, FsError> {
    rename_by(io, cx, op, from, to, |from, to, tag| Effect::Rename { from, to, tag })?;
    Ok(Renamed(()))
}

/// The one place runtime submits a rename, as `effect` makes it; only [`rename_unsynced`] and
/// [`rename_synced`] call it. Under [`Plant::PublishBeforeRename`] a publish's rename is
/// handed to the driver and not waited for: the planted bug of the durability tests.
fn rename_by(
    io: &Io,
    cx: &Cx,
    op: FsOp,
    from: &FileName,
    to: &FileName,
    effect: fn(FileName, FileName, Tag) -> Effect,
) -> Result<(), FsError> {
    // clone: the effect's names, refcounts.
    let (old, new) = (from.clone(), to.clone());
    if op == FsOp::Publish && io.plant() == Plant::PublishBeforeRename {
        let tag = io.submit(|tag| effect(old, new, tag));
        io.forget(tag, Ends::Once);
        return Ok(());
    }
    match call(io, cx, op, from, |tag| effect(old, new, tag))? {
        Done::Renamed => Ok(()),
        done => Err(unexpected(op, from, done)),
    }
}

/// `name` gone; gone already is done.
fn remove(io: &Io, cx: &Cx, op: FsOp, name: &FileName) -> Result<(), FsError> {
    // clone: the effect's name, a refcount.
    let file = name.clone();
    match call(io, cx, op, name, |tag| Effect::Remove { file, tag })? {
        Done::Removed => Ok(()),
        done => Err(unexpected(op, name, done)),
    }
}

/// `to`, which is not there, made sharing `from`'s blocks.
fn clone_file(io: &Io, cx: &Cx, op: FsOp, from: &FileName, to: &FileName) -> Result<(), FsError> {
    // clone: the effect's names, refcounts.
    let (old, new) = (from.clone(), to.clone());
    match call(io, cx, op, to, |tag| Effect::Clone { from: old, to: new, tag })? {
        Done::Cloned => Ok(()),
        done => Err(unexpected(op, to, done)),
    }
}

/// `to` made to hold what `of` holds, read and appended `chunk` bytes at a time, within
/// `quota`; how many bytes. Not flushed. Each read waits under `cx`, so the copy ends by its
/// deadline however long the file is or grows.
fn copy_file(
    io: &Io,
    cx: &Cx,
    quota: Option<&Budget>,
    of: &FileName,
    to: &FileName,
    chunk: NonZero<usize>,
) -> Result<u64, FsError> {
    truncate(io, cx, FsOp::CopyTo, to, 0, Missing::Create)?;
    let mut at = 0;
    loop {
        // clone: the effect's name, a refcount.
        let file = of.clone();
        let read = match call(io, cx, FsOp::CopyTo, of, |tag| Effect::Read { file, at, len: chunk.get(), tag })? {
            Done::Read(read) => read,
            done => return Err(unexpected(FsOp::CopyTo, of, done)),
        };
        let len = read.len();
        if len > 0 {
            let copied = Cast::<usize, u64>::widen(len);
            at = at.checked_add(copied).ok_or_else(|| {
                driver_error(FsOp::CopyTo, of, &"copy exceeds the file offset range")
            })?;
            within(io, quota, FsOp::CopyTo, to, copied, || append(io, cx, FsOp::CopyTo, to, read))?;
        }
        if len < chunk.get() {
            return Ok(at);
        }
    }
}

/// Formats the unique suffix of a publish temporary filename: `<nonce-hex>.<seq>` in a native
/// world (preventing cross-process collisions across independent `Io` worlds sharing a directory)
/// or `<seq>` in simulated/hosted worlds (preserving deterministic simulation names).
struct TempTag(Option<u64>, u64);

/// A staged sibling temporary file produced by [`Dir::stage_publish_if_absent`] awaiting atomic
/// `Effect::Link` publication in [`Dir::finish_publish_if_absent`].
pub struct StagedPublish {
    name: FileName,
    temp: FileName,
    how: How,
}

impl core::fmt::Display for TempTag {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.0 {
            Some(nonce) => write!(f, "{nonce:016x}.{}", self.1),
            None => write!(f, "{}", self.1),
        }
    }
}

/// A name beside `name`, in its directory, unique within this world and (on native worlds)
/// across concurrent OS processes sharing the same directory: `.<leaf>.<tag>.bstd-new`.
/// Under [`Plant::SharedTemporary`] the per-world nonce is left out so two peer worlds collide.
fn beside(io: &Io, name: &FileName) -> FileName {
    let nonce = if io.plant() == Plant::SharedTemporary { None } else { io.fresh_nonce() };
    let tag = TempTag(nonce, io.fresh());
    let joined = match name.as_str().rsplit_once('/') {
        // alloc: once per publish, its temporary file's name.
        Some((dir, leaf)) => format!("{dir}/.{leaf}.{tag}.bstd-new"),
        // alloc: once per publish, its temporary file's name.
        None => format!(".{name}.{tag}.bstd-new"),
    };
    FileName::new(&joined).expect("a name beside a name is a name")
}

/// What is at `name`, or `None`.
fn stat(io: &Io, cx: &Cx, op: FsOp, name: &FileName) -> Result<Option<Meta>, FsError> {
    // clone: the effect's name, a refcount.
    let file = name.clone();
    match call(io, cx, op, name, |tag| Effect::Stat { file, tag })? {
        Done::Stat(meta) => Ok(meta.as_ref().map(Meta::of)),
        done => Err(unexpected(op, name, done)),
    }
}

/// `write`, which hands `bytes` bytes to the driver for `name`, run within `quota` if there
/// is one: the bytes are taken from it first, and with no room for them nothing is written
/// ([`FsKind::OverQuota`]). A write that then fails keeps what it took: some of its bytes may
/// be on the disk. Under [`Plant::BudgetCheckedAfter`] the quota is looked at once the bytes
/// are written: the planted bug of the budget tests.
fn within(
    io: &Io,
    quota: Option<&Budget>,
    op: FsOp,
    name: &FileName,
    bytes: u64,
    write: impl FnOnce() -> Result<(), FsError>,
) -> Result<(), FsError> {
    let Some(quota) = quota else { return write() };
    let over = |over| FsError::new(op, name, FsKind::OverQuota(over));
    if io.plant() == Plant::BudgetCheckedAfter {
        write()?;
        return quota.take(bytes).map_err(over);
    }
    quota.take(bytes).map_err(over)?;
    write()
}

/// The driver's whole file tree, from [`Io::fs`].
#[blaze::capability]
#[derive(Clone)]
pub struct Fs {
    io: Io,
}

impl Fs {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn new(io: Io) -> Fs {
        Fs { io }
    }

    /// The directory `path` under the driver's root, read and write. It may not be there yet
    /// (a file made under it makes it); a file there is refused.
    pub fn open_dir(&self, cx: &Cx, path: &Path) -> Result<Dir<ReadWrite>, FsError> {
        match stat(&self.io, cx, FsOp::OpenDir, path.name())? {
            Some(Meta { dir: false, .. }) => {
                Err(FsError::new(FsOp::OpenDir, path.name(), FsKind::NotADirectory))
            }
            // clone: the directory's name, a refcount.
            Some(_) | None => Ok(Dir { io: self.io.clone(), base: DirName::Named(path.name().clone()), quota: None, rights: PhantomData, scope: PhantomData }),
        }
    }

    /// `folder` beneath the user's home `home`, read and write, made by the first file made in
    /// it: a second tree beside the driver's root, for what outlives one project (a command's
    /// machine-wide store). `home` is an absolute path the program's start read from its
    /// environment and hands down (rule 75); nothing here reads a variable. Natively it is a
    /// second driver over `home`; the simulation keeps every tree under its one root, so there
    /// `home` names a folder beneath it. A path that is not absolute or has `.` or `..` in it,
    /// a file where `folder` should be, or a driver that cannot be made over `home`, is a
    /// [`HomeError`] naming `home`.
    pub fn home(&self, cx: &Cx, home: &str, folder: &Path) -> Result<Dir<ReadWrite>, HomeError> {
        // alloc: an error's path.
        let refused = |why| HomeError { home: String::from(home), why };
        let Some(below) = strip_absolute_home(home) else { return Err(refused(HomeWhy::NotAbsolute)) };
        let below = below.trim_end_matches(['/', '\\']);
        if below.split(['/', '\\']).any(|part| part == "." || part == "..") {
            return Err(refused(HomeWhy::Dotted));
        }
        let (tree, at) = match self.io.beside(crate::rt::RootPath::new(home)) {
            Some(Ok(io)) => (Fs::new(io), folder.clone()),
            Some(Err(error)) => return Err(refused(HomeWhy::Open(error.why))),
            None if self.io.is_sim() => {
                let joined = match below.is_empty() {
                    true => folder.clone(),
                    false => Path::new(below).map_err(|_| refused(HomeWhy::Dotted))?.join(folder),
                };
                // clone: authority held, a refcount.
                (self.clone(), joined)
            }
            None => return Err(refused(HomeWhy::NoSecondTree)),
        };
        tree.open_dir(cx, &at).map_err(|error| refused(HomeWhy::Fs(error)))
    }

    /// Like [`Fs::home`], and additionally verifies on native worlds that `<home>/<folder>` (when
    /// already present) is private to the current user (same owner, no group/other write bits, and
    /// on macOS no extended ACL; issue #1617). Use for `BLAZE_HOME` and other user-private state
    /// directories, never for shared/read-only system trees such as OS SDKs.
    pub fn private_home(&self, cx: &Cx, home: &str, folder: &Path) -> Result<Dir<ReadWrite>, HomeError> {
        let dir = self.home(cx, home, folder)?;
        #[cfg(any(unix, windows))]
        if !self.io.is_sim() {
            if let Some((at, access)) = blaze_core::fs::check_home_dir_private(home, folder.as_str()) {
                return Err(HomeError { home: String::from(home), why: HomeWhy::NotPrivate { at, access } });
            }
        }
        Ok(dir)
    }

    /// The driver's root itself, read and write: the folder the program was given (for a
    /// command, the one it started in), listed and synced as any other. It is always there,
    /// so nothing is asked of the driver to make it; and it is [`DirName::Root`], with nothing
    /// of its absolute path in it, so none enters a key.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn root(&self) -> Dir<ReadWrite> {
        // clone: authority held, a refcount.
        Dir { io: self.io.clone(), base: DirName::Root, quota: None, rights: PhantomData, scope: PhantomData }
    }
}

/// Strips a leading absolute root prefix from a home path: POSIX `/` everywhere, plus Windows
/// drive-letter roots (`C:\...` or `C:/...`).
fn strip_absolute_home(home: &str) -> Option<&str> {
    if let Some(rest) = home.strip_prefix('/') {
        return Some(rest);
    }
    let bytes = home.as_bytes();
    if bytes.len() >= 3
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && matches!(bytes[2], b'\\' | b'/')
    {
        return Some(&home[3..]);
    }
    None
}

// TODO: Resolve absolute paths through a directory handle and give the simulator a fixed root.
/// A directory capability: `P` is its [`Rights`] (`ReadOnly` or `ReadWrite`) and `S` is its
/// [`Scope`] ([`Subtree`] by default, or [`Flat`] for direct children only). Narrowing
/// (`read_only`, `flat`, `subdir`, `quota`) is monotone and never widens.
pub struct Dir<#[blaze::linear] P: Rights, S: Scope = Subtree> {
    io: Io,
    /// Where it is under the driver's root, or the root itself.
    base: DirName,
    /// The bytes that may still be written through it, if it has a quota ([`Dir::quota`]).
    quota: Option<Arc<Budget>>,
    rights: PhantomData<fn() -> P>,
    scope: PhantomData<S>,
}

impl<#[blaze::linear] P: Rights, S: Scope> Clone for Dir<P, S> {
    fn clone(&self) -> Dir<P, S> {
        // clone: authority held, copied: a refcount each.
        Dir { io: self.io.clone(), base: self.base.clone(), quota: self.quota.clone(), rights: PhantomData, scope: PhantomData }
    }
}

impl<#[blaze::linear] P: Rights, S: Scope> blaze_own::Share for Dir<P, S> {}

impl<#[blaze::linear] P: Rights, S: Scope> fmt::Debug for Dir<P, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rights = if P::WRITE { "ReadWrite" } else { "ReadOnly" };
        let scope = if S::RECURSIVE { "Subtree" } else { "Flat" };
        write!(f, "Dir<{rights}, {scope}>({})", self.base)
    }
}

impl Dir<ReadWrite> {
    /// The directory named `base` under the driver's root, read and write: for a capability
    /// that holds a directory's name as authority ([`crate::user::User::home`]).
    pub(crate) fn at(io: &Io, base: FileName) -> Dir<ReadWrite> {
        Dir { io: io.clone(), base: DirName::Named(base), quota: None, rights: PhantomData, scope: PhantomData }
    }
}

impl<S: Scope> Dir<ReadWrite, S> {
    /// The same directory with a quota: at most `bytes` bytes are written through the `Dir`
    /// this returns, through its subdirectories and through the files opened from them,
    /// counted by runtime. A write with no room left ends in [`FsKind::OverQuota`], and nothing
    /// of it is written. A quota set on a directory that has one is inside it: both count,
    /// so it never raises what is left (packages/runtime/std.md, "Budgets ride the same
        /// way").
    ///
    /// What it counts is bytes handed to the driver: an append's, a positional write's, a
    /// publish's bytes (a copy's as they are copied, a patch's ranges; a clone hands over
    /// none), and the length a [`File::set_len`] names. A publish over a file or a remove
    /// gives nothing back, since effects name files and runtime would have to stat before every
    /// change to know what it freed; and a positional write past a file's end is counted as
    /// its bytes, not the hole before them. So the files written through it by appends and
    /// publishes of bytes never hold more than the quota; bytes held on the disk are the
    /// driver's to bound, with an effect blaze-core does not have yet.
    ///
    /// The contract: the directory it gives has at most `bytes` left, whatever it is inside.
    #[core::contracts::ensures(move |r: &Dir<ReadWrite, S>| match r.quota_left() {
        Some(left) => left <= bytes,
        None => false,
    })]
    pub fn quota(&self, bytes: u64) -> Dir<ReadWrite, S> {
        // clone: authority held, narrowed: a refcount each, the budget this one is inside too.
        let quota = Some(Budget::new(bytes, self.quota.clone()));
        Dir { io: self.io.clone(), base: self.base.clone(), quota, rights: PhantomData, scope: PhantomData }
    }

    /// The bytes that may still be written through it; `None` with no quota.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn quota_left(&self) -> Option<u64> {
        self.quota.as_deref().map(Budget::left)
    }
}

impl<#[blaze::linear] P: Rights, S: Scope> Dir<P, S> {
    /// Where it is, under the driver's root, or the root itself.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &DirName {
        &self.base
    }

    /// The same directory, read only (preserves [`Scope`]).
    pub fn read_only(&self) -> Dir<ReadOnly, S> {
        // clone: authority held, narrowed: a refcount each.
        Dir { io: self.io.clone(), base: self.base.clone(), quota: self.quota.clone(), rights: PhantomData, scope: PhantomData }
    }

    /// Narrows this directory to [`Flat`] scope: only direct children ([`Leaf`] names) may be
    /// accessed; `subdir` and `walk` are absent at compile time. Monotone and never widens.
    pub fn flat(&self) -> Dir<P, Flat> {
        // clone: authority held, narrowed: a refcount each.
        Dir { io: self.io.clone(), base: self.base.clone(), quota: self.quota.clone(), rights: PhantomData, scope: PhantomData }
    }
}

impl<#[blaze::linear] P: Rights> Dir<P, Flat> {
    #[inline]
    fn as_subtree_for_leaf(&self) -> Dir<P, Subtree> {
        // clone: internal delegation ONLY for validated single-segment `Leaf` names.
        Dir { io: self.io.clone(), base: self.base.clone(), quota: self.quota.clone(), rights: PhantomData, scope: PhantomData }
    }

    /// What is directly in this folder itself, one level (no descent into child directories).
    pub fn own_entries(&self, cx: &Cx) -> Result<Entries, FsError> {
        self.as_subtree_for_leaf().own_entries(cx)
    }

    /// Metadata for direct child `leaf`, or `None` if absent.
    pub fn stat_leaf(&self, cx: &Cx, leaf: &Leaf) -> Result<Option<Meta>, FsError> {
        self.as_subtree_for_leaf().stat(cx, leaf.as_path())
    }

    /// Opens direct child `leaf` read-only, whatever this directory's rights.
    pub fn open_read_leaf(&self, cx: &Cx, leaf: &Leaf) -> Result<File<ReadOnly>, FsError> {
        self.as_subtree_for_leaf().open_read(cx, leaf.as_path())
    }
}

impl Dir<ReadOnly, Flat> {
    /// Opens direct child `leaf` read-only.
    pub fn open_leaf(&self, cx: &Cx, leaf: &Leaf) -> Result<File<ReadOnly>, FsError> {
        self.open_read_leaf(cx, leaf)
    }
}

impl Dir<ReadWrite, Flat> {
    /// Opens direct child `leaf` read-write (linear: must be explicitly closed).
    #[track_caller]
    pub fn open_leaf(&self, cx: &Cx, leaf: &Leaf) -> Result<File<ReadWrite>, FsError> {
        self.as_subtree_for_leaf().open(cx, leaf.as_path())
    }

    /// Creates direct child `leaf` empty, read-write.
    #[track_caller]
    pub fn create_leaf(&self, cx: &Cx, leaf: &Leaf) -> Result<File<ReadWrite>, FsError> {
        self.as_subtree_for_leaf().create(cx, leaf.as_path())
    }

    /// Atomically publishes `content` at direct child `leaf`, synced.
    pub fn publish_leaf_synced(&self, cx: &Cx, leaf: &Leaf, content: Content<'_>) -> Result<Published<Flushed>, FsError> {
        self.as_subtree_for_leaf().publish_synced(cx, leaf.as_path(), content)
    }

    /// Atomically publishes `content` at direct child `leaf`, unsynced.
    pub fn publish_leaf_unsynced(&self, cx: &Cx, leaf: &Leaf, content: Content<'_>, unsynced: Unsynced) -> Result<Published<Written>, FsError> {
        self.as_subtree_for_leaf().publish_unsynced(cx, leaf.as_path(), content, unsynced)
    }

    /// Removes direct child `leaf`, synced.
    pub fn remove_leaf_synced(&self, cx: &Cx, leaf: &Leaf) -> Result<(), FsError> {
        self.as_subtree_for_leaf().remove_synced(cx, leaf.as_path())
    }

    /// Removes direct child `leaf`, unsynced.
    pub fn remove_leaf_unsynced(&self, cx: &Cx, leaf: &Leaf, unsynced: Unsynced) -> Result<(), FsError> {
        self.as_subtree_for_leaf().remove_unsynced(cx, leaf.as_path(), unsynced)
    }
}

impl<#[blaze::linear] P: Rights> Dir<P> {
    /// The directory `path` beneath this one, with the same rights or fewer.
    pub fn subdir(&self, path: &Path) -> Dir<P> {
        let base = match self.io.plant() {
            // clone: the planted bug keeps the parent's name, a refcount.
            Plant::SubdirKeepsParent => self.base.clone(),
            Plant::None | Plant::OpenCreates | Plant::LexicalParent | Plant::WaitIgnoresDeadline | Plant::UntilWidens | Plant::WaitIgnoresCancel | Plant::ArenaUnlimited | Plant::SyncSkipped | Plant::EnvOnlyReplaces | Plant::CancelSkipsWait | Plant::CloseSkipsSync | Plant::JoinDropsFailure | Plant::OffersIgnored | Plant::OnlyWidens | Plant::RecordDropsBack | Plant::HttpOnlyIgnored | Plant::BudgetCheckedAfter | Plant::ReplayUnchecked | Plant::PublishBeforeRename | Plant::DurableSkipsNameSync | Plant::UnsyncedRenameSyncs | Plant::FlushedBeforeFlush | Plant::StaleFlushedCloned | Plant::SwapFreesAtOnce | Plant::FlightComputesTwice | Plant::ChanPassesCapacity | Plant::OrderTokenTwice | Plant::TaskMigrates | Plant::AncestorsUnbounded | Plant::SharedTemporary | Plant::ReplaceOnPublish => DirName::Named(self.beneath(path)),
        };
        // clone: the quota shared, a refcount.
        Dir { io: self.io.clone(), base, quota: self.quota.clone(), rights: PhantomData, scope: PhantomData }
    }

    /// The world it is in: for deriving sibling capabilities (clock, spawner, contexts) from an
    /// already-open directory capability without creating a second native world outside a context.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn world(&self) -> &Io {
        &self.io
    }

    /// Returns a pinned OS directory anchor for [`crate::io::bulk`] when this directory belongs
    /// to a real native Unix OS world, or `None` in simulated/hosted worlds.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub fn native_bulk_anchor(&self) -> Option<crate::io::bulk::NativeDirAnchor<'_>> {
        let root_dir = self.io.native_root_dir()?;
        let fd = root_dir.opened_fd()?;
        let prefix = self.base.name().map(blaze_core::FileName::as_str);
        Some(crate::io::bulk::NativeDirAnchor::new(root_dir, fd, prefix))
    }

    /// Returns a pinned OS directory anchor for [`crate::io::bulk`] (always `None` on non-Unix
    /// targets where `Dir` holds no pinned directory descriptor).
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    pub fn native_bulk_anchor(&self) -> Option<crate::io::bulk::NativeDirAnchor<'_>> {
        None
    }

    /// The world it is in: for a capability made from a directory ([`crate::net::local::Local`]).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn io(&self) -> &Io {
        &self.io
    }

    /// `path` beneath this directory, as a path under the driver's root: for a capability
    /// that names a socket beneath a directory ([`crate::net::local::Local`]).
    pub(crate) fn path_beneath(&self, path: &Path) -> Path {
        Path::of(self.beneath(path))
    }

    /// Every file beneath this directory, at any depth, sorted by name, in `frame`: each one's
    /// path relative to this directory, and what it is. A directory that is not there yet (no
    /// file was made under it) has none.
    ///
    /// DEPRECATED, to be deleted: unbounded (on a checkout with a build folder it listed
    /// 374,012 entries for seconds and then overflowed its frame). Use [`Dir::walk`], whose
    /// caller chooses each folder's sub-folders and names its limits, or [`Dir::entries`] for
    /// one level. Its last caller is blaze-cli's `program.rs`; once that moves, this function
    /// goes, and its name is banned in `.clippy.toml`.
    pub fn list<'a>(&self, cx: &Cx, frame: &'a Frame) -> Result<Vec<(Path, Meta), &'a Frame>, FsError> {
        let mut found = Vec::new_in(frame);
        // The root is always there; a named directory may not be yet.
        if let DirName::Named(base) = &self.base {
            match stat(&self.io, cx, FsOp::List, base)? {
                None => return Ok(found),
                Some(Meta { dir: false, .. }) => return Err(FsError::new(FsOp::List, base, FsKind::NotADirectory)),
                Some(_) => {}
            }
        }
        // clone: the effect's name, a refcount.
        let dir = self.base.clone();
        let listed = match call(&self.io, cx, FsOp::List, &self.base, |tag| Effect::List { dir, tag })? {
            Done::Listed(listed) => listed,
            done => return Err(unexpected(FsOp::List, &self.base, done)),
        };
        let start = self.base.start();
        for (name, meta) in listed.iter().filter(|(_, meta)| !meta.dir) {
            let rest = self.base.holds(name).then(|| name.as_str().get(start..)).flatten();
            let beneath = rest.and_then(|rest| Path::new(rest).ok());
            let Some(path) = beneath else {
                // clone: an error's name, a refcount.
                let answered = Answered::NotBeneath { name: name.clone() };
                return Err(FsError::new(FsOp::List, &self.base, FsKind::Answered(answered)));
            };
            found.try_reserve(1).map_err(|_| {
                let stopped = Stopped::OutOfMemory { arena: "blaze_runtime::fs list", asked: size_of::<(Path, Meta)>() };
                FsError::new(FsOp::List, &self.base, FsKind::Stopped(stopped))
            })?;
            found.push((path, Meta::of(meta)));
        }
        Ok(found)
    }

    /// What is directly in the folder `path` beneath this directory, one level, as columns
    /// sorted by the names' bytes ([`Entries`]); `None` when nothing is there. One
    /// `getattrlistbulk` pass a buffer on macOS, a `statx` an entry on Linux. The columns are
    /// the driver's, moved here whole: nothing is copied into pairs. A name that is not UTF-8,
    /// and a folder past the listing's caps (2^20 entries, 64 MiB of names), fail naming the
    /// folder (blaze-core's `listing`).
    pub fn entries(&self, cx: &Cx, path: &Path) -> Result<Option<Entries>, FsError> {
        let name = self.beneath(path);
        match stat(&self.io, cx, FsOp::Entries, &name)? {
            None => return Ok(None),
            Some(Meta { dir: false, .. }) => return Err(FsError::new(FsOp::Entries, &name, FsKind::NotADirectory)),
            Some(_) => {}
        }
        // clone: the folder's path beneath this directory, a refcount.
        self.list_one(cx, DirName::Named(name), Some(path.clone())).map(Some)
    }

    /// What is directly in this directory itself, one level: the same columns, caps and order
    /// as [`Dir::entries`], for the root and a named directory alike. The directory gone, or
    /// a file in its place, fails naming it. [`Entries::folder`] is `None`, and
    /// [`Entries::path`] is the entry's own name.
    pub fn own_entries(&self, cx: &Cx) -> Result<Entries, FsError> {
        // clone: the directory's name, a refcount.
        self.list_one(cx, self.base.clone(), None)
    }

    /// List many folders beneath this directory concurrently (`None` = this directory itself),
    /// overlapping up to 128 `Effect::Entries` in flight at once without a serial `stat` before
    /// each folder. A missing or non-directory folder returns `None` in its slot.
    pub fn entries_many<'f>(
        &self,
        cx: &Cx,
        dirs: &[Option<&Path>],
        frame: &'f Frame,
    ) -> Result<Vec<Option<Entries>, &'f Frame>, FsError> {
        let mut out: Vec<Option<Entries>, &'f Frame> = Vec::new_in(frame);
        out.try_reserve(dirs.len()).map_err(|_| {
            FsError::new(
                FsOp::Entries,
                &self.base,
                FsKind::Stopped(Stopped::OutOfMemory {
                    arena: "blaze_runtime::fs::entries_many",
                    asked: dirs.len().saturating_mul(size_of::<Option<Entries>>()),
                }),
            )
        })?;
        for _ in 0..dirs.len() {
            out.push(None);
        }
        if dirs.is_empty() {
            cx.check().map_err(|stopped| FsError::new(FsOp::Entries, &self.base, FsKind::Stopped(stopped)))?;
            return Ok(out);
        }
        const WINDOW: usize = 128;
        let cap = dirs.len().min(WINDOW);
        let alloc = Alloc::of(frame);
        let mut tags = LinearGuard::new(CapVec::<Tag>::new(), move |v| v.drop_with(alloc));
        let mut meta = LinearGuard::new(CapVec::<(usize, DirName, Option<Path>)>::new(), move |v| v.drop_with(alloc));
        let no_room = |error| FsError::new(FsOp::Entries, &self.base, FsKind::Stopped(
            scratch_oom(error, "blaze_runtime::fs::entries_many"),
        ));
        with alloc = alloc {
            tags.try_reserve(cap).map_err(no_room)?;
            meta.try_reserve(cap).map_err(no_room)?;
        }

        let submit_one = |io: &Io, base: &DirName, opt_path: Option<&Path>| {
            let (dir_name, path_owned) = match opt_path {
                Some(p) => (DirName::Named(self.beneath(p)), Some(p.clone())),
                None => (base.clone(), None),
            };
            let asked = dir_name.clone();
            let tag = io.submit(|tag| Effect::Entries { dir: asked, tag });
            (tag, dir_name, path_owned)
        };

        let mut next = 0usize;
        while next < dirs.len() && tags.len() < cap {
            let (tag, dir_name, path_owned) = submit_one(&self.io, &self.base, dirs[next]);
            with alloc = alloc {
                tags.push(tag);
                meta.push((next, dir_name, path_owned));
            }
            next += 1;
        }

        while !tags.is_empty() {
            let (slot, done) = match cx.wait_any(&self.io, tags.as_slice()) {
                Ok(pair) => pair,
                Err(stopped) => {
                    for &t in tags.iter() {
                        self.io.forget(t, Ends::Once);
                    }
                    return Err(FsError::new(FsOp::Entries, &self.base, FsKind::Stopped(stopped)));
                }
            };
            tags.remove_swap(slot);
            let (idx, dir_name, path_owned) = meta.remove_swap(slot);
            match done {
                Done::Entries(listing) if listing.dir() == &dir_name => {
                    if let Some(slot) = out.get_mut(idx) {
                        *slot = Some(Entries { listing: *listing, path: path_owned });
                    }
                }
                Done::Failed(_) => {
                    // Missing folder or non-directory: leave `None`.
                }
                other => {
                    for &t in tags.iter() {
                        self.io.forget(t, Ends::Once);
                    }
                    return Err(unexpected(FsOp::Entries, &dir_name, other));
                }
            }
            if next < dirs.len() {
                let (tag, dn, po) = submit_one(&self.io, &self.base, dirs[next]);
                with alloc = alloc {
                    tags.push(tag);
                    meta.push((next, dn, po));
                }
                next += 1;
            }
        }
        Ok(out)
    }

    /// The one listing of `dir` (named `path` beneath this directory, or this one).
    fn list_one(&self, cx: &Cx, dir: DirName, path: Option<Path>) -> Result<Entries, FsError> {
        // clone: the effect's name, a refcount.
        let asked = dir.clone();
        let listing = match call(&self.io, cx, FsOp::Entries, &dir, |tag| Effect::Entries { dir: asked, tag })? {
            Done::Entries(listing) => *listing,
            done => return Err(unexpected(FsOp::Entries, &dir, done)),
        };
        if listing.dir() != &dir {
            // clone: an error's name, a refcount.
            let answered = Answered::OtherListing { listed: listing.dir().clone() };
            return Err(FsError::new(FsOp::Entries, &dir, FsKind::Answered(answered)));
        }
        Ok(Entries { listing, path })
    }

    /// The name of `path` beneath this directory.
    fn beneath(&self, path: &Path) -> FileName {
        match &self.base {
            // clone: the path's name under the root, a refcount.
            DirName::Root => path.name().clone(),
            DirName::Named(base) => {
                // alloc: once per name joined.
                let joined = format!("{base}/{}", path.as_str());
                FileName::new(&joined).expect("a directory's name and a path joined are a name")
            }
        }
    }

    /// The name `raw` would have beneath this directory if its `..` were resolved by text:
    /// the planted bug of [`Plant::LexicalParent`], for its test only.
    #[cfg(test)]
    pub(crate) fn beneath_by_text(&self, raw: &str) -> Option<FileName> {
        // alloc: a test's planted join.
        let base = self.base.name().map_or("", FileName::as_str);
        let mut parts: Vec<&str> = base.split('/').filter(|it| !it.is_empty()).collect();
        for part in raw.split('/') {
            match part {
                ".." => _ = parts.pop(),
                part => parts.push(part),
            }
        }
        // alloc: a test's planted join.
        let joined = parts.join("/");
        FileName::new(&joined)
    }

    /// What is at `path`, or `None`.
    pub fn stat(&self, cx: &Cx, path: &Path) -> Result<Option<Meta>, FsError> {
        stat(&self.io, cx, FsOp::Stat, &self.beneath(path))
    }

    /// That a file, not a directory, is at `name`, for an open. A missing one is
    /// [`FsKind::NotFound`]: an open never makes a file.
    fn found(&self, cx: &Cx, name: &FileName) -> Result<(), FsError> {
        match stat(&self.io, cx, FsOp::Open, name)? {
            Some(Meta { dir: false, .. }) => Ok(()),
            Some(Meta { dir: true, .. }) => Err(FsError::new(FsOp::Open, name, FsKind::IsADirectory)),
            None => {
                if self.io.plant() == Plant::OpenCreates {
                    // clone: the planted bug's effect's name, a refcount.
                    let file = name.clone();
                    // alloc: none, an empty file.
                    call(&self.io, cx, FsOp::Open, name, |tag| Effect::Write { file, bytes: Vec::new(), tag })?;
                }
                Err(FsError::new(FsOp::Open, name, FsKind::NotFound))
            }
        }
    }

    /// The file at `path`, read only, whatever this directory's rights. A missing one is
    /// [`FsKind::NotFound`]: an open never makes a file.
    pub fn open_read(&self, cx: &Cx, path: &Path) -> Result<File<ReadOnly>, FsError> {
        let name = self.beneath(path);
        self.found(cx, &name)?;
        Ok(File { io: self.io.clone(), name, quota: None, made: false, rights: ReadOnly })
    }

    /// The whole file at `path` added to `into`; how many bytes it added.
    pub fn read_all(&self, cx: &Cx, path: &Path, into: &mut Bytes<'_>) -> Result<usize, FsError> {
        self.open_read(cx, path)?.read_all(cx, into)
    }

    /// Target bytes of the symbolic link at `path` (not followed) added to `into`; how many bytes.
    pub fn read_link(&self, cx: &Cx, path: &Path, into: &mut Bytes<'_>) -> Result<usize, FsError> {
        let name = self.beneath(path);
        let file = name.clone();
        match call(&self.io, cx, FsOp::Read, &name, |tag| Effect::ReadLink { file, tag })? {
            Done::Read(bytes) => {
                into.try_extend(&bytes)
                    .map_err(|stopped| FsError::new(FsOp::Read, &name, FsKind::Stopped(stopped)))?;
                Ok(bytes.len())
            }
            other => Err(unexpected(FsOp::Read, &name, other)),
        }
    }

    /// Simulation / non-inline helper: checks every parent component along `path` is a real
    /// directory (never a symlink) and returns the leaf's [`EntryKind`].
    fn check_confined_leaf(&self, cx: &Cx, op: FsOp, name: &FileName, path: &Path) -> Result<Option<EntryKind>, FsError> {
        let raw_rel = path.as_str();
        let alloc = Alloc::of(cx.frame());
        let mut prefixes = LinearGuard::new(CapVec::<Path>::new(), move |v| v.drop_with(alloc));
        for (idx, _) in raw_rel.match_indices('/') {
            let Some(prefix) = raw_rel.get(..idx) else { continue };
            let Ok(sub) = Path::new(prefix) else {
                return Err(FsError::new(op, name, FsKind::Confined(Confined::PrefixNotPath)));
            };
            with alloc = alloc {
                prefixes.try_reserve(1).map_err(|error| {
                    FsError::new(op, name, FsKind::Stopped(scratch_oom(error, "blaze_runtime::fs confined prefixes")))
                })?;
                prefixes.push(sub);
            }
        }
        let looks = self.looks(cx, prefixes.iter().chain(core::iter::once(path)))?;
        for (i, sub) in prefixes.iter().enumerate() {
            match looks.get(i).map(|l| l.kind) {
                Some(EntryKind::Dir) => {}
                Some(EntryKind::Gone) => return Ok(Some(EntryKind::Gone)),
                Some(EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Unknown) | None => {
                    return Err(FsError::new(op, &self.beneath(sub), FsKind::Confined(Confined::NotADirectory)));
                }
            }
        }
        Ok(looks.get(prefixes.len()).map(|l| l.kind))
    }

    /// Kernel-confined directory listing: opens `path` strictly beneath this directory without
    /// following any symbolic link in any component (`openat2(O_DIRECTORY | RESOLVE_BENEATH |
    /// RESOLVE_NO_SYMLINKS)` on Linux, component `openat(O_DIRECTORY | O_NOFOLLOW)` on Unix, or
    /// component `looks` verification in simulations). Returns `Ok(None)` when absent.
    pub fn entries_confined(&self, cx: &Cx, path: &Path) -> Result<Option<Entries>, FsError> {
        let name = self.beneath(path);
        let dir_name = DirName::Named(name.share());
        let owned_path = Path::new(path.as_str()).ok();
        if let Some(listed) = self.io.entries_confined(cx, &name, &dir_name) {
            return match listed {
                Ok(Ok(Some(listing))) => Ok(Some(Entries { listing, path: owned_path })),
                Ok(Ok(None)) => Ok(None),
                Ok(Err(error)) => Err(FsError::new(FsOp::Entries, &dir_name, FsKind::Driver(error.0))),
                Err(stopped) => Err(FsError::new(FsOp::Entries, &dir_name, FsKind::Stopped(stopped))),
            };
        }
        match self.check_confined_leaf(cx, FsOp::Entries, &name, path)? {
            Some(EntryKind::Dir) => {}
            Some(EntryKind::Gone) => return Ok(None),
            Some(EntryKind::File) => return Err(FsError::new(FsOp::Entries, &dir_name, FsKind::NotADirectory)),
            Some(EntryKind::Link | EntryKind::Other | EntryKind::Unknown) | None => {
                return Err(FsError::new(FsOp::Entries, &dir_name, FsKind::Confined(Confined::NotADirectory)));
            }
        }
        self.list_one(cx, dir_name, owned_path).map(Some)
    }

    /// Kernel-confined positional range read: opens `path` strictly beneath this directory without
    /// following any symbolic link in any directory component or final leaf, verifies it is a
    /// regular file, and reads up to `len` bytes starting at `at` into `into`.
    pub fn read_range_confined(&self, cx: &Cx, path: &Path, at: u64, len: usize, into: &mut Bytes<'_>) -> Result<usize, FsError> {
        let name = self.beneath(path);
        if let Some(lent) = self.io.read_range_confined(cx, &name, at, len, into) {
            return match lent {
                Ok(crate::io::ReadAllLent::Read(read)) => Ok(read),
                Ok(crate::io::ReadAllLent::Moved { stated, read }) => Err(FsError::new(FsOp::Read, &name, FsKind::Moved { stated, read })),
                Ok(crate::io::ReadAllLent::NotFound) => Err(FsError::new(FsOp::Read, &name, FsKind::NotFound)),
                Ok(crate::io::ReadAllLent::Failed(error)) => Err(FsError::new(FsOp::Read, &name, FsKind::Driver(error.0))),
                Err(stopped) => Err(FsError::new(FsOp::Read, &name, FsKind::Stopped(stopped))),
            };
        }
        match self.check_confined_leaf(cx, FsOp::Read, &name, path)? {
            Some(EntryKind::File) => {}
            Some(EntryKind::Dir) => return Err(FsError::new(FsOp::Read, &name, FsKind::IsADirectory)),
            Some(EntryKind::Gone) => return Err(FsError::new(FsOp::Read, &name, FsKind::NotFound)),
            Some(EntryKind::Link | EntryKind::Other | EntryKind::Unknown) | None => {
                return Err(FsError::new(FsOp::Read, &name, FsKind::Confined(Confined::NotADirectory)));
            }
        }
        let file = name.share();
        match call(&self.io, cx, FsOp::Read, &name, |tag| Effect::Read { file, at, len, tag })? {
            Done::Read(bytes) if bytes.len() <= len => {
                into.try_extend(&bytes)
                    .map_err(|stopped| FsError::new(FsOp::Read, &name, FsKind::Stopped(stopped)))?;
                Ok(bytes.len())
            }
            other => Err(unexpected(FsOp::Read, &name, other)),
        }
    }

    /// Kernel-confined whole-file read: opens `path` strictly beneath this directory without
    /// following any symbolic link in any directory component or final leaf (`openat`+`O_NOFOLLOW`
    /// on Unix, `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` on Linux; component `Lstat` check
    /// in simulations) and reads straight into `into`'s uninitialized spare capacity (zero
    /// `memset(0)`, zero intermediate copy, zero global world lock).
    pub fn read_all_confined(&self, cx: &Cx, path: &Path, into: &mut Bytes<'_>) -> Result<usize, FsError> {
        let name = self.beneath(path);
        if let Some(lent) = self.io.read_all_confined(cx, &name, into) {
            return match lent {
                Ok(crate::io::ReadAllLent::Read(len)) => Ok(len),
                Ok(crate::io::ReadAllLent::Moved { stated, read }) => Err(FsError::new(FsOp::Read, &name, FsKind::Moved { stated, read })),
                Ok(crate::io::ReadAllLent::NotFound) => Err(FsError::new(FsOp::Read, &name, FsKind::NotFound)),
                Ok(crate::io::ReadAllLent::Failed(error)) => Err(FsError::new(FsOp::Read, &name, FsKind::Driver(error.0))),
                Err(stopped) => Err(FsError::new(FsOp::Read, &name, FsKind::Stopped(stopped))),
            };
        }
        match self.check_confined_leaf(cx, FsOp::Read, &name, path)? {
            Some(EntryKind::File) => {}
            Some(EntryKind::Dir) => return Err(FsError::new(FsOp::Read, &name, FsKind::IsADirectory)),
            Some(EntryKind::Gone) => return Err(FsError::new(FsOp::Read, &name, FsKind::NotFound)),
            Some(EntryKind::Link | EntryKind::Other | EntryKind::Unknown) | None => {
                return Err(FsError::new(FsOp::Read, &name, FsKind::Confined(Confined::NotADirectory)));
            }
        }
        let file = name.share();
        match call(&self.io, cx, FsOp::Read, &name, |tag| Effect::ReadAll { file, tag })? {
            Done::Read(bytes) => {
                into.try_extend(&bytes)
                    .map_err(|stopped| FsError::new(FsOp::Read, &name, FsKind::Stopped(stopped)))?;
                Ok(bytes.len())
            }
            other => Err(unexpected(FsOp::Read, &name, other)),
        }
    }

    /// Reads all of `paths` beneath this directory concurrently into the matching `out` buffers,
    /// returning the total bytes appended.
    ///
    /// Uses one batched [`Dir::looks`] (`Effect::Stamp`) to verify existence and pre-reserve exact
    /// lengths, then overlaps up to 64 `Effect::ReadAll` ops in flight at once via `Cx::wait_any`
    /// so `io_uring` and multi-lane thread drivers saturate disk concurrency instead of serializing
    /// file reads one by one.
    ///
    /// Returns an error if `paths.len() != out.len()`.
    pub fn read_all_many(&self, cx: &Cx, paths: &[&Path], out: &mut [Bytes<'_>]) -> Result<usize, FsError> {
        if paths.len() != out.len() {
            return Err(driver_error(FsOp::Read, &self.base, &"read_all_many: paths and out length mismatch"));
        }
        if paths.is_empty() {
            cx.check().map_err(|stopped| FsError::new(FsOp::Read, &self.base, FsKind::Stopped(stopped)))?;
            return Ok(0);
        }
        // 1. One batched Stamp verifies every path exists and is a regular file, and tells us its size.
        let looks = self.looks(cx, paths.iter().copied())?;
        let alloc = Alloc::of(cx.frame());
        let mut names = LinearGuard::new(CapVec::<FileName>::new(), move |v| v.drop_with(alloc));
        let no_room = |error| FsError::new(FsOp::Read, &self.base, FsKind::Stopped(
            scratch_oom(error, "blaze_runtime::fs::read_all_many"),
        ));
        with alloc = alloc {
            names.try_reserve(paths.len()).map_err(no_room)?;
        }
        for (i, path) in paths.iter().enumerate() {
            let name = self.beneath(path);
            match looks.get(i) {
                Some(look) if look.kind == EntryKind::File => {
                    if let Ok(len) = usize::try_from(look.len) {
                        out[i]
                            .try_reserve(len)
                            .map_err(|stopped| FsError::new(FsOp::Read, &name, FsKind::Stopped(stopped)))?;
                    }
                    with alloc = alloc { names.push(name); }
                }
                Some(look) if look.kind == EntryKind::Gone => {
                    return Err(FsError::new(FsOp::Read, &name, FsKind::NotFound));
                }
                Some(look) if look.kind == EntryKind::Dir => {
                    return Err(FsError::new(FsOp::Read, &name, FsKind::IsADirectory));
                }
                Some(_) | None => {
                    return Err(FsError::new(FsOp::Read, &name, FsKind::NotFound));
                }
            }
        }
        // 2. Overlap up to WINDOW concurrent ReadAll ops and drain completions as they land.
        const WINDOW: usize = 64;
        let cap = paths.len().min(WINDOW);
        let mut tags = LinearGuard::new(CapVec::<Tag>::new(), move |v| v.drop_with(alloc));
        let mut indices = LinearGuard::new(CapVec::<usize>::new(), move |v| v.drop_with(alloc));
        with alloc = alloc {
            tags.try_reserve(cap).map_err(no_room)?;
            indices.try_reserve(cap).map_err(no_room)?;
        }
        let mut next = 0usize;
        let mut total = 0usize;
        let submit_one = |io: &Io, name: &FileName| {
            let file = name.clone();
            io.submit(|tag| Effect::ReadAll { file, tag })
        };
        while next < names.len() && tags.len() < cap {
            with alloc = alloc {
                tags.push(submit_one(&self.io, &names[next]));
                indices.push(next);
            }
            next += 1;
        }
        while !tags.is_empty() {
            let waited = cx.wait_any(&self.io, tags.as_slice());
            let (slot, done) = match waited {
                Ok(pair) => pair,
                Err(stopped) => {
                    for &t in tags.iter() {
                        self.io.forget(t, crate::io::Ends::Once);
                    }
                    return Err(FsError::new(FsOp::Read, &self.base, FsKind::Stopped(stopped)));
                }
            };
            tags.remove_swap(slot);
            let idx = indices.remove_swap(slot);
            match done {
                Done::Read(bytes) => {
                    if let Err(stopped) = out[idx].try_extend(&bytes) {
                        for &t in tags.iter() {
                            self.io.forget(t, crate::io::Ends::Once);
                        }
                        return Err(FsError::new(FsOp::Read, &names[idx], FsKind::Stopped(stopped)));
                    }
                    total = total.saturating_add(bytes.len());
                }
                other => {
                    for &t in tags.iter() {
                        self.io.forget(t, crate::io::Ends::Once);
                    }
                    return Err(unexpected(FsOp::Read, &names[idx], other));
                }
            }
            if next < names.len() {
                with alloc = alloc {
                    tags.push(submit_one(&self.io, &names[next]));
                    indices.push(next);
                }
                next += 1;
            }
        }
        Ok(total)
    }

    /// Asks the kernel page cache to read ahead in `file` the ranges currently resident for
    /// `like` (`Effect::Prewarm`: `mincore` + `F_RDADVISE` on macOS, `mincore` +
    /// `posix_fadvise(WILLNEED)` on Linux). Returns the number of bytes advised (0 when `like`
    /// is absent or on simulations); fails if `file` does not exist. Read-only: any rights may
    /// ask it.
    pub fn prewarm(&self, cx: &Cx, file: &Path, like: &Path) -> Result<u64, FsError> {
        let file_name = self.beneath(file);
        let like_name = self.beneath(like);
        // clone: the effect's name, a refcount.
        let target = file_name.clone();
        match call(&self.io, cx, FsOp::Prewarm, &file_name, |tag| Effect::Prewarm {
            like: like_name,
            file: target,
            tag,
        })? {
            Done::Prewarmed { bytes } => Ok(bytes),
            done => Err(unexpected(FsOp::Prewarm, &file_name, done)),
        }
    }

    /// Initiates non-blocking asynchronous kernel read-ahead for `len` bytes of `path` starting
    /// at `at` (`Effect::ReadAdvise`: `F_RDADVISE` on macOS, `fadvise64(POSIX_FADV_WILLNEED)`
    /// on Linux). Fails if `path` does not exist. Read-only: any rights may ask it.
    pub fn read_advise(&self, cx: &Cx, path: &Path, at: u64, len: u64) -> Result<(), FsError> {
        let name = self.beneath(path);
        // clone: the effect's name, a refcount.
        let file = name.clone();
        match call(&self.io, cx, FsOp::ReadAdvise, &name, |tag| Effect::ReadAdvise {
            file,
            offset: at,
            len,
            tag,
        })? {
            Done::Advised => Ok(()),
            done => Err(unexpected(FsOp::ReadAdvise, &name, done)),
        }
    }
}

impl Dir<ReadOnly> {
    /// The file at `path`, read only. A missing one is [`FsKind::NotFound`].
    pub fn open(&self, cx: &Cx, path: &Path) -> Result<File<ReadOnly>, FsError> {
        self.open_read(cx, path)
    }
}

impl Dir<ReadWrite> {
    /// The file at `path`, read and write: finished with one of [`File::close`]'s forms. A
    /// missing one is [`FsKind::NotFound`]: an open never makes a file.
    #[track_caller]
    pub fn open(&self, cx: &Cx, path: &Path) -> Result<File<ReadWrite>, FsError> {
        let name = self.beneath(path);
        self.found(cx, &name)?;
        // clone: the quota shared, a refcount.
        Ok(File { io: self.io.clone(), name, quota: self.quota.clone(), made: false, rights: ReadWrite::held() })
    }

    /// The file at `path` made empty, in place (a file there is cut to nothing, not
    /// replaced: a reader of it sees it empty), and its directories made. Nothing of it is
    /// durable, its name included, until its close says so: finished with one of
    /// [`File::close`]'s forms. To replace a file all at once, [`Dir::publish`].
    #[track_caller]
    pub fn create(&self, cx: &Cx, path: &Path) -> Result<File<ReadWrite>, FsError> {
        let name = self.beneath(path);
        truncate(&self.io, cx, FsOp::Create, &name, 0, Missing::Create)?;
        // clone: the quota shared, a refcount.
        Ok(File { io: self.io.clone(), name, quota: self.quota.clone(), made: true, rights: ReadWrite::held() })
    }

    /// That nothing is at `name`, for a call that makes a new file and never replaces one.
    fn absent(&self, cx: &Cx, op: FsOp, name: &FileName) -> Result<(), FsError> {
        match stat(&self.io, cx, op, name)? {
            None => Ok(()),
            Some(_) => Err(FsError::new(op, name, FsKind::Exists)),
        }
    }

    /// A temporary file beside `name` made to hold `content`, not flushed: its name, and how
    /// it was made. A failure leaves the temporary file where it is; the error names it.
    fn place(&self, cx: &Cx, name: &FileName, content: Content<'_>) -> Result<(FileName, How), FsError> {
        let temp = beside(&self.io, name);
        let how = self.place_at(cx, &temp, content)?;
        Ok((temp, how))
    }

    /// [`Dir::place`]'s writing, into the temporary file `temp`.
    fn place_at(&self, cx: &Cx, temp: &FileName, content: Content<'_>) -> Result<How, FsError> {
        let temp = temp.share();
        let quota = self.quota.as_deref();
        let how = match content.kind {
            Kind::Bytes(bytes) => {
                truncate(&self.io, cx, FsOp::Publish, &temp, 0, Missing::Create)?;
                if !bytes.is_empty() {
                    within(&self.io, quota, FsOp::Publish, &temp, Cast::<usize, u64>::widen(bytes.len()), || {
                        // alloc: the effect's bytes, which blaze-core's `Effect` owns.
                        append(&self.io, cx, FsOp::Publish, &temp, bytes.to_vec())
                    })?;
                }
                How::Written
            }
            Kind::Parts { parts, most } => {
                truncate(&self.io, cx, FsOp::Publish, &temp, 0, Missing::Create)?;
                let mut left = parts.iter().try_fold(0usize, |n, part| n.checked_add(part.len()))
                    .ok_or_else(|| driver_error(FsOp::Publish, &temp, &"combined part lengths exceed usize"))?;
                let mut rest = parts.iter();
                let mut part: &[u8] = &[];
                // Each turn appends at least one byte of the `left` it counts down: bounded.
                while left > 0 {
                    let room = left.min(most.get());
                    // alloc: the effect's bytes, which blaze-core's `Effect` owns.
                    let mut bytes = Vec::new();
                    bytes.try_reserve_exact(room).map_err(|_| FsError::new(FsOp::Publish, &temp,
                        FsKind::Stopped(Stopped::OutOfMemory { arena: "blaze_runtime::fs parts", asked: room })))?;
                    while bytes.len() < room {
                        if part.is_empty() {
                            match rest.next() {
                                Some(next) => part = next,
                                None => break,
                            }
                            continue;
                        }
                        let take = part.len().min(room - bytes.len());
                        bytes.extend_from_slice(&part[..take]);
                        part = &part[take..];
                    }
                    if bytes.is_empty() {
                        break;
                    }
                    left -= bytes.len();
                    within(&self.io, quota, FsOp::Publish, &temp, Cast::<usize, u64>::widen(bytes.len()), || {
                        append(&self.io, cx, FsOp::Publish, &temp, bytes)
                    })?;
                }
                How::Written
            }
            Kind::PartsOf { parts, then, chunk } => {
                truncate(&self.io, cx, FsOp::Publish, &temp, 0, Missing::Create)?;
                let room = chunk.get();
                let flush = |full: Vec<u8>| {
                    within(&self.io, quota, FsOp::Publish, &temp, Cast::<usize, u64>::widen(full.len()), || {
                        append(&self.io, cx, FsOp::Publish, &temp, full)
                    })
                };
                // alloc: the effect's bytes, which blaze-core's `Effect` owns; one chunk at a time.
                let buffer = || -> Result<Vec<u8>, FsError> {
                    let mut bytes = Vec::new();
                    bytes.try_reserve_exact(room).map_err(|_| FsError::new(FsOp::Publish, &temp,
                        FsKind::Stopped(Stopped::OutOfMemory { arena: "blaze_runtime::fs parts_of", asked: room })))?;
                    Ok(bytes)
                };
                let mut bytes = buffer()?;
                for part in parts {
                    let of = part.of.name();
                    let mut at = part.at;
                    let end = at.checked_add(part.len).ok_or_else(|| {
                        driver_error(FsOp::Publish, of, &"part exceeds the file offset range")
                    })?;
                    // Each turn reads at least one byte toward `end`, or fails: bounded.
                    while at < end {
                        if bytes.len() == room {
                            flush(core::mem::replace(&mut bytes, buffer()?))?;
                        }
                        let len = usize::try_from(end - at).unwrap_or(usize::MAX).min(room - bytes.len());
                        // clone: the effect's name, a refcount.
                        let file = of.clone();
                        let read = match call(&self.io, cx, FsOp::Publish, of, |tag| Effect::Read { file, at, len, tag })? {
                            Done::Read(read) => read,
                            done => return Err(unexpected(FsOp::Publish, of, done)),
                        };
                        if read.is_empty() || read.len() > len {
                            let answered = Answered::ShortPart { read: read.len(), at, end };
                            return Err(FsError::new(FsOp::Publish, of, FsKind::Answered(answered)));
                        }
                        bytes.extend_from_slice(&read);
                        at += Cast::<usize, u64>::widen(read.len());
                    }
                }
                let mut rest = then;
                while !rest.is_empty() {
                    if bytes.len() == room {
                        flush(core::mem::replace(&mut bytes, buffer()?))?;
                    }
                    let take = rest.len().min(room - bytes.len());
                    bytes.extend_from_slice(&rest[..take]);
                    rest = &rest[take..];
                }
                if !bytes.is_empty() {
                    flush(bytes)?;
                }
                How::Written
            }
            Kind::CloneOf(base) => {
                base.not_stale(FsOp::Publish)?;
                // A name left by an earlier process: a clone never replaces.
                remove(&self.io, cx, FsOp::Publish, &temp)?;
                clone_file(&self.io, cx, FsOp::Publish, base.name(), &temp)?;
                How::Cloned
            }
            Kind::CopyOf { of, chunk } => {
                copy_file(&self.io, cx, quota, of.name(), &temp, chunk)?;
                How::Copied
            }
            Kind::PatchOf { base, patches } => {
                base.not_stale(FsOp::Publish)?;
                remove(&self.io, cx, FsOp::Publish, &temp)?;
                clone_file(&self.io, cx, FsOp::Publish, base.name(), &temp)?;
                for patch in patches {
                    within(&self.io, quota, FsOp::Publish, &temp, Cast::<usize, u64>::widen(patch.bytes.len()), || {
                        // clone: the effect's name, a refcount.
                        let file = temp.clone();
                        // alloc: the effect's bytes, which blaze-core's `Effect` owns.
                        let (at, bytes) = (patch.at, patch.bytes.to_vec());
                        match call(&self.io, cx, FsOp::Publish, &temp, |tag| Effect::WriteAt { file, at, bytes, tag })? {
                            Done::Written => Ok(()),
                            done => Err(unexpected(FsOp::Publish, &temp, done)),
                        }
                    })?;
                }
                How::Derived
            }
        };
        Ok(how)
    }

    /// `path` made to hold `content`, replaced all at once, as durable as `durable` says:
    /// [`Dir::publish_unsynced`], [`Dir::publish_barrier`], or [`Dir::publish_synced`], chosen
    /// at run time. It waits for a full device flush only when `durable` is [`Durable::Yes`];
    /// code that must never wait for the device calls `publish_unsynced`.
    pub fn publish(
        &self,
        cx: &Cx,
        path: &Path,
        content: Content<'_>,
        durable: Durable,
    ) -> Result<Published<Placed>, FsError> {
        match durable {
            Durable::No => {
                let Published { file, how } = self.publish_unsynced(cx, path, content, Unsynced::No)?;
                Ok(Published { file: Placed::Written(file), how })
            }
            Durable::Started => {
                let Published { file, how } = self.publish_unsynced(cx, path, content, Unsynced::Started)?;
                Ok(Published { file: Placed::Written(file), how })
            }
            Durable::Barrier => {
                let Published { file, how } = self.publish_barrier(cx, path, content)?;
                Ok(Published { file: Placed::Written(file), how })
            }
            Durable::Yes => {
                let Published { file, how } = self.publish_synced(cx, path, content)?;
                Ok(Published { file: Placed::Flushed(file), how })
            }
        }
    }

    /// `path` made to hold `content`, replaced all at once for a reader (the old contents or
    /// the new, never a part), with nothing synced: it never waits for the device. After a
    /// crash the path holds what it held durably before, or any prefix/sector tear of
    /// `content`: derived data, checked by its reader or made again. The path it took is in
    /// what it returns and recorded in `cx`'s span ([`How::says`]).
    ///
    /// For [`Content::bytes`], emits a single atomic [`Effect::WriteUnsynced`] (temp file +
    /// rename inside one driver effect) rather than three separate effects.
    pub fn publish_unsynced(
        &self,
        cx: &Cx,
        path: &Path,
        content: Content<'_>,
        unsynced: Unsynced,
    ) -> Result<Published<Written>, FsError> {
        let name = self.beneath(path);
        let how = match content.kind {
            Kind::Bytes(bytes) => {
                within(&self.io, self.quota.as_deref(), FsOp::Publish, &name, Cast::<usize, u64>::widen(bytes.len()), || {
                    // clone: the effect's name, a refcount.
                    let file = name.clone();
                    // alloc: the effect's bytes, which blaze-core's `Effect` owns.
                    let owned = bytes.to_vec();
                    if self.io.plant() == Plant::PublishBeforeRename {
                        let tag = self.io.submit(|tag| Effect::WriteUnsynced { file, bytes: owned, tag });
                        self.io.forget(tag, Ends::Once);
                        return Ok(());
                    }
                    match call(&self.io, cx, FsOp::Publish, &name, |tag| Effect::WriteUnsynced {
                        file,
                        bytes: owned,
                        tag,
                    })? {
                        Done::Written => Ok(()),
                        done => Err(unexpected(FsOp::Publish, &name, done)),
                    }
                })?;
                How::Written
            }
            Kind::CloneOf(_) | Kind::CopyOf { .. } | Kind::PatchOf { .. } | Kind::Parts { .. } | Kind::PartsOf { .. } => {
                let (temp, how) = self.place(cx, &name, content)?;
                // The moment a reader stops seeing the old contents and sees the new; nothing synced.
                rename_unsynced(&self.io, cx, FsOp::Publish, &temp, &name, unsynced)?;
                how
            }
        };
        started(&self.io, &name, unsynced);
        names_started(&self.io, &name, unsynced);
        cx.event(how.says());
        Ok(Published { file: Written::of(&self.io, name), how })
    }

    /// `path` made to hold `content`, replaced all at once with an ordering barrier
    /// ([`Effect::Barrier`]: `F_BARRIERFSYNC` on macOS, `fdatasync` on Linux) on the staged
    /// temporary file before [`Effect::RenameUnsynced`]: a crash leaves either the previous
    /// durable contents or the complete new `content` (never a torn file), without paying a
    /// full drive-cache flush (`F_FULLFSYNC`).
    pub fn publish_barrier(
        &self,
        cx: &Cx,
        path: &Path,
        content: Content<'_>,
    ) -> Result<Published<Written>, FsError> {
        let name = self.beneath(path);
        let (temp, how) = self.place(cx, &name, content)?;
        barrier_wait(&self.io, cx, FsOp::Publish, &temp)?;
        rename_unsynced(&self.io, cx, FsOp::Publish, &temp, &name, Unsynced::No)?;
        cx.event(how.says());
        Ok(Published { file: Written::of(&self.io, name), how })
    }

    /// `path` made to hold `content`, replaced all at once for a reader and for a crash:
    /// once this returns a crash keeps exactly `content`; before, the old contents or the
    /// new, never a part. It waits for the device twice: the new file's bytes are flushed
    /// before it is renamed over `path`, and the directory's names synced after.
    pub fn publish_synced(&self, cx: &Cx, path: &Path, content: Content<'_>) -> Result<Published<Flushed>, FsError> {
        let name = self.beneath(path);
        let (temp, how) = self.place(cx, &name, content)?;
        let flushed = Written::of(&self.io, temp).flush(cx)?;
        let renamed = rename_synced(&self.io, cx, FsOp::Publish, flushed.name(), &name)?;
        sync_names(&self.io, cx, FsOp::Publish, &name, Some(renamed))?;
        cx.event(how.says());
        // The name's generation is its rename's: the bytes were flushed as the temporary file,
        // and nothing changed them since.
        let seen = self.io.generation(&name);
        Ok(Published { file: Flushed::of(&self.io, name, seen), how })
    }

    /// `path`, a name that is a digest of its content (a store's pack), made to hold
    /// `content` once and never replaced, as durably as `durable` says: one name, one content
    /// (rule 21), so a path already there holds it ([`Put::Held`]) and that is done, whoever
    /// put it. For files several processes write at once (commands on one home): the temporary
    /// file is this process's alone ([`beside`]), and the name is made by [`Effect::Link`],
    /// which never replaces (`link(2)` and `CreateHardLinkW` fail on a name that is there), then
    /// the temporary removed. So a reader sees the name absent or whole, a name that was
    /// whole stays the file it was (a replace would let an unsynced rename over a durable
    /// file tear it in a crash), and a second writer is not failed by the first. A name that
    /// is there with another length than this publish wrote is two contents under one name: an
    /// error naming it, never taken. [`Dir::publish_new_unsynced`] or
    /// [`Dir::publish_new_synced`], chosen at run time.
    pub fn publish_new(&self, cx: &Cx, path: &Path, content: Content<'_>, durable: Durable) -> Result<Put, FsError> {
        let staged = self.stage(cx, path, content)?;
        self.commit_new(cx, staged, durable)
    }

    /// [`Dir::publish_new`] with nothing synced: after a crash the path is absent, or holds
    /// any prefix of the content (derived data, checked by its reader or made again).
    pub fn publish_new_unsynced(
        &self,
        cx: &Cx,
        path: &Path,
        content: Content<'_>,
        unsynced: Unsynced,
    ) -> Result<Put, FsError> {
        let durable = match unsynced {
            Unsynced::No => Durable::No,
            Unsynced::Started => Durable::Started,
        };
        self.publish_new(cx, path, content, durable)
    }

    /// [`Dir::publish_new`], durable once it returns: the bytes at the path flushed (this
    /// publish's before its link, or the file found there) and the directory's names synced.
    pub fn publish_new_synced(&self, cx: &Cx, path: &Path, content: Content<'_>) -> Result<Put, FsError> {
        self.publish_new(cx, path, content, Durable::Yes)
    }

    /// The first half of [`Dir::publish_new`]: `content` written to this process's temporary
    /// file beside `path`, nothing visible at `path` yet. A stage dropped uncommitted leaves the
    /// temporary file, as a crash would: never read, under no name a reader takes.
    ///
    /// A stage that fails removes what it made of its temporary file, then says the failure
    /// (a store's merge whose source pack another command removed meanwhile gives up this
    /// way, and every such give-up would otherwise leave a file no one reads).
    pub(crate) fn stage(&self, cx: &Cx, path: &Path, content: Content<'_>) -> Result<Staged, FsError> {
        let name = self.beneath(path);
        let temp = beside(&self.io, &name);
        match self.place_at(cx, &temp, content) {
            Ok(how) => Ok(Staged { temp, name, how }),
            Err(failed) => {
                // The failure is the one said; a remove that fails too leaves the file, as a
                // crash would, under a name no reader takes.
                let _ = remove(&self.io, cx, FsOp::Publish, &temp);
                Err(failed)
            }
        }
    }

    /// The second half of [`Dir::publish_new`]: the staged file made the path's, never
    /// replacing it, as durably as `durable` says.
    pub(crate) fn commit_new(&self, cx: &Cx, staged: Staged, durable: Durable) -> Result<Put, FsError> {
        let Staged { temp, name, how } = staged;
        let io = &self.io;
        match durable {
            Durable::Yes => {
                if let Err(failed) = flush_wait(io, cx, FsOp::Publish, &temp) {
                    let _ = remove(io, cx, FsOp::Publish, &temp);
                    return Err(failed);
                }
            }
            Durable::Barrier => {
                if let Err(failed) = barrier_wait(io, cx, FsOp::Publish, &temp) {
                    let _ = remove(io, cx, FsOp::Publish, &temp);
                    return Err(failed);
                }
            }
            Durable::No | Durable::Started => {}
        }
        let put = if io.plant() == Plant::ReplaceOnPublish {
            rename_by(io, cx, FsOp::Publish, &temp, &name, |from, to, tag| Effect::RenameUnsynced { from, to, tag })?;
            Put::Made
        } else {
            let (from, to) = (temp.share(), name.share());
            match call(io, cx, FsOp::Publish, &name, |tag| Effect::Link { from, to, tag })? {
                Done::Linked => Put::Made,
                // `EEXIST` comes back as words (blaze-core's `IoError`): the name is looked
                // at to say which. There: another process put it; not there: the link's
                // own failure, said as the driver said it.
                Done::Failed(error) => match (stat(io, cx, FsOp::Publish, &name)?, stat(io, cx, FsOp::Publish, &temp)?) {
                    (Some(there), Some(ours)) if there.len == ours.len => Put::Held,
                    (Some(there), ours) => {
                        let _ = remove(io, cx, FsOp::Publish, &temp);
                        let kind = FsKind::TwoContents { there: there.len, wrote: ours.map(|it| it.len) };
                        return Err(FsError::new(FsOp::Publish, &name, kind));
                    }
                    (None, _) => {
                        let _ = remove(io, cx, FsOp::Publish, &temp);
                        return Err(FsError::new(FsOp::Publish, &name, FsKind::Driver(error.0)));
                    }
                },
                done => {
                    let _ = remove(io, cx, FsOp::Publish, &temp);
                    return Err(unexpected(FsOp::Publish, &name, done));
                }
            }
        };
        // Linked: the file has its name, the temporary goes. Held: ours was not needed. Gone
        // already (a planted rename took it) is done.
        remove(io, cx, FsOp::Publish, &temp)?;
        match durable {
            Durable::No => {}
            Durable::Started => {
                started(io, &name, Unsynced::Started);
                names_started(io, &name, Unsynced::Started);
            }
            Durable::Barrier => {
                if put == Put::Held {
                    barrier_wait(io, cx, FsOp::Publish, &name)?;
                }
            }
            Durable::Yes => {
                // Held: the bytes there are another process's, flushed or not: flushed here.
                if put == Put::Held {
                    flush_wait(io, cx, FsOp::Publish, &name)?;
                }
                sync_names(io, cx, FsOp::Publish, &name, None)?;
            }
        }
        cx.event(how.says());
        Ok(put)
    }

    /// A staged sibling temporary file ready to be linked into its target path by
    /// [`Dir::finish_publish_if_absent`].
    pub fn stage_publish_if_absent(
        &self,
        cx: &Cx,
        path: &Path,
        content: Content<'_>,
        durable: Durable,
    ) -> Result<StagedPublish, FsError> {
        self.stage_if_absent_inner(cx, path, content, durable)
    }

    /// Commits a [`StagedPublish`] created by [`Dir::stage_publish_if_absent`] via `Effect::Link`
    /// only if the target path is still absent, removing the temporary file and syncing directory
    /// names as requested by `durable`.
    pub fn finish_publish_if_absent(
        &self,
        cx: &Cx,
        staged: StagedPublish,
        durable: Durable,
    ) -> Result<bool, FsError> {
        self.finish_if_absent_inner(cx, staged, durable)
    }

    fn stage_if_absent_inner(
        &self,
        cx: &Cx,
        path: &Path,
        content: Content<'_>,
        durable: Durable,
    ) -> Result<StagedPublish, FsError> {
        let name = self.beneath(path);
        let (temp, how) = self.place(cx, &name, content)?;
        match durable {
            Durable::Yes => {
                let _ = Written::of(&self.io, temp.share()).flush(cx)?;
            }
            Durable::Barrier => {
                barrier_wait(&self.io, cx, FsOp::Publish, &temp)?;
            }
            Durable::No | Durable::Started => {}
        }
        Ok(StagedPublish { name, temp, how })
    }

    fn finish_if_absent_inner(
        &self,
        cx: &Cx,
        staged: StagedPublish,
        durable: Durable,
    ) -> Result<bool, FsError> {
        let StagedPublish { name, temp, how } = staged;
        let from = temp.share();
        let to = name.share();
        let linked = match call(&self.io, cx, FsOp::Publish, &name, |tag| Effect::Link { from, to, tag })? {
            Done::Linked => true,
            Done::Failed(error) => {
                let exists = stat(&self.io, cx, FsOp::Publish, &name)?;
                remove(&self.io, cx, FsOp::Publish, &temp)?;
                return match exists {
                    Some(_) => Ok(false),
                    None => Err(FsError::new(FsOp::Publish, &name, FsKind::Driver(error.0))),
                };
            }
            done => {
                let _ = remove(&self.io, cx, FsOp::Publish, &temp);
                return Err(unexpected(FsOp::Publish, &name, done));
            }
        };
        remove(&self.io, cx, FsOp::Publish, &temp)?;
        match durable {
            Durable::No | Durable::Barrier => {}
            Durable::Started => {
                started(&self.io, &name, Unsynced::Started);
                names_started(&self.io, &name, Unsynced::Started);
            }
            Durable::Yes => {
                sync_names(&self.io, cx, FsOp::Publish, &name, None)?;
            }
        }
        cx.event(how.says());
        Ok(linked)
    }

    /// `path` made to hold `content` atomically ONLY if nothing exists at `path` yet (via
    /// `Effect::Link` from a sibling temporary file): returns `Ok(true)` when this call created
    /// `path`, or `Ok(false)` when another entry already occupied `path` (never overwriting it).
    pub fn publish_if_absent(
        &self,
        cx: &Cx,
        path: &Path,
        content: Content<'_>,
        durable: Durable,
    ) -> Result<bool, FsError> {
        let staged = self.stage_if_absent_inner(cx, path, content, durable)?;
        self.finish_if_absent_inner(cx, staged, durable)
    }

    /// Acquires an exclusive advisory file lock at `path` (creating the lock file if absent),
    /// keeping native filesystem lock I/O off the driver's polling thread (cancellable/reapable
    /// under `cx` deadline/cancellation) and using `Effect::Lock` in simulated worlds. Call
    /// [`FileLock::unlock`] on the result-bearing path.
    pub fn lock_exclusive(&self, cx: &Cx, path: &Path) -> Result<FileLock, FsError> {
        let name = self.beneath(path);
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if self.io.is_native_driver() {
            let root_dir =
                self.io.native_root_dir().ok_or_else(|| FsError::new(FsOp::Publish, &name, FsKind::NoRootDescriptor))?;
            let native = crate::rt::lock_exclusive_off_thread(cx, root_dir, name.as_str()).map_err(|err| match err {
                crate::rt::NativeLockErr::Stopped(s) => FsError::new(FsOp::Publish, &name, FsKind::Stopped(s)),
                crate::rt::NativeLockErr::Driver(msg) => driver_error(FsOp::Publish, &name, &msg),
            })?;
            return Ok(FileLock { kind: FileLockKind::Native(native), dir: self.share(), name, unlocked: false });
        }
        let backoff = core::time::Duration::from_millis(2);
        loop {
            cx.stopped_by(self.io.now())
                .map_err(|s| FsError::new(FsOp::Publish, &name, FsKind::Stopped(s)))?;
            let lock_file = name.share();
            let mut acquired_tag = blaze_core::Tag(0);
            let done = self
                .io
                .call(cx, |tag| {
                    acquired_tag = tag;
                    Effect::Lock { file: lock_file, mode: blaze_core::LockMode::Exclusive, tag }
                })
                .map_err(|s| FsError::new(FsOp::Publish, &name, FsKind::Stopped(s)))?;
            match done {
                Done::Locked => {
                    return Ok(FileLock {
                        kind: FileLockKind::Sim { io: self.io.share(), tag: acquired_tag },
                        dir: self.share(),
                        name,
                        unlocked: false,
                    });
                }
                Done::Contended => {
                    let _ = self
                        .io
                        .call(cx, |tag| Effect::Timer { after: backoff, tag })
                        .map_err(|s| FsError::new(FsOp::Publish, &name, FsKind::Stopped(s)))?;
                }
                Done::Failed(error) => {
                    return Err(FsError::new(FsOp::Publish, &name, FsKind::Driver(error.0)));
                }
                other => return Err(unexpected(FsOp::Publish, &name, other)),
            }
        }
    }

    /// The file at `path` gone, as durably as `durable` says; gone already is done.
    /// [`Dir::remove_unsynced`] or [`Dir::remove_synced`], chosen at run time.
    pub fn remove(&self, cx: &Cx, path: &Path, durable: Durable) -> Result<(), FsError> {
        match durable {
            Durable::No => self.remove_unsynced(cx, path, Unsynced::No),
            Durable::Started => self.remove_unsynced(cx, path, Unsynced::Started),
            Durable::Barrier => self.remove_unsynced(cx, path, Unsynced::No),
            Durable::Yes => self.remove_synced(cx, path),
        }
    }

    /// The file at `path` gone, with nothing synced: a crash may bring it back. Gone already
    /// is done.
    pub fn remove_unsynced(&self, cx: &Cx, path: &Path, unsynced: Unsynced) -> Result<(), FsError> {
        let name = self.beneath(path);
        remove(&self.io, cx, FsOp::Remove, &name)?;
        names_started(&self.io, &name, unsynced);
        Ok(())
    }

    /// The file at `path` gone, and its directory's names synced: a crash keeps it gone.
    pub fn remove_synced(&self, cx: &Cx, path: &Path) -> Result<(), FsError> {
        let name = self.beneath(path);
        remove(&self.io, cx, FsOp::Remove, &name)?;
        sync_names(&self.io, cx, FsOp::Remove, &name, None)
    }

    /// `from` renamed over `to`, both beneath this directory, replacing what `to` held all
    /// at once for a reader, as durably as `durable` says:
    /// [`Dir::rename_replacing_unsynced`], [`Dir::rename_replacing_barrier`], or
    /// [`Dir::rename_replacing_synced`], chosen at run time.
    pub fn rename_replacing(&self, cx: &Cx, from: &Path, to: &Path, durable: Durable) -> Result<(), FsError> {
        match durable {
            Durable::No => self.rename_replacing_unsynced(cx, from, to, Unsynced::No),
            Durable::Started => self.rename_replacing_unsynced(cx, from, to, Unsynced::Started),
            Durable::Barrier => self.rename_replacing_barrier(cx, from, to),
            Durable::Yes => self.rename_replacing_synced(cx, from, to),
        }
    }

    /// `from` renamed over `to`, replacing it all at once for a reader, with nothing synced:
    /// after a crash `to` may hold what it held before, with `from` back, and the file's
    /// unflushed bytes may be torn.
    pub fn rename_replacing_unsynced(
        &self,
        cx: &Cx,
        from: &Path,
        to: &Path,
        unsynced: Unsynced,
    ) -> Result<(), FsError> {
        let (from, to) = (self.beneath(from), self.beneath(to));
        rename_unsynced(&self.io, cx, FsOp::Rename, &from, &to, unsynced)?;
        started(&self.io, &to, unsynced);
        names_started(&self.io, &to, unsynced);
        Ok(())
    }

    /// `from` ordered with an [`Effect::Barrier`] (`F_BARRIERFSYNC` on macOS, `fdatasync` on
    /// Linux) and then renamed over `to` via [`Effect::RenameUnsynced`]: a crash never leaves
    /// `to` with torn bytes from `from`, without paying a full drive-cache flush.
    pub fn rename_replacing_barrier(&self, cx: &Cx, from: &Path, to: &Path) -> Result<(), FsError> {
        let (from, to) = (self.beneath(from), self.beneath(to));
        barrier_wait(&self.io, cx, FsOp::Rename, &from)?;
        rename_unsynced(&self.io, cx, FsOp::Rename, &from, &to, Unsynced::No)
    }

    /// `from` renamed over `to`, replacing it all at once for a reader, then the file's
    /// bytes flushed and the directory's names synced: once this returns a crash keeps the
    /// file at `to`, whole. A crash before it returns may keep the new name with bytes not
    /// yet flushed: where that matters, flush the file first ([`Written::flush`]) or publish
    /// it ([`Dir::publish_synced`]).
    pub fn rename_replacing_synced(&self, cx: &Cx, from: &Path, to: &Path) -> Result<(), FsError> {
        let (from, to) = (self.beneath(from), self.beneath(to));
        let renamed = rename_synced(&self.io, cx, FsOp::Rename, &from, &to)?;
        flush_wait(&self.io, cx, FsOp::Rename, &to)?;
        sync_names(&self.io, cx, FsOp::Rename, &to, Some(renamed))
    }

    /// Atomically exchanges the two paths `a` and `b` beneath this directory (`Effect::Swap`:
    /// `renameatx_np(RENAME_SWAP)` on macOS, `renameat2(RENAME_EXCHANGE)` on Linux), as
    /// durably as `durable` says. Both paths must exist.
    pub fn swap(&self, cx: &Cx, a: &Path, b: &Path, durable: Durable) -> Result<(), FsError> {
        match durable {
            Durable::No => self.swap_unsynced(cx, a, b, Unsynced::No),
            Durable::Started => self.swap_unsynced(cx, a, b, Unsynced::Started),
            Durable::Barrier => self.swap_barrier(cx, a, b),
            Durable::Yes => self.swap_synced(cx, a, b),
        }
    }

    /// Atomically exchanges `a` and `b` without waiting for the device.
    pub fn swap_unsynced(&self, cx: &Cx, a: &Path, b: &Path, unsynced: Unsynced) -> Result<(), FsError> {
        let (a_name, b_name) = (self.beneath(a), self.beneath(b));
        let (a_eff, b_eff) = (a_name.clone(), b_name.clone());
        match call(&self.io, cx, FsOp::Swap, &a_name, |tag| Effect::Swap { a: a_eff, b: b_eff, tag })? {
            Done::Swapped => {}
            done => return Err(unexpected(FsOp::Swap, &a_name, done)),
        }
        names_started(&self.io, &a_name, unsynced);
        if dir_of(&a_name) != dir_of(&b_name) {
            names_started(&self.io, &b_name, unsynced);
        }
        Ok(())
    }

    /// Orders both files with [`Effect::Barrier`] and then atomically exchanges `a` and `b`
    /// without a full drive-cache flush.
    pub fn swap_barrier(&self, cx: &Cx, a: &Path, b: &Path) -> Result<(), FsError> {
        let (a_name, b_name) = (self.beneath(a), self.beneath(b));
        barrier_wait(&self.io, cx, FsOp::Swap, &a_name)?;
        if a_name != b_name {
            barrier_wait(&self.io, cx, FsOp::Swap, &b_name)?;
        }
        let (a_eff, b_eff) = (a_name.clone(), b_name.clone());
        match call(&self.io, cx, FsOp::Swap, &a_name, |tag| Effect::Swap { a: a_eff, b: b_eff, tag })? {
            Done::Swapped => Ok(()),
            done => Err(unexpected(FsOp::Swap, &a_name, done)),
        }
    }

    /// Atomically exchanges `a` and `b`, then syncs the parent directory (or both parent
    /// directories if distinct) so the exchange survives a crash.
    pub fn swap_synced(&self, cx: &Cx, a: &Path, b: &Path) -> Result<(), FsError> {
        let (a_name, b_name) = (self.beneath(a), self.beneath(b));
        let (a_eff, b_eff) = (a_name.clone(), b_name.clone());
        match call(&self.io, cx, FsOp::Swap, &a_name, |tag| Effect::Swap { a: a_eff, b: b_eff, tag })? {
            Done::Swapped => {}
            done => return Err(unexpected(FsOp::Swap, &a_name, done)),
        }
        sync_names(&self.io, cx, FsOp::Swap, &a_name, None)?;
        if dir_of(&a_name) != dir_of(&b_name) {
            sync_names(&self.io, cx, FsOp::Swap, &b_name, None)?;
        }
        Ok(())
    }

    /// Preallocates disk space for `path` to at least `len` bytes without zero-filling through
    /// user memory (`Effect::Allocate`: `F_PREALLOCATE` + `ftruncate` on macOS, `fallocate(0)`
    /// on Linux). Creates `path` and missing parent directories (unsynced) if missing; never
    /// shrinks an existing file.
    pub fn preallocate(&self, cx: &Cx, path: &Path, len: u64) -> Result<(), FsError> {
        let name = self.beneath(path);
        within(&self.io, self.quota.as_deref(), FsOp::Preallocate, &name, len, || {
            // clone: the effect's name, a refcount.
            let file = name.clone();
            match call(&self.io, cx, FsOp::Preallocate, &name, |tag| Effect::Allocate { file, len, tag })? {
                Done::Allocated => Ok(()),
                done => Err(unexpected(FsOp::Preallocate, &name, done)),
            }
        })
    }

    /// Punches a hole of `len` bytes starting at `at` in `path` (`Effect::Discard`:
    /// `F_PUNCHHOLE` on macOS, `fallocate(FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE)` on
    /// Linux), freeing the backing blocks so the range reads back as zeros without changing
    /// the file's length.
    pub fn punch_hole(&self, cx: &Cx, path: &Path, at: u64, len: u64) -> Result<(), FsError> {
        let name = self.beneath(path);
        // clone: the effect's name, a refcount.
        let file = name.clone();
        match call(&self.io, cx, FsOp::PunchHole, &name, |tag| Effect::Discard {
            file,
            offset: at,
            len,
            tag,
        })? {
            Done::Discarded => Ok(()),
            done => Err(unexpected(FsOp::PunchHole, &name, done)),
        }
    }

    /// The names directly in this directory made durable: every file made in it, renamed
    /// into it or removed from it by a call that has returned stays so through a crash. It
    /// waits for the device ([`blaze_core::Effect::SyncDir`]). A file's bytes are its own
    /// flush. The driver's root is synced as any directory (`DirName::Root`).
    pub fn sync_names(&self, cx: &Cx) -> Result<(), FsError> {
        if self.io.plant() == Plant::DurableSkipsNameSync {
            return Ok(());
        }
        sync_dir(&self.io, cx, FsOp::SyncNames, &self.base, self.base.name().map_or("", FileName::as_str))
    }
}

/// A file whose bytes may not have reached the disk: what an `_unsynced` call gives, and
/// what any file is until it is flushed. It reads ([`Written::as_file`]) and copies; it has
/// no `clone_to`, since a clone would make the kernel write its bytes out first.
/// [`Written::flush`] is the wait that makes it a [`Flushed`]. Not linear: the call that made
/// it was told nothing need be synced.
#[derive(Clone, Debug)] // clone: authority held, copied: refcounts
pub struct Written {
    file: File<ReadOnly>,
}

/// A file whose bytes had all reached the disk when this was made: what a `_synced` call and
/// [`Written::flush`] give. The one type with [`Flushed::clone_to`]. It carries the file's
/// generation as its flush saw it (the number of the last effect of this world that changed
/// the file), and a clone of a file changed since is refused ([`FsKind::Stale`]): a
/// `Flushed` does not go stale silently. A change by another process is not seen (blaze-core
/// reports no inode or change time yet); the simulation still counts what any clone forces
/// out ([`crate::disk::DiskCounts::forced_writeback`]).
#[derive(Clone, Debug)] // clone: authority held, copied: refcounts
pub struct Flushed {
    file: File<ReadOnly>,
    /// The file's generation ([`Io::generation`]) read before the flush this stands for.
    seen: u64,
}

impl From<File<ReadOnly>> for Written {
    /// Any file may be taken as one whose bytes may not have reached the disk: it claims
    /// less.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn from(file: File<ReadOnly>) -> Written {
        Written { file }
    }
}

impl From<Flushed> for Written {
    /// A flushed file taken as one that may not be: it claims less. The way back from a
    /// stale `Flushed` is this and [`Written::flush`].
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn from(flushed: Flushed) -> Written {
        Written { file: flushed.file }
    }
}

impl Written {
    fn of(io: &Io, name: FileName) -> Written {
        Written { file: File { io: io.clone(), name, quota: None, made: false, rights: ReadOnly } }
    }

    /// The file, to read.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_file(&self) -> &File<ReadOnly> {
        &self.file
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &FileName {
        &self.file.name
    }

    /// Issues an ordering barrier on this file (`Effect::Barrier`: `F_BARRIERFSYNC` on macOS,
    /// `fdatasync` on Linux) without a full drive-cache flush. Does not promote `self` to
    /// [`Flushed`].
    pub fn barrier(&self, cx: &Cx) -> Result<(), FsError> {
        barrier_wait(&self.file.io, cx, FsOp::Flush, &self.file.name)
    }

    /// The wait for the device: every byte written to the file before this was called has
    /// reached the disk once it returns, and the file is [`Flushed`]. Its bytes only: its
    /// name is durable once its directory's names are synced ([`Dir::sync_names`], or the
    /// `_synced` call that named it).
    pub fn flush(self, cx: &Cx) -> Result<Flushed, FsError> {
        let Written { file } = self;
        // Read before the flush is asked for: a change that lands while it runs is one the
        // flush may not cover, and makes the `Flushed` stale.
        let seen = file.io.generation(&file.name);
        if file.io.plant() == Plant::FlushedBeforeFlush {
            flush_start(&file.io, &file.name);
            return Ok(Flushed { file, seen });
        }
        flush_wait(&file.io, cx, FsOp::Flush, &file.name)?;
        Ok(Flushed { file, seen })
    }

    /// A new file at `path` beneath `dir` holding what this holds, read and written `chunk`
    /// bytes at a time: a copy, proportional to the file. It never replaces: something at
    /// `path` is [`FsKind::Exists`] (checked first, so a file made there by another task in
    /// between is appended over, not refused; [`Dir::publish`] with [`Content::copy_of`] is
    /// the form that replaces all at once). The new file is not flushed and its name not
    /// synced.
    pub fn copy_to(
        &self,
        cx: &Cx,
        dir: &Dir<ReadWrite>,
        path: &Path,
        chunk: NonZero<usize>,
    ) -> Result<Written, FsError> {
        copy_to(&self.file, cx, dir, path, chunk)
    }
}

impl Flushed {
    fn of(io: &Io, name: FileName, seen: u64) -> Flushed {
        Flushed { file: File { io: io.clone(), name, quota: None, made: false, rights: ReadOnly }, seen }
    }

    /// Whether the file was changed, through this world, after the flush this stands for:
    /// then [`Flushed::clone_to`] and a publish that clones it refuse it.
    pub fn is_stale(&self) -> bool {
        self.file.io.generation(&self.file.name) != self.seen
    }

    /// What every clone of this file checks first, for the call `op`: [`FsKind::Stale`],
    /// naming the file, when it was changed after its flush. Under
    /// [`Plant::StaleFlushedCloned`] nothing is checked: the planted bug of the stale-clone
    /// test.
    fn not_stale(&self, op: FsOp) -> Result<(), FsError> {
        let changed_at = self.file.io.generation(&self.file.name);
        if changed_at == self.seen || self.file.io.plant() == Plant::StaleFlushedCloned {
            return Ok(());
        }
        Err(FsError::new(op, &self.file.name, FsKind::Stale { flushed_at: self.seen, changed_at }))
    }

    /// The file, to read.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_file(&self) -> &File<ReadOnly> {
        &self.file
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &FileName {
        &self.file.name
    }

    /// A new file at `path` beneath `dir` sharing this one's blocks: no bytes move, and none
    /// are forced out, this file being flushed. It never replaces: something at `path` is
    /// [`FsKind::Exists`]. A file system that cannot share blocks fails it, naming both
    /// volumes; nothing copies in its place ([`Flushed::copy_to`] is the copy). The new
    /// file's name is not synced. A file changed since its flush is refused before anything
    /// is made ([`FsKind::Stale`], naming the file): flushing it again gives a `Flushed` that
    /// clones.
    pub fn clone_to(&self, cx: &Cx, dir: &Dir<ReadWrite>, path: &Path) -> Result<Written, FsError> {
        self.not_stale(FsOp::CloneTo)?;
        let to = dir.beneath(path);
        dir.absent(cx, FsOp::CloneTo, &to)?;
        clone_file(&dir.io, cx, FsOp::CloneTo, &self.file.name, &to)?;
        Ok(Written::of(&dir.io, to))
    }

    /// As [`Written::copy_to`]: a copy, where a clone is not wanted or cannot be made.
    pub fn copy_to(
        &self,
        cx: &Cx,
        dir: &Dir<ReadWrite>,
        path: &Path,
        chunk: NonZero<usize>,
    ) -> Result<Written, FsError> {
        copy_to(&self.file, cx, dir, path, chunk)
    }
}

/// [`Written::copy_to`] and [`Flushed::copy_to`].
fn copy_to(
    of: &File<ReadOnly>,
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    chunk: NonZero<usize>,
) -> Result<Written, FsError> {
    let to = dir.beneath(path);
    dir.absent(cx, FsOp::CopyTo, &to)?;
    copy_file(&dir.io, cx, dir.quota.as_deref(), &of.name, &to, chunk)?;
    Ok(Written::of(&dir.io, to))
}

/// A file beneath a directory. A `File<ReadWrite>` is linear, finished with one of
/// [`File::close`]'s forms;
/// a `File<ReadOnly>` is not (see the module's doc).
pub struct File<#[blaze::linear] P: Rights> {
    io: Io,
    name: FileName,
    /// The quota of the directory it was opened from, which its writes count against; none
    /// on a read-only file, which writes nothing.
    quota: Option<Arc<Budget>>,
    /// Whether this handle made the file ([`Dir::create`]): then its name is no more durable
    /// than its directory's last name sync, and [`File::close_synced`] syncs it.
    made: bool,
    /// The rights themselves, not a `PhantomData`: a [`ReadWrite`] held makes the file linear.
    rights: P,
}

impl Clone for File<ReadOnly> {
    fn clone(&self) -> File<ReadOnly> {
        // clone: authority held, copied: a refcount each.
        File { io: self.io.clone(), name: self.name.clone(), quota: None, made: false, rights: ReadOnly }
    }
}

impl<#[blaze::linear] P: Rights> fmt::Debug for File<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rights = if P::WRITE { "ReadWrite" } else { "ReadOnly" };
        write!(f, "File<{rights}>({})", self.name)
    }
}

impl<#[blaze::linear] P: Rights> File<P> {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &FileName {
        &self.name
    }

    /// The same file, read only.
    pub fn read_only(&self) -> File<ReadOnly> {
        // clone: authority held, narrowed: a refcount each.
        File { io: self.io.clone(), name: self.name.clone(), quota: None, made: false, rights: ReadOnly }
    }

    /// Its length now.
    pub fn len(&self, cx: &Cx) -> Result<u64, FsError> {
        match stat(&self.io, cx, FsOp::Stat, &self.name)? {
            Some(meta) => Ok(meta.len),
            None => Err(FsError::new(FsOp::Stat, &self.name, FsKind::NotFound)),
        }
    }

    /// A read of up to `into.len()` bytes at `at` into `into`, in flight: its outcome, once
    /// waited for, is how many bytes it read, fewer at the end of the file.
    #[track_caller]
    pub fn read_into<'buf>(&'buf self, into: &'buf mut [u8], at: u64) -> Pending<'buf, ReadInto<'buf>> {
        if let Err(error) = positional_span(FsOp::Read, &self.name, at, into.len()) {
            return pending::refused(&self.io, "blaze_runtime::fs read_into", ReadInto { name: Err(error) });
        }
        // clone: the effect's name, a refcount.
        let file = self.name.clone();
        let len = into.len();
        let effect = |tag| Effect::Read { file, at, len, tag };
        pending::start(&self.io, "blaze_runtime::fs read_into", into, effect, ReadInto { name: Ok(&self.name) })
    }

    /// Up to `len` bytes at `at` added to `into`, fewer at the end of the file; how many.
    /// One `Effect::Read` through `Io::call`, which looks at the context's deadline first: on
    /// a native driver with inline calls the `pread` runs on this thread, with no handoff to
    /// the driver's threads; the simulation queues it, as `read_into` does, the same effect it
    /// can fail, delay and reorder.
    pub fn read_at(&self, cx: &Cx, at: u64, len: usize, into: &mut Bytes<'_>) -> Result<usize, FsError> {
        positional_span(FsOp::Read, &self.name, at, len)?;
        // clone: the effect's name, a refcount.
        let file = self.name.clone();
        match call(&self.io, cx, FsOp::Read, &self.name, |tag| Effect::Read { file, at, len, tag })? {
            Done::Read(bytes) if bytes.len() <= len => {
                into.try_extend(&bytes)
                    .map_err(|stopped| FsError::new(FsOp::Read, &self.name, FsKind::Stopped(stopped)))?;
                Ok(bytes.len())
            }
            done => Err(unexpected(FsOp::Read, &self.name, done)),
        }
    }

    /// The whole file added to `into`; how many bytes.
    ///
    /// On a native world with inline calls the bytes are read straight into `into`: it grows
    /// once by the file's length (from the open file's `fstat`) and one byte, one `pread`
    /// fills it, and nothing is copied after the kernel's copy (`Io::read_all_lent`; the growing
    /// copy of a driver's `Vec` was 3.35% of a one-function edit on tempo, 2026-11-20). A file
    /// whose length moved between that `fstat` and the read is refused by name
    /// ([`FsKind::Moved`]), `into` as it was: no second read (a writer still writing races a
    /// retry the same way; rule no-fallback). Elsewhere (the simulation, a guest's escape) one
    /// `Effect::ReadAll`, whose bytes are added as before.
    pub fn read_all(&self, cx: &Cx, into: &mut Bytes<'_>) -> Result<usize, FsError> {
        if let Some(lent) = self.io.read_all_lent(cx, &self.name, into) {
            return match lent {
                Ok(crate::io::ReadAllLent::Read(len)) => Ok(len),
                Ok(crate::io::ReadAllLent::Moved { stated, read }) => Err(FsError::new(FsOp::Read, &self.name, FsKind::Moved { stated, read })),
                Ok(crate::io::ReadAllLent::NotFound) => Ok(0),
                // alloc: an error's message.
                Ok(crate::io::ReadAllLent::Failed(error)) => Err(FsError::new(FsOp::Read, &self.name, FsKind::Driver(error.0))),
                Err(stopped) => Err(FsError::new(FsOp::Read, &self.name, FsKind::Stopped(stopped))),
            };
        }
        // clone: the effect's name, a refcount.
        let file = self.name.clone();
        let done = call(&self.io, cx, FsOp::Read, &self.name, |tag| Effect::ReadAll { file, tag })?;
        match done {
            Done::Read(bytes) => {
                into.try_extend(&bytes)
                    .map_err(|stopped| FsError::new(FsOp::Read, &self.name, FsKind::Stopped(stopped)))?;
                Ok(bytes.len())
            }
            done => Err(unexpected(FsOp::Read, &self.name, done)),
        }
    }

    /// Initiates non-blocking asynchronous kernel read-ahead for `len` bytes of this file
    /// starting at `at` (`Effect::ReadAdvise`: `F_RDADVISE` on macOS,
    /// `fadvise64(POSIX_FADV_WILLNEED)` on Linux). Read-only: any rights may ask it.
    pub fn read_advise(&self, cx: &Cx, at: u64, len: u64) -> Result<(), FsError> {
        // clone: the effect's name, a refcount.
        let file = self.name.clone();
        match call(&self.io, cx, FsOp::ReadAdvise, &self.name, |tag| Effect::ReadAdvise {
            file,
            offset: at,
            len,
            tag,
        })? {
            Done::Advised => Ok(()),
            done => Err(unexpected(FsOp::ReadAdvise, &self.name, done)),
        }
    }
}

/// Completion state for [`File::read_into`], stored inline inside [`Pending`] (zero heap alloc).
pub struct ReadInto<'buf> {
    name: Result<&'buf FileName, FsError>,
}

impl<'buf> pending::Complete<'buf> for ReadInto<'buf> {
    type Output = Result<usize, FsError>;

    fn complete(self, into: &'buf mut [u8], done: Result<Done, Stopped>) -> Self::Output {
        let name = self.name?;
        match done {
            Ok(Done::Read(bytes)) if bytes.len() <= into.len() => {
                into[..bytes.len()].copy_from_slice(&bytes);
                Ok(bytes.len())
            }
            Ok(done) => Err(unexpected(FsOp::Read, name, done)),
            Err(stopped) => Err(FsError::new(FsOp::Read, name, FsKind::Stopped(stopped))),
        }
    }
}

/// Completion state for [`File::write_from`], stored inline inside [`Pending`] (zero heap alloc).
pub enum WriteFrom<'buf> {
    InFlight { name: &'buf FileName, quota: Option<&'buf Budget>, asked: u64, after: bool },
    Refused(FsError),
}

impl<'buf> pending::Complete<'buf> for WriteFrom<'buf> {
    type Output = Result<(), FsError>;

    fn complete(self, _: &'buf mut [u8], done: Result<Done, Stopped>) -> Self::Output {
        match self {
            WriteFrom::Refused(err) => Err(err),
            WriteFrom::InFlight { name, quota, asked, after } => match done {
                Ok(Done::Written) => match quota {
                    Some(quota) if after => quota.take(asked).map_err(|over| FsError::new(FsOp::WriteAt, name, FsKind::OverQuota(over))),
                    Some(_) | None => Ok(()),
                },
                Ok(done) => Err(unexpected(FsOp::WriteAt, name, done)),
                Err(stopped) => Err(FsError::new(FsOp::WriteAt, name, FsKind::Stopped(stopped))),
            },
        }
    }
}

impl File<ReadWrite> {
    /// The bytes handed to the driver at the file's end, within the quota: lent for the call
    /// ([`Io::write_lent`]), so a native world writes them with no copy and the simulation
    /// queues its own copy, as before.
    fn append_bytes(&self, cx: &Cx, bytes: &[u8]) -> Result<(), FsError> {
        within(&self.io, self.quota.as_deref(), FsOp::Append, &self.name, Cast::<usize, u64>::widen(bytes.len()), || {
            match self.io.write_lent(cx, &self.name, crate::io::Lent::End, bytes) {
                Ok(Done::Appended) => Ok(()),
                Ok(done) => Err(unexpected(FsOp::Append, &self.name, done)),
                Err(stopped) => Err(FsError::new(FsOp::Append, &self.name, FsKind::Stopped(stopped))),
            }
        })
    }

    /// `bytes` added at the end, as durably as `durable` says: [`File::append_unsynced`],
    /// ordering barrier ([`Durable::Barrier`]), or [`File::append_synced`], chosen at run time.
    pub fn append(&self, cx: &Cx, bytes: &[u8], durable: Durable) -> Result<(), FsError> {
        match durable {
            Durable::No => self.append_unsynced(cx, bytes, Unsynced::No),
            Durable::Started => self.append_unsynced(cx, bytes, Unsynced::Started),
            Durable::Barrier => {
                self.append_bytes(cx, bytes)?;
                self.barrier(cx)
            }
            Durable::Yes => self.append_synced(cx, bytes),
        }
    }

    /// `bytes` added at the end, not flushed: it never waits for the device, and a crash
    /// keeps a prefix of them until a later [`File::flush`] has returned.
    pub fn append_unsynced(&self, cx: &Cx, bytes: &[u8], unsynced: Unsynced) -> Result<(), FsError> {
        self.append_bytes(cx, bytes)?;
        started(&self.io, &self.name, unsynced);
        Ok(())
    }

    /// Appends every slice in `parts` in order in a single write call (coalescing multiple
    /// non-empty slices in an ephemeral [`Cx::scratch`] buffer so nothing escapes to the task
    /// frame or global heap).
    pub fn append_vectored_unsynced(&self, cx: &Cx, parts: &[&[u8]], unsynced: Unsynced) -> Result<(), FsError> {
        let mut non_empty = 0usize;
        let mut single: &[u8] = &[];
        let mut total = 0usize;
        for &p in parts {
            if !p.is_empty() {
                non_empty += 1;
                single = p;
                total = total.saturating_add(p.len());
            }
        }
        if non_empty == 0 {
            return cx.check().map_err(|s| FsError::new(FsOp::Append, &self.name, FsKind::Stopped(s)));
        }
        if non_empty == 1 {
            return self.append_unsynced(cx, single, unsynced);
        }
        let reserve = total.saturating_add(4096);
        cx.scratch(reserve, |scx| {
            let mut buf = Bytes::with_capacity_in(scx.frame(), "blaze_runtime::fs::append_vectored", total)
                .map_err(|s| FsError::new(FsOp::Append, &self.name, FsKind::Stopped(s)))?;
            for &p in parts {
                if !p.is_empty() {
                    buf.try_extend(p)
                        .map_err(|s| FsError::new(FsOp::Append, &self.name, FsKind::Stopped(s)))?;
                }
            }
            self.append_unsynced(scx, buf.as_slice(), unsynced)
        })
        .map_err(|s| FsError::new(FsOp::Append, &self.name, FsKind::Stopped(s)))?
    }

    /// `bytes` added at the end, then the file flushed: once this returns a crash keeps
    /// them, and everything written to the file before them.
    pub fn append_synced(&self, cx: &Cx, bytes: &[u8]) -> Result<(), FsError> {
        self.append_bytes(cx, bytes)?;
        self.flush(cx)
    }

    /// A write of `from` at `at`, past the end making it longer, in flight; not flushed. The
    /// bytes are copied as it starts (see [`crate::pending`]), and stay lent until it ends.
    #[track_caller]
    pub fn write_from<'buf>(&'buf self, from: &'buf [u8], at: u64) -> Pending<'buf, WriteFrom<'buf>> {
        let name = &self.name;
        if let Err(error) = positional_span(FsOp::WriteAt, name, at, from.len()) {
            return pending::refused(&self.io, "blaze_runtime::fs write_from", WriteFrom::Refused(error));
        }
        let asked = Cast::<usize, u64>::widen(from.len());
        // The planted bug of the budget tests: the quota is looked at once the bytes are written.
        let after = self.io.plant() == Plant::BudgetCheckedAfter;
        let quota = self.quota.as_deref();
        let short = match quota {
            Some(quota) if !after => quota.take(asked).err(),
            Some(_) | None => None,
        };
        if let Some(short) = short {
            return pending::refused(&self.io, "blaze_runtime::fs write_from", WriteFrom::Refused(FsError::new(FsOp::WriteAt, name, FsKind::OverQuota(short))));
        }
        // clone: the effect's name, a refcount.
        let file = self.name.clone();
        // alloc: the effect's bytes, which blaze-core's `Effect` owns.
        let bytes = from.to_vec();
        let effect = |tag| Effect::WriteAt { file, at, bytes, tag };
        pending::start(&self.io, "blaze_runtime::fs write_from", &mut [], effect, WriteFrom::InFlight { name, quota, asked, after })
    }

    /// `bytes` written at `at`, past the end making it longer, as durably as `durable`
    /// says: [`File::write_at_unsynced`], ordering barrier ([`Durable::Barrier`]), or
    /// [`File::write_at_synced`], chosen at run time.
    pub fn write_at(&self, cx: &Cx, at: u64, bytes: &[u8], durable: Durable) -> Result<(), FsError> {
        match durable {
            Durable::No => self.write_at_unsynced(cx, at, bytes, Unsynced::No),
            Durable::Started => self.write_at_unsynced(cx, at, bytes, Unsynced::Started),
            Durable::Barrier => {
                self.write_at_unsynced(cx, at, bytes, Unsynced::No)?;
                self.barrier(cx)
            }
            Durable::Yes => self.write_at_synced(cx, at, bytes),
        }
    }

    /// `bytes` written at `at`, not flushed: what [`File::write_from`] waited for does, with
    /// the bytes lent for the call (`Io::write_lent`): a native world writes them with no
    /// copy, the simulation queues its own copy as `write_from` did. Within the quota as
    /// `write_from` is. It never waits for the device.
    pub fn write_at_unsynced(&self, cx: &Cx, at: u64, bytes: &[u8], unsynced: Unsynced) -> Result<(), FsError> {
        cx.stopped_by(self.io.now())
            .map_err(|stopped| FsError::new(FsOp::WriteAt, &self.name, FsKind::Stopped(stopped)))?;
        positional_span(FsOp::WriteAt, &self.name, at, bytes.len())?;
        within(&self.io, self.quota.as_deref(), FsOp::WriteAt, &self.name, Cast::<usize, u64>::widen(bytes.len()), || {
            match self.io.write_lent(cx, &self.name, crate::io::Lent::At(at), bytes) {
                Ok(Done::Written) => Ok(()),
                Ok(done) => Err(unexpected(FsOp::WriteAt, &self.name, done)),
                Err(stopped) => Err(FsError::new(FsOp::WriteAt, &self.name, FsKind::Stopped(stopped))),
            }
        })?;
        started(&self.io, &self.name, unsynced);
        Ok(())
    }

    /// `bytes` written at `at`, then the file flushed: once this returns a crash keeps them.
    pub fn write_at_synced(&self, cx: &Cx, at: u64, bytes: &[u8]) -> Result<(), FsError> {
        self.write_at_unsynced(cx, at, bytes, Unsynced::No)?;
        self.flush(cx)
    }

    /// Writes every slice in `parts` contiguously starting at `at` in a single write call
    /// (coalescing multiple non-empty slices in an ephemeral [`Cx::scratch`] buffer).
    pub fn write_vectored_unsynced(&self, cx: &Cx, at: u64, parts: &[&[u8]], unsynced: Unsynced) -> Result<(), FsError> {
        let mut non_empty = 0usize;
        let mut single: &[u8] = &[];
        let mut total = 0usize;
        for &p in parts {
            if !p.is_empty() {
                non_empty += 1;
                single = p;
                total = total.checked_add(p.len())
                    .ok_or_else(|| driver_error(FsOp::WriteAt, &self.name, &"vectored write length overflow"))?;
            }
        }
        if non_empty == 0 {
            cx.stopped_by(self.io.now())
                .map_err(|stopped| FsError::new(FsOp::WriteAt, &self.name, FsKind::Stopped(stopped)))?;
            return positional_span(FsOp::WriteAt, &self.name, at, 0);
        }
        if non_empty == 1 {
            return self.write_at_unsynced(cx, at, single, unsynced);
        }
        positional_span(FsOp::WriteAt, &self.name, at, total)?;
        let reserve = total.saturating_add(4096);
        cx.scratch(reserve, |scx| {
            let mut buf = Bytes::with_capacity_in(scx.frame(), "blaze_runtime::fs::write_vectored", total)
                .map_err(|s| FsError::new(FsOp::WriteAt, &self.name, FsKind::Stopped(s)))?;
            for &p in parts {
                if !p.is_empty() {
                    buf.try_extend(p)
                        .map_err(|s| FsError::new(FsOp::WriteAt, &self.name, FsKind::Stopped(s)))?;
                }
            }
            self.write_at_unsynced(scx, at, buf.as_slice(), unsynced)
        })
        .map_err(|s| FsError::new(FsOp::WriteAt, &self.name, FsKind::Stopped(s)))?
    }

    /// Gather-writes pre-owned `chunks` contiguously starting at `at` via [`Effect::WriteMany`]
    /// (`pwritev` on Unix), as durably as `durable` says; returns total bytes written. For
    /// small borrowed slices, prefer [`File::write_vectored_unsynced`], which coalesces in
    /// `cx.scratch` with zero heap allocation.
    pub fn write_many_at(&self, cx: &Cx, at: u64, chunks: Vec<Vec<u8>>, durable: Durable) -> Result<u64, FsError> {
        match durable {
            Durable::No => self.write_many_at_unsynced(cx, at, chunks, Unsynced::No),
            Durable::Started => self.write_many_at_unsynced(cx, at, chunks, Unsynced::Started),
            Durable::Barrier => {
                let bytes = self.write_many_at_unsynced(cx, at, chunks, Unsynced::No)?;
                self.barrier(cx)?;
                Ok(bytes)
            }
            Durable::Yes => self.write_many_at_synced(cx, at, chunks),
        }
    }

    /// Gather-writes pre-owned `chunks` contiguously starting at `at` via [`Effect::WriteMany`]
    /// (`pwritev` on Unix), without waiting for the device; returns total bytes written.
    pub fn write_many_at_unsynced(
        &self,
        cx: &Cx,
        at: u64,
        chunks: Vec<Vec<u8>>,
        unsynced: Unsynced,
    ) -> Result<u64, FsError> {
        cx.stopped_by(self.io.now())
            .map_err(|stopped| FsError::new(FsOp::WriteAt, &self.name, FsKind::Stopped(stopped)))?;
        let total = chunks
            .iter()
            .try_fold(0usize, |sum, chunk| sum.checked_add(chunk.len()))
            .ok_or_else(|| driver_error(FsOp::WriteAt, &self.name, &"gather write length overflow"))?;
        positional_span(FsOp::WriteAt, &self.name, at, total)?;
        let total = Cast::<usize, u64>::widen(total);
        let mut written = 0u64;
        within(&self.io, self.quota.as_deref(), FsOp::WriteAt, &self.name, total, || {
            // clone: the effect's name, a refcount.
            let file = self.name.clone();
            match call(&self.io, cx, FsOp::WriteAt, &self.name, |tag| Effect::WriteMany {
                file,
                at,
                chunks,
                tag,
            })? {
                Done::WrittenMany { bytes } => {
                    written = bytes;
                    Ok(())
                }
                done => Err(unexpected(FsOp::WriteAt, &self.name, done)),
            }
        })?;
        started(&self.io, &self.name, unsynced);
        Ok(written)
    }

    /// Gather-writes pre-owned `chunks` contiguously starting at `at` via [`Effect::WriteMany`]
    /// and flushes the file; returns total bytes written.
    pub fn write_many_at_synced(&self, cx: &Cx, at: u64, chunks: Vec<Vec<u8>>) -> Result<u64, FsError> {
        let bytes = self.write_many_at_unsynced(cx, at, chunks, Unsynced::No)?;
        self.flush(cx)?;
        Ok(bytes)
    }

    /// The file cut or grown to `len`, as durably as `durable` says: [`File::set_len_unsynced`],
    /// ordering barrier ([`Durable::Barrier`]), or [`File::set_len_synced`], chosen at run time.
    pub fn set_len(&self, cx: &Cx, len: u64, durable: Durable) -> Result<(), FsError> {
        match durable {
            Durable::No => self.set_len_unsynced(cx, len, Unsynced::No),
            Durable::Started => self.set_len_unsynced(cx, len, Unsynced::Started),
            Durable::Barrier => {
                self.set_len_unsynced(cx, len, Unsynced::No)?;
                self.barrier(cx)
            }
            Durable::Yes => self.set_len_synced(cx, len),
        }
    }

    /// The file cut or grown to `len`, not flushed: it never waits for the device.
    pub fn set_len_unsynced(&self, cx: &Cx, len: u64, unsynced: Unsynced) -> Result<(), FsError> {
        within(&self.io, self.quota.as_deref(), FsOp::SetLen, &self.name, len, || {
            truncate(&self.io, cx, FsOp::SetLen, &self.name, len, Missing::Refuse)
        })?;
        started(&self.io, &self.name, unsynced);
        Ok(())
    }

    /// The file cut or grown to `len`, then flushed: once this returns a crash keeps it so.
    pub fn set_len_synced(&self, cx: &Cx, len: u64) -> Result<(), FsError> {
        self.set_len_unsynced(cx, len, Unsynced::No)?;
        self.flush(cx)
    }

    /// Preallocates contiguous disk space for this file to at least `len` bytes without
    /// zero-filling through user memory (`Effect::Allocate`: `F_PREALLOCATE` + `ftruncate` on
    /// macOS, `fallocate(0)` on Linux). Never shrinks the file; not flushed until a later
    /// [`File::flush`] or [`File::barrier`].
    pub fn preallocate(&self, cx: &Cx, len: u64) -> Result<(), FsError> {
        within(&self.io, self.quota.as_deref(), FsOp::Preallocate, &self.name, len, || {
            // clone: the effect's name, a refcount.
            let file = self.name.clone();
            match call(&self.io, cx, FsOp::Preallocate, &self.name, |tag| Effect::Allocate {
                file,
                len,
                tag,
            })? {
                Done::Allocated => Ok(()),
                done => Err(unexpected(FsOp::Preallocate, &self.name, done)),
            }
        })
    }

    /// Punches a hole of `len` bytes starting at `at` in this file (`Effect::Discard`:
    /// `F_PUNCHHOLE` on macOS, `fallocate(FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE)` on
    /// Linux), freeing the backing blocks so the range reads back as zeros without changing
    /// the file's length.
    pub fn punch_hole(&self, cx: &Cx, at: u64, len: u64) -> Result<(), FsError> {
        // clone: the effect's name, a refcount.
        let file = self.name.clone();
        match call(&self.io, cx, FsOp::PunchHole, &self.name, |tag| Effect::Discard {
            file,
            offset: at,
            len,
            tag,
        })? {
            Done::Discarded => Ok(()),
            done => Err(unexpected(FsOp::PunchHole, &self.name, done)),
        }
    }

    /// Issues an ordering barrier on this file (`Effect::Barrier`: `F_BARRIERFSYNC` on macOS,
    /// `fdatasync` on Linux): writes before this are ordered before subsequent writes or
    /// renames, without a full drive-cache flush (`F_FULLFSYNC`).
    pub fn barrier(&self, cx: &Cx) -> Result<(), FsError> {
        barrier_wait(&self.io, cx, FsOp::Flush, &self.name)
    }

    /// The wait for the device: every byte written to the file before this was called has
    /// reached the disk once it returns. Its bytes only: the name of a file this handle made
    /// is durable once its directory's names are synced ([`File::close_synced`],
    /// [`Dir::sync_names`]).
    pub fn flush(&self, cx: &Cx) -> Result<(), FsError> {
        if self.io.plant() == Plant::SyncSkipped {
            return Ok(());
        }
        flush_wait(&self.io, cx, FsOp::Flush, &self.name)
    }

    /// The file finished, as durably as `durable` says: [`File::close_unsynced`],
    /// [`File::close_barrier`], or [`File::close_synced`], chosen at run time.
    #[blaze::consumes]
    pub fn close(self, cx: &Cx, durable: Durable) -> Result<Placed, FsError> {
        match durable {
            Durable::No => self.close_unsynced(Unsynced::No).map(Placed::Written),
            Durable::Started => self.close_unsynced(Unsynced::Started).map(Placed::Written),
            Durable::Barrier => self.close_barrier(cx).map(Placed::Written),
            Durable::Yes => self.close_synced(cx).map(Placed::Flushed),
        }
    }

    /// The file finished with an ordering barrier (`Effect::Barrier`: `F_BARRIERFSYNC` on
    /// macOS, `fdatasync` on Linux) and no full drive-cache flush: returns a [`Written`].
    #[blaze::consumes]
    pub fn close_barrier(self, cx: &Cx) -> Result<Written, FsError> {
        let File { io, name, quota: _, made: _, rights } = self;
        rights.finished();
        barrier_wait(&io, cx, FsOp::Close, &name)?;
        Ok(Written::of(&io, name))
    }

    /// The file finished with nothing synced: a [`Written`], whose bytes a crash may lose or
    /// tear. It takes no `Cx`: it cannot wait. Told [`Unsynced::Started`] it begins the
    /// file's write-back and waits for nothing. It cannot fail today; the `Result` is the
    /// shape every close has.
    #[blaze::consumes]
    pub fn close_unsynced(self, unsynced: Unsynced) -> Result<Written, FsError> {
        let File { io, name, quota: _, made: _, rights } = self;
        rights.finished();
        started(&io, &name, unsynced);
        Ok(Written::of(&io, name))
    }

    /// The file finished and synced: its bytes flushed and, if this handle made it
    /// ([`Dir::create`]), its directory's names synced, so a crash keeps the file and every
    /// byte written to it. A [`Flushed`], or the sync's error, op [`FsOp::Close`].
    #[blaze::consumes]
    pub fn close_synced(self, cx: &Cx) -> Result<Flushed, FsError> {
        let File { io, name, quota: _, made, rights } = self;
        rights.finished();
        let seen = io.generation(&name);
        if io.plant() == Plant::CloseSkipsSync {
            return Ok(Flushed::of(&io, name, seen));
        }
        flush_wait(&io, cx, FsOp::Close, &name)?;
        if made {
            sync_names(&io, cx, FsOp::Close, &name, None)?;
        }
        Ok(Flushed::of(&io, name, seen))
    }
}

/// What a [`Buffered::push`] did with its bytes: which of its two costs it paid.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pushed {
    /// Kept in the buffer: nothing was handed to the driver and nothing waited.
    Held,
    /// The buffer had no room: this many bytes (what was held, and the push's own where they
    /// are as long as the buffer) were appended to the file, each append waited for.
    Wrote(usize),
}

/// A buffer of appends to one file: bytes pushed are kept until the buffer is full, written
/// out ([`Buffered::write_out`]) or finished. A writer that buffers is this type and no
/// other: [`File::append`] hands every call to the driver and keeps nothing back.
///
/// The buffer is `capacity` bytes in the frame its maker hands in, reserved once, so a push
/// never allocates. What it writes is appended unsynced: how durable the file is stays its
/// close's to say.
///
/// Linear (`#[blaze::linear]`): bytes still held are not in the file, so leaving one
/// unfinished is a compile error, and it ends with [`Buffered::finish`], which writes them
/// out and returns that write's error. A panic that unwinds past one drops the bytes it
/// held: its abandonment path is their loss, as a crash would lose them.
#[blaze::linear]
#[must_use = "a buffered writer is finished with finish(cx): the bytes it holds are not in its file"]
pub struct Buffered<'f, 'a> {
    file: &'f File<ReadWrite>,
    held: Bytes<'a>,
    capacity: usize,
    unfinished: Unfinished,
}

impl File<ReadWrite> {
    /// A buffer of appends to this file, `capacity` bytes in `frame`, reserved here: finished
    /// with [`Buffered::finish`]. With no room for it in `frame` it is
    /// [`Stopped::OutOfMemory`], naming the buffer.
    #[blaze::nonblocking]
    #[track_caller]
    pub fn buffered<'f, 'a>(
        &'f self,
        frame: &'a Frame,
        capacity: NonZero<usize>,
    ) -> Result<Buffered<'f, 'a>, FsError> {
        let mut held = Bytes::new_in(frame, "blaze_runtime::fs buffered");
        held.try_reserve(capacity.get())
            .map_err(|stopped| FsError::new(FsOp::Append, &self.name, FsKind::Stopped(stopped)))?;
        Ok(Buffered {
            file: self,
            held,
            capacity: capacity.get(),
            unfinished: Unfinished::new("fs::Buffered", "finish(cx)"),
        })
    }
}

impl Buffered<'_, '_> {
    /// How many bytes are held and not yet in the file.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn held(&self) -> usize {
        self.held.len()
    }

    /// `bytes` added, in order after everything pushed before. With room in the buffer they
    /// are kept ([`Pushed::Held`]: no wait, no allocation); without, what is held is
    /// appended to the file first, and `bytes` too where they are as long as the buffer
    /// ([`Pushed::Wrote`]). On an error nothing of this push was kept or written, and what
    /// was held may have been written.
    pub fn push(&mut self, cx: &Cx, bytes: &[u8]) -> Result<Pushed, FsError> {
        if self.held.len() + bytes.len() <= self.capacity {
            self.keep(bytes)?;
            return Ok(Pushed::Held);
        }
        let mut wrote = self.write_out(cx)?;
        if bytes.len() >= self.capacity {
            self.file.append_unsynced(cx, bytes, Unsynced::No)?;
            wrote += bytes.len();
        } else {
            self.keep(bytes)?;
        }
        Ok(Pushed::Wrote(wrote))
    }

    /// `bytes`, which fit, kept in the buffer.
    fn keep(&mut self, bytes: &[u8]) -> Result<(), FsError> {
        self.held
            .try_extend(bytes)
            .map_err(|stopped| FsError::new(FsOp::Append, &self.file.name, FsKind::Stopped(stopped)))
    }

    /// What is held appended to the file now, unsynced, and the buffer emptied: how many
    /// bytes. On an error they stay held.
    pub fn write_out(&mut self, cx: &Cx) -> Result<usize, FsError> {
        let held = self.held.len();
        if held > 0 {
            self.file.append_unsynced(cx, self.held.as_slice(), Unsynced::No)?;
            self.held.clear();
        }
        Ok(held)
    }

    /// The writer finished: what it held appended to the file, unsynced; how many bytes. On
    /// an error they are lost with the writer, and the error says so by being returned. The
    /// one way a `Buffered` ends.
    #[blaze::consumes]
    pub fn finish(self, cx: &Cx) -> Result<usize, FsError> {
        let Buffered { file, held, capacity: _, unfinished } = self;
        unfinished.finished();
        if held.is_empty() {
            return Ok(0);
        }
        file.append_unsynced(cx, held.as_slice(), Unsynced::No)?;
        Ok(held.len())
    }
}

impl fmt::Debug for Buffered<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Buffered({} of {} bytes held for {})", self.held.len(), self.capacity, self.file.name)
    }
}
