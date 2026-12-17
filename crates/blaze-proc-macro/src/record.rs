//! The expansion record: what one call gave, kept as a row of its crate's results table
//! ([`table`]): `base → read list → answer`.
//!
//! - The base is computed from text before the run ([`base_key`]): the module's wasm digest,
//!   the macro's index, name and kind, the edition, and the input's and the attribute's tokens
//!   as the macro sees them (kind, spacing and text; never a position or a context, which it
//!   cannot see).
//! - The read list names what the run read (`env:NAME`, `file:path`, `dir:path`,
//!   `stat:path`, paths from the workspace root) and the answer each had; a lookup values
//!   each now ([`crate::sandbox::answer_now`]), so a changed file or variable misses exactly
//!   the expansions that read it.
//! - The answer is the [`Produced`] in canonical bytes ([`answer_pieces`]). Two runs of one key
//!   write equal bytes, wherever the checkout is; two answers under equal reads and digests
//!   are refused (rule 21).
//!
//! The store's folder also holds the build scripts' records, one write-once file each
//! ([`DirStore::build_scripts`], blaze-record's [`Store`]): a put never replaces bytes, and
//! other bytes under a held key are refused.

#[cfg(test)]
use std::path::Path;

use bstd::cx::{Cx, CxSpawn};
use bstd::fs::{Content, Dir, Durable, FsError, FsKind, ReadWrite};
use bstd::io::OpenError;
use bstd::mem::TASK_FRAME;
use core::time::Duration;
use bstd::path::Path as BPath;

use blaze_expand::{
    CallPath, Ctx, Delim, Edition, LitKind, ProcCall, ProcDiagnostic, ProcKind, ProcLevel, Produced, Raw, ReadAnswer, Reads, Spacing, Text,
    TokenKind, TokenOrigin, TokenStream, Transparency,
};
use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;
use blaze_record::{Kind, Store, Tally};

#[cfg(feature = "runtime")]
use blaze_build_script::guarded::GuardedVec;
use crate::module::Exported;

/// What a record file ends in: the digest of every byte before it under this domain. A file
/// whose end is not its body's seal is a crash's torn write (a publish is not synced: records
/// are derived, remade by a rerun), read as a miss and replaced by the next put.
const SEAL: &str = "blaze expansion record seal 1";
pub(crate) const SEAL_LEN: usize = 32;
// Per-file storage budgets include the seal. Crate tables use 64-bit offsets
// and can legitimately span more than 4 GiB.
pub(crate) const MAX_RECORD: u64 = 512 << 20;
const MAX_TABLE: u64 = 8 << 30;
const MAX_DIAGNOSTICS: usize = 1 << 22;
const MAX_MESSAGES: usize = 1 << 28;

/// Verifies a sealed record file's trailing [`SEAL`] and returns its unsealed body bytes, or
/// `None` if the file is truncated or its seal does not match.
pub fn unseal_record(bytes: &[u8]) -> Option<&[u8]> {
    let body_len = bytes.len().checked_sub(SEAL_LEN)?;
    let (body, seal) = bytes.split_at(body_len);
    (ContentId::of(SEAL, body).0 == seal).then_some(body)
}

/// How long one record read or publish may take (rule 18): a record is a small file, so a
/// minute is a hang, failed by the effect layer naming the record.
const RECORD_BUDGET: Duration = Duration::from_secs(60);

/// What a read of a record's file found ([`OnDir::read`]).
enum Held {
    /// Too large to read. A malformed boot voucher cannot vouch for a table.
    Oversized,
    /// No file under the name.
    Absent,
    /// A single read supplied all bytes.
    Whole(Vec<u8>),
    /// Multiple reads by name may span two publications. Always verify the seal.
    Split(Vec<u8>),
    /// A longer file took the name between the read's two effects: only its start was read.
    Replaced,
}

/// The records' one home: a directory of the effect layer, a narrow `CxSpawn` capability to create
/// per-operation root contexts without holding a whole `Io`, and the machine's boot id (when known)
/// so whole-table vouchers stay valid within one boot.
pub struct OnDir {
    pub cx: CxSpawn,
    pub boot: Option<blaze_core::Boot>,
    pub dir: Dir<ReadWrite>,
}

impl OnDir {
    fn path(name: &RecordName) -> Result<BPath, FilesError> {
        BPath::new(name.as_str()).map_err(|cause| FilesError::Name { name: *name, cause })
    }

    fn cx(&self, name: &RecordName) -> Result<Cx, FilesError> {
        self.cx.cx(RECORD_BUDGET, TASK_FRAME).map_err(|cause| FilesError::Stopped { name: *name, cause: RecordStop::Task(cause) })
    }

    /// Request storage only after checking the file size. The returned length excludes the
    /// seal and the extra byte used to detect growth. Missing or invalid records are misses.
    #[cfg(feature = "runtime")]
    fn read_sealed_bounded<B: core::ops::DerefMut<Target = [u8]>>(
        &self,
        name: &RecordName,
        max_bytes: u64,
        single_read_plant: bool,
        buffer: impl FnOnce(usize) -> B,
    ) -> Result<Option<(B, usize)>, FilesError> {
        let cx = self.cx(name)?;
        let file = match self.dir.open_read(&cx, &Self::path(name)?) {
            Ok(file) => file,
            Err(error) if error.kind == FsKind::NotFound => return Ok(None),
            Err(error) => return Err(FilesError::Effect(error)),
        };
        let len_u64 = match file.len(&cx) {
            Ok(len) => len,
            Err(error) if error.kind == FsKind::NotFound => return Ok(None),
            Err(error) => return Err(FilesError::Effect(error)),
        };
        if len_u64 > max_bytes {
            return Ok(None);
        }
        let cap = name.read_capacity(len_u64)?;
        let mut bytes = buffer(cap);
        // Loop until `cap` (`len + 1`, proving file growth) or a zero-length read proves true EOF
        // so short positional reads on FUSE/network filesystems never truncate a valid record and
        // trigger a false corruption repair.
        let mut filled = 0usize;
        while filled < cap {
            let step_off = name.offset(filled)?;
            let dst = bytes.get_mut(filled..cap).ok_or(FilesError::Stopped { name: *name, cause: RecordStop::Limit })?;
            let n = file.read_into(dst, step_off).wait(&cx).map_err(FilesError::Effect)?;
            if n == 0 {
                break;
            }
            filled = filled.checked_add(n).ok_or(FilesError::Stopped { name: *name, cause: RecordStop::Limit })?;
            if single_read_plant {
                break;
            }
        }
        if filled >= cap {
            return Err(FilesError::OtherBytes { name: *name });
        }
        let read = bytes.get(..filled).ok_or(FilesError::Stopped { name: *name, cause: RecordStop::Limit })?;
        let Some(body_len) = unseal_record(read).map(<[u8]>::len) else {
            return Ok(None);
        };
        Ok(Some((bytes, body_len)))
    }

    /// The bytes at `name`, bounded before allocation. [`Held::Absent`] when nothing is there.
    ///
    /// Accumulate short reads until EOF or the extra byte proves growth. Preserve whether
    /// the bytes came from a single read for the table's boot voucher.
    fn read(&self, name: &RecordName, max: u64) -> Result<Held, FilesError> {
        let cx = self.cx(name)?;
        let file = match self.dir.open_read(&cx, &Self::path(name)?) {
            Ok(file) => file,
            Err(error) if error.kind == FsKind::NotFound => return Ok(Held::Absent),
            Err(error) => return Err(FilesError::Effect(error)),
        };
        let len = match file.len(&cx) {
            Ok(len) if len > max => return Ok(Held::Oversized),
            Ok(len) => len,
            Err(error) if error.kind == FsKind::NotFound => return Ok(Held::Absent),
            Err(error) => return Err(FilesError::Effect(error)),
        };
        let cap = name.read_capacity(len)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(cap).map_err(|cause| FilesError::Stopped { name: *name, cause: RecordStop::Reserve(cause) })?;
        bytes.resize(cap, 0u8);
        let mut read = file.read_into(&mut bytes, 0).wait(&cx).map_err(FilesError::Effect)?;
        let first = read;
        while read != 0 && read < cap {
            let dst = bytes.get_mut(read..).ok_or(FilesError::Stopped { name: *name, cause: RecordStop::Limit })?;
            let step = file.read_into(dst, name.offset(read)?).wait(&cx).map_err(FilesError::Effect)?;
            if step == 0 {
                break;
            }
            read = read.checked_add(step).ok_or(FilesError::Stopped { name: *name, cause: RecordStop::Limit })?;
        }
        if read >= cap {
            return Ok(Held::Replaced);
        }
        bytes.truncate(read);
        Ok(if read == first { Held::Whole(bytes) } else { Held::Split(bytes) })
    }

    /// `name` made to hold `whole` (a record's body with its seal at its end), replaced all
    /// at once for a reader (never a part), nothing synced: after a power cut it holds what
    /// it held, or a torn part. The slice is handed to the effect as it lies: nothing here
    /// copies it or bounds its length.
    fn publish(&self, name: &RecordName, whole: &[u8]) -> Result<(), FilesError> {
        let cx = self.cx(name)?;
        self.dir.publish(&cx, &Self::path(name)?, Content::bytes(whole), Durable::No).map(|_| ()).map_err(FilesError::Effect)
    }

    /// `name` published atomically ONLY if absent (compare-and-publish via `Effect::Link`),
    /// returning `Ok(true)` if created or `Ok(false)` if another file already occupies `name`.
    fn publish_if_absent(&self, name: &RecordName, whole: &[u8]) -> Result<bool, FilesError> {
        let cx = self.cx(name)?;
        self.dir.publish_if_absent(&cx, &Self::path(name)?, Content::bytes(whole), Durable::No).map_err(FilesError::Effect)
    }

    /// Acquires an exclusive advisory file lock under the record store for serializing
    /// corrupted/oversized record repair across concurrent commands.
    fn lock_exclusive(&self, name: &RecordName) -> Result<bstd::fs::FileLock, FilesError> {
        let cx = self.cx(name)?;
        self.dir.lock_exclusive(&cx, &Self::path(name)?).map_err(FilesError::Effect)
    }

    /// Recheck under the same lock and directory used to repair a torn record.
    /// A competing writer's whole answer always wins.
    fn repair_sealed(
        &self,
        lock: RecordName,
        name: &RecordName,
        expected: &[u8],
        whole: &[u8],
        limit: Option<u64>,
        single_read_plant: bool,
    ) -> Result<(), FilesError> using alloc: Alloc<'_> {
        let guard = self.lock_exclusive(&lock)?;
        let result = self.cx(name).and_then(|cx| {
            // For ordinary records, a file too large for the read buffer is an error.
            // Only probe records have a format limit above which they are invalid.
            let max = limit.unwrap_or(MAX_RECORD);
            let held = guard.read_bounded(&cx, &Self::path(name)?, max, single_read_plant, alloc).map_err(FilesError::Effect)?;
            match held {
                bstd::fs::BoundedRead::Absent => {}
                bstd::fs::BoundedRead::Oversized => {
                    if limit.is_none() {
                        return Err(FilesError::Stopped { name: *name, cause: RecordStop::Limit });
                    }
                }
                bstd::fs::BoundedRead::Grew => return Err(FilesError::OtherBytes { name: *name }),
                bstd::fs::BoundedRead::Whole(bytes) => {
                    if let Some(body) = unseal_record(bytes.as_slice()) {
                        return if body == expected { Ok(()) } else { Err(FilesError::OtherBytes { name: *name }) };
                    }
                }
            }
            self.publish_under_lock(&guard, name, whole)
        });
        let unlocked = self.cx(&lock).and_then(|cx| guard.unlock(&cx).map_err(FilesError::Effect));
        combine_repair_and_unlock(result, unlocked)
    }

    /// Atomically publishes `whole` at `name` through `guard`'s opened root capability so the
    /// publish and lock always target the exact same directory inode.
    fn publish_under_lock(&self, guard: &bstd::fs::FileLock, name: &RecordName, whole: &[u8]) -> Result<(), FilesError> {
        let cx = self.cx(name)?;
        guard.publish_unsynced(&cx, &Self::path(name)?, whole).map_err(FilesError::Effect)
    }

    /// [`RecordPlant::FramedPublish`]'s write: `whole` copied into the task's frame, then
    /// published from there, so a record longer than the frame is refused. Never taken but by
    /// the planted bug's test.
    fn publish_framed(&self, name: &RecordName, whole: &[u8]) -> Result<(), FilesError> {
        let cx = self.cx(name)?;
        let mut framed = bstd::mem::Bytes::new_in(cx.frame(), "a record copied into the task's frame");
        framed.try_extend(whole).map_err(|cause| FilesError::Stopped { name: *name, cause: RecordStop::Task(cause) })?;
        self.dir.publish(&cx, &Self::path(name)?, Content::bytes(framed.as_slice()), Durable::No).map(|_| ()).map_err(FilesError::Effect)
    }

    /// [`RecordPlant::RenameFirst`]'s write: `name` cut to nothing in place, then `whole`
    /// appended in three parts. Never taken but by the simulation's planted bug.
    fn write_in_place(&self, name: &RecordName, whole: &[u8]) -> Result<(), FilesError> {
        let cx = self.cx(name)?;
        let file = self.dir.create(&cx, &Self::path(name)?).map_err(FilesError::Effect)?;
        let (body, seal) = whole.split_at(whole.len().saturating_sub(SEAL_LEN));
        let (first, second) = body.split_at(body.len() / 2);
        let appended = file
            .append(&cx, first, Durable::No)
            .and_then(|()| file.append(&cx, second, Durable::No))
            .and_then(|()| file.append(&cx, seal, Durable::No));
        // The file is finished whether or not an append failed: the part written stays there.
        let closed = file.close(&cx, Durable::No).map(|_| ());
        appended.and(closed).map_err(FilesError::Effect)
    }
}

#[derive(Clone, Copy)]
enum RecordIgnore {
    BootIdUnavailable,
    FsUnavailable,
    NormUtf8,
}

impl bstd::error::Why for RecordIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::BootIdUnavailable => "record-boot-id: boot voucher is an optional fast path; absence falls back to full table checks",
            Self::FsUnavailable => "record-fs-unavailable: world lacks fs capability; mapped to HomeWhy::NoSecondTree",
            Self::NormUtf8 => "record-norm-utf8: replacing ASCII backslashes in a valid &str cannot produce invalid UTF-8",
        }
    }
}

/// Short static reason string for a [`bstd::fs::HomeWhy`] refusal.
pub const fn home_why_str(why: &bstd::fs::HomeWhy) -> &'static str {
    match why {
        bstd::fs::HomeWhy::NotAbsolute => "path is not absolute",
        bstd::fs::HomeWhy::Dotted => "path contains invalid segments",
        bstd::fs::HomeWhy::Open(_) => "could not open filesystem driver",
        bstd::fs::HomeWhy::Fs(_) => "filesystem operation refused",
        bstd::fs::HomeWhy::NotPrivate { .. } => "directory is not private to this user",
        bstd::fs::HomeWhy::NoSecondTree => "world has no second filesystem tree",
    }
}

/// Splits an absolute host path into its root anchor (`"/"` on Unix, `"C:\\"` on Windows) and its
/// slash-separated relative remainder beneath that root.
fn split_abs_root<'a>(abs: &'a str, buf: &'a mut [u8; 4096]) -> Option<(&'a str, &'a str)> {
    if let Some(rest) = abs.strip_prefix('/') {
        let trimmed = rest.trim_matches('/');
        return Some(("/", trimmed));
    }
    let bytes = abs.as_bytes();
    if matches!(bytes, [drive, b':', b'\\' | b'/', ..] if drive.is_ascii_alphabetic()) {
        let (root, tail) = abs.split_at(3);
        let rest = tail.trim_matches(['/', '\\']);
        if !rest.contains('\\') {
            return Some((root, rest));
        }
        let dst_slice = buf.get_mut(..rest.len())?;
        for (dst, &b) in dst_slice.iter_mut().zip(rest.as_bytes()) {
            *dst = if b == b'\\' { b'/' } else { b };
        }
        let norm = match core::str::from_utf8(dst_slice) {
            Ok(s) => s,
            Err(err) => {
                bstd::error::ignored(err, RecordIgnore::NormUtf8);
                return None;
            }
        };
        return Some((root, norm));
    }
    None
}

/// Opens one reusable filesystem-root [`Dir<ReadWrite>`] capability through the command's existing
/// `fs` anchored at `anchor` (e.g. `work` or `home`). Callers derive subdirectories via
/// [`subdir_for_abs`] without ever creating nested `bstd::io::Io` / `io_uring` instances (Rule 75).
pub fn open_fs_root(cx: &Cx, fs: &bstd::fs::Fs, anchor: &str) -> Result<Dir<ReadWrite>, bstd::fs::HomeError> {
    let mut norm_buf = [0u8; 4096];
    let Some((root_prefix, rel)) = split_abs_root(anchor, &mut norm_buf) else {
        return Err(bstd::fs::HomeError {
            home: anchor.into(),
            why: bstd::fs::HomeWhy::NotAbsolute,
        });
    };
    let rel_str = if rel.is_empty() { "tmp" } else { rel };
    let rel_path = match BPath::new(rel_str) {
        Ok(p) => p,
        Err(_) => {
            return Err(bstd::fs::HomeError {
                home: anchor.into(),
                why: bstd::fs::HomeWhy::Dotted,
            });
        }
    };
    let dir = fs.home(cx, root_prefix, &rel_path)?;
    match dir.world().need_fs() {
        Ok(root_fs) => Ok(root_fs.root()),
        Err(_) => Err(bstd::fs::HomeError {
            home: anchor.into(),
            why: bstd::fs::HomeWhy::NoSecondTree,
        }),
    }
}

/// Opens one reusable filesystem-root [`Dir<ReadWrite>`] capability directly from a program entry's
/// [`bstd::io::Io`] handle without creating any nested `Io` / `io_uring` ring (Rule 75).
pub fn open_fs_root_from_io(cx: &Cx, io: &bstd::io::Io, anchor: &str) -> Result<Dir<ReadWrite>, bstd::fs::HomeError> {
    let fs = match io.need_fs() {
        Ok(fs) => fs,
        Err(err) => {
            bstd::error::ignored(err, RecordIgnore::FsUnavailable);
            return Err(bstd::fs::HomeError {
                home: anchor.into(),
                why: bstd::fs::HomeWhy::NoSecondTree,
            });
        }
    };
    open_fs_root(cx, &fs, anchor)
}

/// Narrows a filesystem-root [`Dir<ReadWrite>`] capability to the absolute host path `abs`
/// without creating a new `Io` driver or `io_uring` ring.
pub fn subdir_for_abs(fs_root: &Dir<ReadWrite>, abs: &str) -> Result<Dir<ReadWrite>, bstd::fs::HomeError> {
    use blaze_own::Share as _;
    let mut norm_buf = [0u8; 4096];
    let Some((_root_prefix, rel)) = split_abs_root(abs, &mut norm_buf) else {
        return Err(bstd::fs::HomeError {
            home: abs.into(),
            why: bstd::fs::HomeWhy::NotAbsolute,
        });
    };
    if rel.is_empty() {
        return Ok(fs_root.share());
    }
    let rel_path = match BPath::new(rel) {
        Ok(p) => p,
        Err(_) => {
            return Err(bstd::fs::HomeError {
                home: abs.into(),
                why: bstd::fs::HomeWhy::Dotted,
            });
        }
    };
    Ok(fs_root.subdir(&rel_path))
}

/// Test-only helper: opens a standalone native world over `store`. Production code MUST reuse the
/// caller's existing `bstd::io::Io` / `Dir<ReadWrite>` capability instead (Rule 75; nested
/// `Io::native` calls exhaust Linux `RLIMIT_MEMLOCK` with `io_uring_setup ENOMEM`).
#[cfg(test)]
pub(crate) fn native_world(store: &Path) -> Result<(bstd::io::Io, Dir<ReadWrite>), FilesError> {
    use bstd::args::ArgList;
    use bstd::env::Vars;
    use bstd::io::{Io, Limits, NativeWorld};
    let io = Io::native(NativeWorld {
        root: store,
        threads: 1,
        env: Vars::given(Default::default()),
        args: ArgList::given(Default::default()),
        host_name: Default::default(),
        seed: Some(0),
        above: 0,
        limits: Limits::USUAL,
    })
    .map_err(FilesError::World)?;
    let root = io.need_fs().map_err(|_| FilesError::NoTree)?.root();
    Ok((io, root))
}

/// Test-only helper: opens a standalone native filesystem root (`"/"` on Unix, drive root on
/// Windows) for tests that exercise production functions accepting `fs_root: &Dir<ReadWrite>`.
#[cfg(test)]
pub(crate) fn native_fs_root_for_test(anchor: &Path) -> Result<(bstd::io::Io, Dir<ReadWrite>), FilesError> {
    let abs = anchor.to_str().unwrap_or("/");
    let mut norm_buf = [0u8; 4096];
    let root_prefix = match split_abs_root(abs, &mut norm_buf) {
        Some((prefix, _)) => prefix,
        None => "/",
    };
    native_world(Path::new(root_prefix))
}

/// What prevented a record operation from completing.
#[derive(Debug)]
pub enum RecordStop {
    Limit,
    Task(bstd::Stopped),
    Frame(blaze_mem::MemError),
    Reserve(std::collections::TryReserveError),
    Alloc(blaze_own::AllocFailure),
}

impl core::fmt::Display for RecordStop {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Limit => f.write_str("record size or offset outside the supported range"),
            Self::Task(error) => write!(f, "{error}"),
            Self::Frame(error) => write!(f, "{error}"),
            Self::Reserve(error) => write!(f, "{error}"),
            Self::Alloc(error) => write!(f, "{error}"),
        }
    }
}

/// A record file that could not be read or written, naming it.
#[derive(Debug)]
pub enum FilesError {
    /// The world over the store's folder could not be opened (the names examples' wrapper).
    World(OpenError),
    /// The world has no file tree to hold the records.
    NoTree,
    Effect(FsError),
    /// A record's name the effect layer refuses as a path.
    Name { name: RecordName, cause: bstd::path::PathError },
    /// `name` holds a whole record of other bytes than the put's (rule 21).
    OtherBytes { name: RecordName },
    /// The task or a resource limit stopped the operation.
    Stopped { name: RecordName, cause: RecordStop },
    /// Both the primary record repair operation and releasing its repair lock failed.
    RepairAndUnlock {
        op: blaze_own::Box<FilesError, blaze_own::SharedAlloc<'static>>,
        unlock: blaze_own::Box<FilesError, blaze_own::SharedAlloc<'static>>,
    },
}

impl core::fmt::Display for FilesError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            FilesError::World(error) => write!(f, "the records' folder: {error}"),
            FilesError::NoTree => f.write_str("the records' world has no file tree"),
            FilesError::Effect(error) => write!(f, "a record: {error}"),
            FilesError::Name { name, cause } => write!(f, "the record name {name} is no path under the store: {cause}"),
            FilesError::Stopped { name, cause } => write!(f, "the record {name}: {cause}"),
            FilesError::OtherBytes { name } => write!(f, "the record {name} holds other bytes than its put's (rule 21)"),
            FilesError::RepairAndUnlock { op, unlock } => {
                write!(f, "{op}; releasing repair lock also failed: {unlock}")
            }
        }
    }
}

/// Combines a locked record-repair outcome with the result of releasing its repair lock so an
/// unlock failure is never discarded when the repair itself also failed.
fn combine_repair_and_unlock(
    result: Result<(), FilesError>,
    unlocked: Result<(), FilesError>,
) -> Result<(), FilesError> {
    match (result, unlocked) {
        (Ok(()), Ok(())) => Ok(()),
        (Ok(()), Err(unlock)) => Err(unlock),
        (Err(op), Ok(())) => Err(op),
        (Err(op), Err(unlock)) => {
            let shared = blaze_own::SharedAlloc::global();
            Err(FilesError::RepairAndUnlock {
                op: blaze_own::Box::new_in(op, shared),
                unlock: blaze_own::Box::new_in(unlock, shared),
            })
        }
    }
}

/// A planted bug the crash simulation must catch (`record_tests.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordPlant {
    None,
    /// A read takes a file without checking its seal: a torn record is handed back.
    SealSkipped,
    /// A crate's results table is written in place under its own name, a part at a time (the
    /// name before the bytes are whole): a failure between two parts leaves a part there with
    /// no power lost ([`table`]).
    RenameFirst,
    /// A crate's results table is copied into the task's frame before it is published: a
    /// table longer than the frame is refused ([`table`]'s hundred-megabyte test).
    FramedPublish,
    /// `put_c_probe` blindly overwrites an existing valid record via `publish` instead of using
    /// atomic compare-and-publish (`publish_if_absent` + `OtherBytes` on conflict). Never taken
    /// except by the durable-state DST planted-bug control (rule 23).
    BlindOverwrite,
    /// `put_c_probe` repairs a corrupted/oversized record without acquiring the exclusive repair
    /// lock (`Effect::Lock`), allowing two concurrent repairers to silently overwrite each other.
    /// Never taken except by the concurrent-repair DST planted-bug control (rule 23).
    UnserializedRepair,
    /// `read_sealed_bounded` stops after a single `read_into` call instead of accumulating short
    /// positional reads until `cap` or EOF, causing a valid record under `Sim::short_reads` to be
    /// misclassified as corrupt and overwritten. Never taken except by the short-read DST control.
    SingleReadCProbe,
}

/// The folder store of records: each file the record's bytes then their [`SEAL`], published
/// whole (a reader sees all or none) and taken back only when the seal matches.
pub struct DirStore {
    files: OnDir,
    tally: Tally,
    plant: RecordPlant,
    /// How many results tables were found torn ([`table`]): a power cut's, read as absent.
    torn: core::sync::atomic::AtomicU64,
    /// How many results tables were hashed whole: once a boot each, not once a command.
    hashed: core::sync::atomic::AtomicU64,
    /// How many results tables another command replaced by a longer one under this
    /// command's read ([`Held::Replaced`]): read as absent, their calls run again.
    replaced: core::sync::atomic::AtomicU64,
}

impl DirStore {
    /// The expansion records, `proc-macro/records` beneath the store's folder `store`.
    pub fn expansions(cx: CxSpawn, boot: Option<blaze_core::Boot>, store: &Dir<ReadWrite>) -> DirStore {
        DirStore::within(cx, boot, store, bstd::path!("proc-macro/records"))
    }

    /// Expansion records under the absolute store folder `abs_store`, reusing the caller's
    /// existing `fs_root` capability without creating a nested `Io` / `io_uring` ring (Rule 75).
    pub fn expansions_under(fs_root: &Dir<ReadWrite>, abs_store: &str) -> Result<DirStore, bstd::fs::HomeError> {
        let dir = subdir_for_abs(fs_root, abs_store)?;
        let io = dir.world();
        let boot = match io.boot() {
            Ok(b) => Some(b),
            Err(err) => {
                bstd::error::ignored(err, RecordIgnore::BootIdUnavailable);
                None
            }
        };
        Ok(DirStore::expansions(io.spawner(), boot, &dir))
    }

    /// The spawn answers' records (`spawn_records::Recorded`), `build-script/records` beneath the
    /// store's folder `store`. A script run itself is kept by no store here: its only cache is
    /// the command's `Script` task record (D115).
    pub fn build_scripts(cx: CxSpawn, boot: Option<blaze_core::Boot>, store: &Dir<ReadWrite>) -> DirStore {
        DirStore::within(cx, boot, store, bstd::path!("build-script/records"))
    }

    /// Content-addressed compiler probe answer records (`<store>/probes/`, Rule 21): each record
    /// is written once, sealed, and keyed by the normalized `ProbeKey` covering probe source,
    /// target, toolchain digest, edition, and checker identity.
    pub fn probes(cx: CxSpawn, boot: Option<blaze_core::Boot>, store: &Dir<ReadWrite>) -> DirStore {
        DirStore::within(cx, boot, store, bstd::path!("probes"))
    }

    fn within(cx: CxSpawn, boot: Option<blaze_core::Boot>, store: &Dir<ReadWrite>, at: BPath) -> DirStore {
        DirStore::on(OnDir { cx, boot, dir: store.subdir(&at) }, RecordPlant::None)
    }

    /// The store over `files`; `plant` is [`RecordPlant::None`] but in the simulation.
    pub fn on(files: OnDir, plant: RecordPlant) -> DirStore {
        DirStore {
            files,
            tally: Tally::default(),
            plant,
            torn: core::sync::atomic::AtomicU64::new(0),
            hashed: core::sync::atomic::AtomicU64::new(0),
            replaced: core::sync::atomic::AtomicU64::new(0),
        }
    }

    /// How many results tables were replaced by a longer one under this store's read of them.
    pub fn replaced(&self) -> u64 {
        self.replaced.load(core::sync::atomic::Ordering::Relaxed)
    }

    /// How many results tables this store found torn, and how many it hashed whole.
    pub fn torn_and_hashed(&self) -> (u64, u64) {
        (self.torn.load(core::sync::atomic::Ordering::Relaxed), self.hashed.load(core::sync::atomic::Ordering::Relaxed))
    }

    fn name(kind: Kind, key: &ContentId) -> RecordName {
        let kind: &[u8] = match kind {
            Kind::List => b"list/",
            Kind::Answer => b"answer/",
        };
        Self::named(kind, key)
    }

    /// `<folder><64 hex of key>`: `folder` is one of the store's (at most eight bytes).
    fn named(kind: &[u8], key: &ContentId) -> RecordName {
        let mut name = RecordName::from_ascii(kind);
        let digits: [u8; 64] = blaze_hex::encode_array(&key.0);
        let at = usize::from(name.len);
        if at == 0 || at > 8 {
            return RecordName::INVALID;
        }
        let Some(dst) = name.bytes.get_mut(at..at + digits.len()) else { return RecordName::INVALID };
        dst.copy_from_slice(&digits);
        name.len += 64;
        name
    }
}

/// A record's file name, `list/<64 hex>`, `answer/<64 hex>`, or `c-probe/<64 hex>`, inline: no allocation a lookup.
#[derive(Clone, Copy, Debug)]
pub struct RecordName {
    bytes: [u8; 72],
    len: u8,
}

impl RecordName {
    fn read_capacity(&self, len: u64) -> Result<usize, FilesError> {
        let len = usize::try_from(len).map_err(|_| FilesError::Stopped { name: *self, cause: RecordStop::Limit })?;
        len.checked_add(1).ok_or(FilesError::Stopped { name: *self, cause: RecordStop::Limit })
    }

    fn offset(&self, at: usize) -> Result<u64, FilesError> {
        u64::try_from(at).map_err(|_| FilesError::Stopped { name: *self, cause: RecordStop::Limit })
    }

    fn sealed_len(&self, body: usize, limit: u64) -> Result<usize, FilesError> {
        let len = body.checked_add(SEAL_LEN).ok_or(FilesError::Stopped { name: *self, cause: RecordStop::Limit })?;
        if self.offset(len)? > limit {
            return Err(FilesError::Stopped { name: *self, cause: RecordStop::Limit });
        }
        Ok(len)
    }

    // The empty name is rejected by OnDir::path before any filesystem operation.
    const INVALID: Self = Self { bytes: [0; 72], len: 0 };

    fn from_ascii(raw: &[u8]) -> RecordName {
        let mut bytes = [0u8; 72];
        let Some(dst) = bytes.get_mut(..raw.len()) else { return Self::INVALID };
        let Ok(len) = u8::try_from(raw.len()) else { return Self::INVALID };
        dst.copy_from_slice(raw);
        RecordName { bytes, len }
    }

    pub fn as_str(&self) -> &str {
        match self.bytes.get(..usize::from(self.len)).map(core::str::from_utf8) {
            Some(Ok(name)) => name,
            Some(Err(_)) | None => "",
        }
    }
}

impl core::fmt::Display for RecordName {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl Store for DirStore {
    type Held = Vec<u8>;
    type Error = FilesError;

    fn get(&self, kind: Kind, key: &ContentId) -> Result<Option<Self::Held>, FilesError> {
        self.get_at(Self::name(kind, key))
    }

    fn put(&self, kind: Kind, key: ContentId, bytes: &[u8]) -> Result<(), FilesError> {
        self.put_at(Self::name(kind, &key), bytes)
    }

    fn bytes(held: &Self::Held) -> &[u8] {
        held
    }

    fn tally(&self) -> &Tally {
        &self.tally
    }
}

impl DirStore {
    /// Serialize competing cache fills for one spawn across commands. The name fits
    /// RecordName (7 prefix bytes + 64 hex digits) and is separate from the answer.
    /// Publication can take the repair lock inside this lock, never the reverse.
    #[cfg(feature = "runtime")]
    pub(crate) fn with_spawn_lock<T>(
        &self,
        key: &ContentId,
        fill: impl FnOnce() -> T,
    ) -> Result<(T, Result<(), FilesError>), FilesError> {
        let name = Self::named(b"spawns/", key);
        let guard = self.files.lock_exclusive(&name)?;
        let result = fill();
        let unlocked = self.files.cx(&name).and_then(|cx| guard.unlock(&cx).map_err(FilesError::Effect));
        Ok((result, unlocked))
    }

    /// A spawn's answer record (`spawn_records::Recorded`): `spawn/<64 hex of the request key>`.
    pub(crate) fn get_spawn(&self, key: &ContentId) -> Result<Option<Vec<u8>>, FilesError> {
        self.get_at(Self::named(b"spawn/", key))
    }

    /// Keeps a spawn's answer record, written once: other bytes under the key are refused.
    pub(crate) fn put_spawn(&self, key: &ContentId, bytes: &[u8]) -> Result<(), FilesError> {
        self.put_at(Self::named(b"spawn/", key), bytes)
    }

    /// A build script's `rustc` probe's answer record (blaze-build-script probe_check.rs
    /// `encode`): `probe/<64 hex of the question's key>`.
    pub(crate) fn get_probe(&self, key: &ContentId) -> Result<Option<Vec<u8>>, FilesError> {
        self.get_at(Self::named(b"probe/", key))
    }

    /// Keeps a probe's answer record, written once: other bytes under the key are refused
    /// (rule 21), equal bytes are no write.
    pub(crate) fn put_probe(&self, key: &ContentId, bytes: &[u8]) -> Result<(), FilesError> {
        self.put_at(Self::named(b"probe/", key), bytes)
    }

    /// A build script's C compiler probe's answer record (`c_tasks_probe::encode_answer`):
    /// `c-probe/<64 hex of the canonical ProbeKey>`, bounded at [`crate::probe_clang::MAX_RECORD_BYTES`]
    /// before allocating.
    #[cfg(feature = "runtime")]
    pub(crate) fn get_c_probe<'a>(&self, key: &ContentId, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, FilesError> {
        let single_read = self.plant == RecordPlant::SingleReadCProbe;
        let name = Self::named(b"c-probe/", key);
        // Read straight into the CProbeStore return type.
        let held = self.files.read_sealed_bounded(&name, crate::probe_clang::MAX_RECORD_BYTES, single_read, |len| {
            let mut bytes = GuardedVec::with_capacity_in(len, alloc);
            bytes.resize(len, 0);
            bytes
        })?;
        Ok(held.map(|(mut bytes, len)| {
            bytes.truncate(len);
            bytes
        }))
    }

    /// Keeps a C compiler probe's answer record using atomic compare-and-publish
    /// (`publish_if_absent` via `Effect::Link`):
    /// - Absent: atomically created once without racing any concurrent writer.
    /// - Present and valid: equal bytes succeed; different bytes fail with [`FilesError::OtherBytes`]
    ///   (rule 21) so nondeterministic answers are never silently overwritten.
    /// - Present and torn/corrupted/oversized (`> MAX_RECORD_BYTES`): rejected before allocating
    ///   and replaced atomically via `publish`, followed by bounded re-verification.
    #[cfg(feature = "runtime")]
    pub(crate) fn put_c_probe(&self, key: &ContentId, bytes: &[u8]) -> Result<(), FilesError> {
        let name = Self::named(b"c-probe/", key);
        name.sealed_len(bytes.len(), crate::probe_clang::MAX_RECORD_BYTES)?;
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Other).map_err(|cause| FilesError::Stopped { name, cause: RecordStop::Frame(cause) })?;
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut whole = with alloc = alloc { sealed_probe(bytes) };
        if self.plant == RecordPlant::BlindOverwrite {
            return self.files.publish(&name, whole.as_slice());
        }
        if self.files.publish_if_absent(&name, whole.as_slice())? {
            return Ok(());
        }
        let single_read = self.plant == RecordPlant::SingleReadCProbe;
        // Reuse the attempted publication as read storage. A repair builds a fresh seal.
        let held = self.files.read_sealed_bounded(&name, crate::probe_clang::MAX_RECORD_BYTES, single_read, |len| {
            whole.resize(len, 0);
            whole
        })?;
        if let Some((held, len)) = held {
            return if held.as_slice().get(..len) == Some(bytes) { Ok(()) } else { Err(FilesError::OtherBytes { name }) };
        }
        with alloc = alloc { self.repair_c_probe_after_invalid(&name, bytes) }
    }

    /// Repair path taken after `publish_if_absent` saw an existing entry and the initial bounded
    /// read found it invalid (torn/corrupted/oversized): acquires `c-probe/.repair.lock`, re-checks
    /// under the lock so a concurrent valid repair is never overwritten, and atomically publishes.
    #[cfg(feature = "runtime")]
    fn repair_c_probe_after_invalid(&self, name: &RecordName, bytes: &[u8]) -> Result<(), FilesError> using alloc: Alloc<'_> {
        let whole = sealed_probe(bytes);
        let lock_name = RecordName::from_ascii(b"c-probe/.repair.lock");
        if self.plant == RecordPlant::UnserializedRepair {
            return self.files.publish(name, whole.as_slice());
        }
        self.files.repair_sealed(
            lock_name, name, bytes, whole.as_slice(),
            Some(crate::probe_clang::MAX_RECORD_BYTES), self.plant == RecordPlant::SingleReadCProbe,
        )
    }

    /// The record at `name`, its seal checked: `None` when absent or torn.
    fn get_at(&self, name: RecordName) -> Result<Option<Vec<u8>>, FilesError> {
        let mut bytes = match self.files.read(&name, MAX_RECORD)? {
            Held::Oversized => return Err(FilesError::Stopped { name, cause: RecordStop::Limit }),
            Held::Absent => return Ok(None),
            Held::Whole(bytes) | Held::Split(bytes) => bytes,
            // A record of this store is written once and never by other bytes (`put`), so a
            // longer file under its name is not a record of it: refused by name.
            Held::Replaced => return Err(FilesError::OtherBytes { name }),
        };
        // A torn file (any prefix of a publish, or zeros where a sector was lost) is a miss.
        let Some(body_len) = bytes.len().checked_sub(SEAL_LEN) else { return Ok(None) };
        if self.plant != RecordPlant::SealSkipped && unseal_record(&bytes).is_none() {
            return Ok(None);
        }
        bytes.truncate(body_len);
        Ok(Some(bytes))
    }

    /// `bytes` published at `name` with its seal, written once: a whole record of other bytes
    /// there is refused naming it (rule 21).
    fn put_at(&self, name: RecordName, bytes: &[u8]) -> Result<(), FilesError> {
        if let Some(held) = self.get_at(name)? {
            return if held == bytes { Ok(()) } else { Err(FilesError::OtherBytes { name }) };
        }
        let len = name.sealed_len(bytes.len(), MAX_RECORD)?;
        let alloc = Alloc::global();
        let mut whole = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        with alloc = alloc {
            whole.0.try_reserve_exact(len).map_err(|cause| FilesError::Stopped { name, cause: RecordStop::Alloc(cause) })?;
            whole.0.extend_from_slice(bytes);
            whole.0.extend_from_slice(&ContentId::of(SEAL, bytes).0);
        }
        if self.files.publish_if_absent(&name, &whole.0)? {
            return Ok(());
        }
        // Another writer may have won after the initial miss. Serialize repairs and
        // compare again through the lock before replacing a torn record.
        let lock = RecordName::from_ascii(b".record-repair.lock");
        with alloc = alloc {
            self.files.repair_sealed(lock, &name, bytes, &whole.0, None, false)
        }
    }
}

fn kind_byte(kind: ProcKind) -> u8 {
    match kind {
        ProcKind::FnLike => 0,
        ProcKind::Attr => 1,
        ProcKind::Derive => 2,
    }
}

// The pinned bridge and expansion records share blaze-expand's token tags.
pub(crate) fn delim_byte(value: Delim) -> u8 {
    value.byte()
}

pub(crate) fn delim_of(tag: u8) -> Option<Delim> {
    Delim::from_byte(tag)
}

pub(crate) fn spacing_byte(value: Spacing) -> u8 {
    value.byte()
}

pub(crate) fn spacing_of(tag: u8) -> Option<Spacing> {
    Spacing::from_byte(tag)
}

pub(crate) fn level_byte(value: ProcLevel) -> u8 {
    value.byte()
}

pub(crate) fn level_of(tag: u8) -> Option<ProcLevel> {
    ProcLevel::from_byte(tag)
}

pub(crate) fn lit_bytes(kind: LitKind) -> [u8; 2] {
    match kind {
        LitKind::Byte => [0, 0],
        LitKind::Char => [1, 0],
        LitKind::Integer => [2, 0],
        LitKind::Float => [3, 0],
        LitKind::Str => [4, 0],
        LitKind::StrRaw(n) => [5, n],
        LitKind::ByteStr => [6, 0],
        LitKind::ByteStrRaw(n) => [7, n],
        LitKind::CStr => [8, 0],
        LitKind::CStrRaw(n) => [9, n],
        LitKind::Err => [10, 0],
        LitKind::DocStrRaw(n) => [11, n],
    }
}

pub(crate) fn lit_of(tag: u8, n: u8) -> Option<LitKind> {
    let kind = match tag {
        0 => LitKind::Byte,
        1 => LitKind::Char,
        2 => LitKind::Integer,
        3 => LitKind::Float,
        4 => LitKind::Str,
        5 => LitKind::StrRaw(n),
        6 => LitKind::ByteStr,
        7 => LitKind::ByteStrRaw(n),
        8 => LitKind::CStr,
        9 => LitKind::CStrRaw(n),
        10 => LitKind::Err,
        11 => LitKind::DocStrRaw(n),
        _ => return None,
    };
    if lit_bytes(kind) != [tag, n] {
        return None;
    }
    Some(kind)
}

/// A token's kind in eight bytes: tag, then its fields.
fn token_bytes(kind: TokenKind) -> [u8; 8] {
    match kind {
        TokenKind::Ident { raw, spacing } => [0, u8::from(raw == Raw::Yes), spacing_byte(spacing), 0, 0, 0, 0, 0],
        TokenKind::Punct { char, spacing } => {
            let [a, b, c, d] = u32::from(char).to_le_bytes();
            [1, spacing_byte(spacing), 0, 0, a, b, c, d]
        }
        TokenKind::Literal { kind, suffix_len, spacing } => {
            let [tag, hashes] = lit_bytes(kind);
            let [a, b, c, d] = suffix_len.to_le_bytes();
            [2, spacing_byte(spacing), tag, hashes, a, b, c, d]
        }
        TokenKind::Open(delim) => [3, delim_byte(delim), 0, 0, 0, 0, 0, 0],
        TokenKind::Close(delim) => [4, delim_byte(delim), 0, 0, 0, 0, 0, 0],
    }
}

fn token_of(bytes: [u8; 8]) -> Option<TokenKind> {
    let [tag, first, second, third, a, b, c, d] = bytes;
    let word = u32::from_le_bytes([a, b, c, d]);
    let kind = match tag {
        0 => TokenKind::Ident { raw: if first == 1 { Raw::Yes } else { Raw::No }, spacing: spacing_of(second)? },
        1 => TokenKind::Punct { char: char::from_u32(word)?, spacing: spacing_of(first)? },
        2 => TokenKind::Literal { kind: lit_of(second, third)?, suffix_len: word, spacing: spacing_of(first)? },
        3 => TokenKind::Open(delim_of(first)?),
        4 => TokenKind::Close(delim_of(first)?),
        _ => return None,
    };
    if token_bytes(kind) != bytes {
        return None;
    }
    Some(kind)
}

/// The tokens of `stream` as the macro sees them: kind, spacing and text, each piece handed to
/// `out` in order (a record's buffer, or the key's hasher, which then holds no copy).
fn stream_pieces(stream: &TokenStream<'_>, mut out: impl FnMut(&[u8])) {
    // TokenStream::check_growth limits both tables to 64 MiB, so the
    // stream count and every text length fit the record's u32 words.
    out(&u32::try_from(stream.len()).unwrap_or(u32::MAX).to_le_bytes());
    for token in stream.tokens() {
        out(&token_bytes(token.kind));
        let text = stream.text_of(token);
        out(&token.text.len.to_le_bytes());
        out(text.as_bytes());
    }
}

/// The version of what the host gives a macro (the bridge server, the sandbox's answers, the
/// streams a call passes): in every expansion's base key, so a change to it never reads an
/// answer an older host made. 2: an attribute without arguments is given an empty stream (1
/// gave none, and every such macro's client panicked reading it). 3: native bridge preserves
/// token spans / `TokenOrigin` hygiene and empty attribute streams. 4: native bridge remaps host
/// `CARGO_MANIFEST_DIR` back to virtual mount root in emitted string literals (D60/D96). 5: native
/// bridge materializes all safe relative files of `Files::Listed` into `$CARGO_MANIFEST_DIR`, not
/// only `Cargo.toml`. 6: native bridge preserves non-invisible root subtree delimiters
/// (`Paren`/`Brace`/`Bracket`) in `FlatTree` replies (e.g. `paste::paste! {{ ... }}`). 7:
/// `Span::file` of `call_site` / `mixed_site` answered for a written call; the key holds where
/// each token and the call's path were written. 8: doc comments carry provenance
/// (`LitKind::DocStrRaw`) and arrive as cooked `LitKind::Str` literals.
/// 9: track working directory and environment enumeration and invalidate answers
/// produced under the earlier bridge semantics.
/// 10: NFC-normalize bridge identifiers, preserve empty span endpoints and join hygiene,
/// refuse forced keywords, and require canonical stored token bytes.
/// 12: invalidate runs admitted before the group, issued-handle, frame and mount checks.
pub const HOST_VERSION: u32 = 12;

/// The base of `call`'s record: computed from text, before the run.
pub fn base_key(module_wasm_sha256: &str, export: &Exported, edition: Edition, call: &ProcCall<'_>) -> ContentId {
    base_key_under(HOST_VERSION, module_wasm_sha256, export, edition, call)
}

/// [`base_key`] as the host of `host_version` computes it: an answer kept by another host
/// version is under another key, so it is never read.
pub(crate) fn base_key_under(host_version: u32, module_wasm_sha256: &str, export: &Exported, edition: Edition, call: &ProcCall<'_>) -> ContentId {
    // Streamed into the hasher, never gathered: the digest of the same bytes in the same
    // order (BLAKE3 hashes the concatenation), so the keys are those a buffer gave, and a
    // lookup allocates nothing for its key.
    let name_len = u32::try_from(export.name.len());
    let mut hasher = Hasher::new(if name_len.is_ok() { "blaze proc-macro expansion 1" } else { "blaze proc-macro expansion wide name" });
    hasher.update(&host_version.to_le_bytes()).update(b"module ").update(module_wasm_sha256.as_bytes());
    hasher.update(&export.index.to_le_bytes()).update(&[kind_byte(export.kind)]);
    match name_len {
        Ok(len) => hasher.update(&len.to_le_bytes()),
        Err(_) => hasher.update(&crate::wire_len(export.name.len()).to_le_bytes()),
    };
    hasher.update(export.name.as_bytes());
    hasher.update(&[kind_byte(call.kind), edition.byte()]);
    stream_pieces(call.input, |piece| {
        hasher.update(piece);
    });
    match call.attr_args {
        Some(attr) => {
            hasher.update(&[1]);
            stream_pieces(attr, |piece| {
                hasher.update(piece);
            });
        }
        None => {
            hasher.update(&[0]);
        }
    }
    // Where each token and the call's path were written: what `Span::file` answers or
    // refuses (server.rs `file_of`), so an input of the answer the text above does not name.
    // The same item text from a written call and from a `macro_rules!`-made one (`$i:item`
    // under a made `#[derive]`) is two keys.
    hasher.update(&[match call.call_path {
        CallPath::Written => 0,
        CallPath::Made => 1,
    }]);
    written_pieces(call.input, |piece| {
        hasher.update(piece);
    });
    if let Some(attr) = call.attr_args {
        written_pieces(attr, |piece| {
            hasher.update(piece);
        });
    }
    hasher.finish()
}

/// `stream`'s tokens' written flags (a root context: no expansion made the token), eight to
/// a byte, after the count.
fn written_pieces(stream: &TokenStream<'_>, mut out: impl FnMut(&[u8])) {
    out(&u32::try_from(stream.len()).unwrap_or(u32::MAX).to_le_bytes());
    let mut byte = 0u8;
    for (at, token) in stream.tokens().iter().enumerate() {
        byte |= u8::from(token.ctx.root_edition().is_some()) << (at % 8);
        if at % 8 == 7 {
            out(&[byte]);
            byte = 0;
        }
    }
    if stream.len() % 8 != 0 {
        out(&[byte]);
    }
}

/// An origin's canonical bytes: its tag, then its value (little-endian).
fn origin_piece(origin: TokenOrigin) -> [u8; 5] {
    let (tag, value) = match origin {
        TokenOrigin::Input(at) => (0u8, at),
        TokenOrigin::AttrArgs(at) => (1, at),
        TokenOrigin::Def(at) => (2, at),
        TokenOrigin::Params(at) => (3, at),
        TokenOrigin::Made(Transparency::Transparent) => (4, 0),
        TokenOrigin::Made(Transparency::SemiOpaque) => (4, 1),
        TokenOrigin::Made(Transparency::Opaque) => (4, 2),
    };
    let [a, b, c, d] = value.to_le_bytes();
    [tag, a, b, c, d]
}

fn origin_of(tag: u8, value: u32) -> Option<TokenOrigin> {
    Some(match (tag, value) {
        (0, at) => TokenOrigin::Input(at),
        (1, at) => TokenOrigin::AttrArgs(at),
        (2, at) => TokenOrigin::Def(at),
        (3, at) => TokenOrigin::Params(at),
        (4, 0) => TokenOrigin::Made(Transparency::Transparent),
        (4, 1) => TokenOrigin::Made(Transparency::SemiOpaque),
        (4, 2) => TokenOrigin::Made(Transparency::Opaque),
        _ => return None,
    })
}

/// `produced` without its reads, in canonical bytes: the tokens with their origins, the
/// diagnostics and their text. What a crate's results table keeps a call's answer as
/// ([`table`]); the reads are the row's read list.
#[cfg(test)]
fn answer_into(out: &mut Vec<u8>, produced: &Produced<'_>) {
    answer_pieces(produced, |piece| out.extend_from_slice(piece));
}

/// The canonical answer bytes, each piece handed to `out` in order: what a buffer is filled from,
/// and what [`answer_len`] measures, so an answer is written into ONE buffer of its own length
/// (two passes: measure, then write), never into one grown a push at a time.
fn answer_pieces(produced: &Produced<'_>, mut out: impl FnMut(&[u8])) {
    stream_pieces(&produced.tokens, &mut out);
    for origin in produced.origins.iter() {
        out(&origin_piece(*origin));
    }
    // row_lengths rejects counts beyond MAX_DIAGNOSTICS and MAX_MESSAGES before writing.
    out(&u32::try_from(produced.diagnostics.len()).unwrap_or(u32::MAX).to_le_bytes());
    for diagnostic in produced.diagnostics.iter() {
        match *diagnostic {
            ProcDiagnostic::Emitted { level, message, at } => {
                out(&[0, level_byte(level)]);
                out(&message.at.to_le_bytes());
                out(&message.len.to_le_bytes());
                match at {
                    Some(origin) => {
                        out(&[1]);
                        out(&origin_piece(origin));
                    }
                    None => out(&[0]),
                }
            }
            ProcDiagnostic::Panicked { message } => {
                out(&[1]);
                out(&message.at.to_le_bytes());
                out(&message.len.to_le_bytes());
            }
        }
    }
    out(&u32::try_from(produced.text.len()).unwrap_or(u32::MAX).to_le_bytes());
    out(produced.text.as_slice());
}

/// Measure before writing. Overflow saturates above MAX_RECORD and is rejected by row_lengths.
fn answer_len(produced: &Produced<'_>) -> usize {
    let mut len = 0usize;
    answer_pieces(produced, |piece| len = len.saturating_add(piece.len()));
    len
}

/// Why a record's bytes are not one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Corrupt {
    Shape(&'static str),
    #[cfg(feature = "runtime")]
    Field { what: &'static str, cause: blaze_format::cursor::Error },
    Utf8 { what: &'static str, cause: core::str::Utf8Error },
    Stream(blaze_expand::StreamError),
    Atoms(blaze_expand::atoms::AtomsError),
    Allocation(blaze_own::AllocFailure),
}

impl core::fmt::Display for Corrupt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Shape(what) => f.write_str(what),
            #[cfg(feature = "runtime")]
            Self::Field { what, cause } => write!(f, "{what} {cause}"),
            Self::Utf8 { what, cause } => write!(f, "{what}: {cause}"),
            Self::Stream(error) => write!(f, "{error}"),
            Self::Atoms(error) => write!(f, "{error}"),
            Self::Allocation(error) => write!(f, "{error}"),
        }
    }
}

impl Corrupt {
    fn for_row(self, base: ContentId) -> RecordError {
        if let Self::Allocation(cause) = self {
            return RecordError::NoRoom { base, cause };
        }
        RecordError::Corrupt { base, what: self }
    }

    fn index(self, value: u32) -> Result<usize, Self> {
        usize::try_from(value).map_err(|_| self)
    }
}

struct Cursor<'b> {
    bytes: &'b [u8],
}

impl<'b> Cursor<'b> {
    #[cfg(feature = "runtime")]
    fn read<T>(
        &mut self,
        what: &'static str,
        f: impl FnOnce(&mut blaze_format::cursor::Reader<'b>) -> Result<T, blaze_format::cursor::Error>,
    ) -> Result<T, Corrupt> {
        let mut reader = blaze_format::cursor::Reader::new(self.bytes);
        let value = f(&mut reader).map_err(|cause| Corrupt::Field { what, cause })?;
        self.bytes = reader.remaining();
        Ok(value)
    }

    fn take(&mut self, n: usize, what: &'static str) -> Result<&'b [u8], Corrupt> {
        #[cfg(feature = "runtime")]
        {
            self.read(what, |r| r.take(n))
        }
        #[cfg(not(feature = "runtime"))]
        {
            if n > self.bytes.len() {
                return Err(Corrupt::Shape(what));
            }
            let (head, rest) = self.bytes.split_at(n);
            self.bytes = rest;
            Ok(head)
        }
    }

    fn array<const N: usize>(&mut self, what: &'static str) -> Result<&'b [u8; N], Corrupt> {
        #[cfg(feature = "runtime")]
        {
            self.read(what, |r| r.array::<N>())
        }
        #[cfg(not(feature = "runtime"))]
        {
            if self.bytes.len() < N {
                return Err(Corrupt::Shape(what));
            }
            let (head, rest) = self.bytes.split_at(N);
            let head: &'b [u8; N] = head.try_into().map_err(|_| Corrupt::Shape(what))?;
            self.bytes = rest;
            Ok(head)
        }
    }

    fn u8(&mut self, what: &'static str) -> Result<u8, Corrupt> {
        #[cfg(feature = "runtime")]
        {
            self.read(what, |r| r.u8())
        }
        #[cfg(not(feature = "runtime"))]
        {
            let (&byte, rest) = self.bytes.split_first().ok_or(Corrupt::Shape(what))?;
            self.bytes = rest;
            Ok(byte)
        }
    }

    fn u32(&mut self, what: &'static str) -> Result<u32, Corrupt> {
        #[cfg(feature = "runtime")]
        {
            self.read(what, |r| r.u32())
        }
        #[cfg(not(feature = "runtime"))]
        {
            self.array::<4>(what).map(|bytes| u32::from_le_bytes(*bytes))
        }
    }

    fn bytes_u32(&mut self, what: &'static str) -> Result<&'b [u8], Corrupt> {
        #[cfg(feature = "runtime")]
        {
            self.read(what, |r| r.bytes_u32())
        }
        #[cfg(not(feature = "runtime"))]
        {
            let len = Corrupt::Shape(what).index(self.u32(what)?)?;
            self.take(len, what)
        }
    }

    fn str(&mut self, what: &'static str) -> Result<&'b str, Corrupt> {
        core::str::from_utf8(self.bytes_u32(what)?).map_err(|cause| Corrupt::Utf8 { what, cause })
    }

    /// Even empty token text needs a kind, length and origin (8 + 4 + 5).
    /// Leave both tail counts intact before allocating or interning any token.
    fn loose_count(&mut self) -> Result<u32, Corrupt> {
        let count = self.u32("the token count")?;
        let room = self.bytes.len().checked_sub(8).ok_or(Corrupt::Shape("the answer tail"))?;
        if crate::wide(count) > room / 17 {
            return Err(Corrupt::Shape("the token count"));
        }
        Ok(count)
    }

    fn origin(&mut self) -> Result<TokenOrigin, Corrupt> {
        let tag = self.u8("an origin")?;
        let value = self.u32("an origin")?;
        origin_of(tag, value).ok_or(Corrupt::Shape("an origin's tag"))
    }

    /// A read's answer as the note holds it.
    fn answer(&mut self) -> Result<ReadAnswer, Corrupt> {
        Ok(match self.u8("a read's answer")? {
            0 => ReadAnswer::Absent,
            1 => ReadAnswer::Digest(ContentId(*self.array::<32>("a read's digest")?)),
            _ => return Err(Corrupt::Shape("a read's answer tag")),
        })
    }
}

/// Fill blaze-expand's own output buffers directly for live, loose and dense answers.
pub(crate) fn new_produced<'a>(tokens: TokenStream<'a>, reads: Reads<'a>) -> Produced<'a> using alloc: Alloc<'a> {
    Produced {
        tokens,
        reads,
        origins: blaze_expand::GuardedVec::empty(),
        diagnostics: blaze_expand::GuardedVec::empty(),
        text: blaze_expand::GuardedVec::empty(),
    }
}

/// The [`Produced`] whose answer ([`answer_pieces`]'s bytes) is all `c` still holds, with the
/// reads `reads`, in `alloc`.
fn answer_of<'a>(mut c: Cursor<'_>, reads: Reads<'a>, edition: Edition, alloc: Alloc<'a>) -> Result<Produced<'a>, Corrupt> {
    let ctx = Ctx::root(edition);
    let mut tokens = TokenStream::new_in(alloc);
    let count = c.loose_count()?;
    for _ in 0..count {
        let &kind = c.array::<8>("a token")?;
        let kind = token_of(kind).ok_or(Corrupt::Shape("a token's kind"))?;
        let text = c.str("a token's text")?;
        tokens.push(kind, text, ctx).map_err(Corrupt::Stream)?;
    }
    let mut out = with alloc = alloc { new_produced(tokens, reads) };
    for _ in 0..count {
        out.origins.push(c.origin()?);
    }
    tail_of(c, &mut out)?;
    Ok(out)
}

/// An answer's diagnostics and their text: what `c` holds after the tokens and their origins,
/// in the loose form ([`answer_pieces`]) and in a table's dense one alike.
fn tail_of(mut c: Cursor<'_>, out: &mut Produced<'_>) -> Result<(), Corrupt> {
    let count = Corrupt::Shape("the diagnostic count").index(c.u32("the diagnostic count")?)?;
    if count > MAX_DIAGNOSTICS || count > c.bytes.len() / 9 {
        return Err(Corrupt::Shape("the diagnostic count"));
    }
    for _ in 0..count {
        let diagnostic = match c.u8("a diagnostic")? {
            0 => {
                let level = level_of(c.u8("a level")?).ok_or(Corrupt::Shape("a level"))?;
                let message = Text { at: c.u32("a message")?, len: c.u32("a message")? };
                let at = match c.u8("a diagnostic's place")? {
                    0 => None,
                    1 => Some(c.origin()?),
                    _ => return Err(Corrupt::Shape("a diagnostic's place tag")),
                };
                ProcDiagnostic::Emitted { level, message, at }
            }
            1 => ProcDiagnostic::Panicked { message: Text { at: c.u32("a message")?, len: c.u32("a message")? } },
            _ => return Err(Corrupt::Shape("a diagnostic's tag")),
        };
        out.diagnostics.push(diagnostic);
    }
    let text = c.bytes_u32("the text")?;
    if text.len() > MAX_MESSAGES {
        return Err(Corrupt::Shape("diagnostic text too large"));
    }
    if !c.bytes.is_empty() {
        return Err(Corrupt::Shape("bytes after the record's end"));
    }
    let messages = core::str::from_utf8(text).map_err(|cause| Corrupt::Utf8 { what: "diagnostic text", cause })?;
    for diagnostic in out.diagnostics.iter() {
        let message = match *diagnostic {
            ProcDiagnostic::Emitted { message, .. } | ProcDiagnostic::Panicked { message } => message,
        };
        let end = message.at.checked_add(message.len).ok_or(Corrupt::Shape("diagnostic range overflow"))?;
        let start = Corrupt::Shape("diagnostic range overflow").index(message.at)?;
        let end = Corrupt::Shape("diagnostic range overflow").index(end)?;
        messages.get(start..end).ok_or(Corrupt::Shape("diagnostic range outside text"))?;
    }
    out.text.extend_from_slice(text);
    Ok(())
}

#[cfg(feature = "runtime")]
fn sealed_probe<'a>(body: &[u8]) -> GuardedVec<'a, u8> using alloc: Alloc<'a> {
    // put_c_probe bounds the body by MAX_RECORD_BYTES minus the seal before either write path.
    let mut whole = GuardedVec::with_capacity(body.len() + SEAL_LEN + 1);
    whole.extend_from_slice(body);
    whole.extend_from_slice(&ContentId::of(SEAL, body).0);
    whole
}

/// Why a record could not be read or kept.
#[derive(Debug)]
pub enum RecordError {
    /// The row of `base` in its crate's table is not this layout's answer.
    Corrupt { base: ContentId, what: Corrupt },
    /// The run's read `read` (its index) had an answer a read list does not hold.
    Unkeepable { base: ContentId, read: usize },
    /// Another answer is kept under `base` for the same reads with the same digests: the run
    /// read or depended on something its key and list do not name (rule 21).
    TwoAnswers { base: ContentId },
    /// A crate's results table, or the file vouching for it, could not be read or written.
    Files(FilesError),
    /// The results table of the crate named `krate` is whole by its seal and is no table of
    /// this layout: `what` in it is wrong.
    Table { krate: ContentId, what: Corrupt },
    /// The results of the crate named `krate` have `count` of `what` (rows, read lists, the
    /// bytes of one answer or of one read list): more than the table's 32-bit word for it
    /// holds. The table's own places are 64-bit.
    TooLarge { krate: ContentId, what: &'static str, count: usize },
    /// Allocation failed for a results row or for scratch space while grouping crate results.
    /// `base` identifies the expansion for a row and the crate for scratch space.
    NoRoom { base: ContentId, cause: blaze_own::AllocFailure },
}

impl core::fmt::Display for RecordError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RecordError::Corrupt { base, what } => write!(f, "the expansion record of base {base:x}: {what}"),
            RecordError::Unkeepable { base, read } => {
                write!(f, "the expansion of base {base:x}: its read {read} has an answer that is neither absent nor a digest")
            }
            RecordError::TwoAnswers { base } => write!(
                f,
                "the expansion of base {base:x}: another answer is kept under the same reads and digests; the run read something its key does not name (rule 21)"
            ),
            RecordError::Files(error) => write!(f, "a crate's proc-macro results table: {error}"),
            RecordError::Table { krate, what } => write!(f, "the proc-macro results table of crate {krate:x} (crate/{krate:x}): {what}"),
            RecordError::TooLarge { krate, what, count } => {
                write!(f, "the proc-macro results of crate {krate:x}: {count} {what}, more than the table's 32-bit word for it holds; not kept")
            }
            RecordError::NoRoom { base, cause } => {
                write!(f, "proc-macro results for {base:x} could not allocate row or scratch storage: {cause}")
            }
        }
    }
}

impl core::error::Error for RecordError {}

#[path = "table.rs"]
pub mod table;

#[cfg(test)]
#[path = "record_tests.rs"]
mod tests;
