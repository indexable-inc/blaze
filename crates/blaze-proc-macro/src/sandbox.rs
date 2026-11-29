//! The macro's view of the world: WASI preview 1 answered with no ambient authority.
//!
//! - The clock reads 0 and randomness is zeros: an expansion is a function of its inputs.
//! - There are no arguments, no environment list and no network. A variable is read one at a
//!   time through the shim's `getenv`, from the calling crate's variables the caller gave
//!   ([`PackageEnv`]: set, unset, or unknown), and each answered read is recorded; a read of an
//!   unknown one stops the run, naming it ([`EnvRefused`], package_env.rs).
//! - Files are served at the package's mount row, [`Files::seen`] (decision D96): a fetched
//!   package's own files at [`PACKAGE`], nothing above it; a workspace member's workspace at
//!   `/workspace`, the member at its dir in it (no machine path reaches a key or an output).
//!   `CARGO_MANIFEST_DIR` and `CARGO_MANIFEST_PATH` are derived from that row and nothing else
//!   (`seen_env`), and the macro runs in it. Each path opened or looked at is recorded by its
//!   path from the served tree's root with the digest of what was found. A path that leaves the
//!   tree (by `..` or a link) stops the run with [`ProcLimit::Paths`], naming the path.
//! - Standard output and error are dropped.

use core::time::Duration;
use std::{ffi::{OsStr, OsString}, fs, io::{ErrorKind, Read as IoRead}, os::unix::{ffi::OsStrExt, fs::OpenOptionsExt as _}, path::{Component, Path, PathBuf}, sync::{Condvar, Mutex, mpsc}, thread};

use blaze_expand::ProcLimit;
use blaze_ids::ContentId;
use blaze_wasi::{Answer, Dirent, Errno, Fdstat, Filestat, Filetype, Open, ROOT_FD, Stop, System};

use crate::package_env::{EnvAnswer, EnvRefused, PackageEnv};

/// WASI preview 1 `RIGHTS_PATH_OPEN` (bit 13).
const RIGHT_PATH_OPEN: u64 = 1 << 13;
/// WASI preview 1 `RIGHTS_PATH_FILESTAT_GET` (bit 18).
const RIGHT_PATH_FILESTAT_GET: u64 = 1 << 18;

/// The virtual folder a fetched package's files are served at, and its `CARGO_MANIFEST_DIR`
/// (a member's is `/workspace/<dir>`: [`Files::seen`]).
pub const PACKAGE: &str = "/package";

pub mod seen_env;
pub use seen_env::SeenMismatch;

/// File bytes in a [`Files::Listed`] sandbox tree: zero-copy static slice for raw files,
/// owned bytes when decompressed from a `BLZFPK05` pack, or an unpopulated git submodule.
#[derive(Debug, PartialEq, Eq)]
pub enum ListedBytes {
    Static(&'static [u8]),
    Owned(blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>),
    /// An unpopulated git submodule (`0o160000`) pinned at this 20-byte commit SHA-1.
    Submodule([u8; 20]),
}

impl ListedBytes {
    pub fn as_slice(&self) -> &[u8] {
        match self {
            ListedBytes::Static(s) => s,
            ListedBytes::Owned(s) => s.as_slice(),
            ListedBytes::Submodule(_) => &[],
        }
    }
}

impl core::ops::Deref for ListedBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl AsRef<[u8]> for ListedBytes {
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl From<&'static [u8]> for ListedBytes {
    fn from(s: &'static [u8]) -> Self {
        ListedBytes::Static(s)
    }
}

impl From<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>> for ListedBytes {
    fn from(s: blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>) -> Self {
        ListedBytes::Owned(s)
    }
}

impl PartialEq<[u8]> for ListedBytes {
    fn eq(&self, other: &[u8]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[u8]> for ListedBytes {
    fn eq(&self, other: &&[u8]) -> bool {
        self.as_slice() == *other
    }
}

/// A package's own files, the only ones its macros see.
#[derive(Clone)]
pub enum Files {
    /// A folder on disk: a workspace member's own.
    Folder(PathBuf),
    /// A record's files (a fetched package's, read in place from its fetch record), by their
    /// path from the package's folder, sorted by path, each once.
    Listed(std::sync::Arc<[(String, ListedBytes)]>),
    /// A git package's record whole (D230): its repository's files by their path from the
    /// repository's root, sorted by path, each once, served at `/repo` with the package at
    /// `root`'s dir in it: the root its crate's `CARGO_MANIFEST_DIR` and its build script
    /// (`script_sandbox::fetched_tree`) see, as Cargo's checkout of the repository gives it.
    Repo { files: std::sync::Arc<[(String, ListedBytes)]>, root: crate::script_sandbox::ScriptRoot },
    /// A workspace member's (D96 (3)): its workspace's folder on disk, served at `/workspace`
    /// with the member at `root`'s dir in it; paths are from the workspace's folder.
    Member { workspace: PathBuf, root: crate::script_sandbox::ScriptRoot },
}

impl core::fmt::Debug for Files {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Files::Folder(dir) => write!(f, "Folder({})", dir.display()),
            Files::Listed(files) => write!(f, "Listed({} files)", files.len()),
            Files::Repo { files, root } => write!(f, "Repo({} files at {})", files.len(), root.seen()),
            Files::Member { workspace, root } => write!(f, "Member({} at {})", workspace.display(), root.seen()),
        }
    }
}

/// What a path of a package is.
enum Found {
    Folder,
    File(u64),
    Link(u64),
    Loop,
}

/// Outcome of resolving a disk path inside the served tree.
enum Real {
    Found(PathBuf, PathBuf),
    Missing,
    Loop,
}

impl Files {
    /// What a macro served these files sees as its package's root (D96): `/package` for a
    /// registry dependency's, `/repo/<dir>` for a git one's (D230), `/workspace/<dir>` for a
    /// member's.
    pub fn seen(&self) -> blaze_expand::seen::SeenRoot<'_> {
        match self {
            Files::Folder(_) | Files::Listed(_) => blaze_expand::seen::SeenRoot::Package,
            Files::Member { root, .. } | Files::Repo { root, .. } => root.seen(),
        }
    }

    /// The canonical path on disk of `rel` (a path from the served tree's root `root`) together
    /// with the canonicalized `root`, when it is inside the served tree. `Err`: a link out of the
    /// tree, named by the path as the macro saw it (rule 25: no path of this machine in the words,
    /// which a names record's row may hold).
    ///
    /// `root` may be relative to the folder blaze was started in, and `""` IS that folder: the
    /// checkout's form (`FetchEnv::checkout`, "" when blaze runs in the workspace's root), which
    /// a member's `Files::Member { workspace, .. }` is (blaze-cli proc_callers.rs `shown`). The OS names it `.`: `canonicalize("")` is
    /// `ENOENT`, which refused every file of every member of a checkout so started, `chdir` into
    /// `/workspace/<dir>` first (the shim's, at each call; MX 2026-11-17).
    fn real(&self, root: &Path, rel: &Path) -> Result<Real, String> {
        let root = if root.as_os_str().is_empty() { Path::new(".") } else { root };
        let seen = self.seen();
        let shown = || {
            if rel.as_os_str().is_empty() {
                seen.mount().to_owned()
            } else {
                format!("{}/{}", seen.mount(), rel.to_string_lossy())
            }
        };
        let real = match std::fs::canonicalize(root.join(rel)) {
            Ok(real) => real,
            Err(err) if err.raw_os_error() == Some(libc::ELOOP) => return Ok(Real::Loop),
            Err(_) => return Ok(Real::Missing),
        };
        let Ok(top) = std::fs::canonicalize(root) else {
            return Err(format!("opened {}, but the folder {} is served from cannot be resolved", shown(), seen.mount()));
        };
        if !real.starts_with(&top) {
            return Err(format!("opened {}, a link out of {}, the tree the macro is served", shown(), seen.mount()));
        }
        Ok(Real::Found(real, top))
    }

    /// The listed files under the folder `rel` (`""`: the package's).
    fn under<'f>(files: &'f [(String, ListedBytes)], rel: &str) -> impl Iterator<Item = (&'f str, &'f ListedBytes)> + 'f {
        let prefix = if rel.is_empty() { String::new() } else { format!("{rel}/") };
        let start = files.partition_point(|(path, _)| path.as_str() < prefix.as_str());
        let n = prefix.len();
        files[start..]
            .iter()
            .take_while(move |(path, _)| path.starts_with(prefix.as_str()))
            .map(move |(path, bytes)| (&path[n..], bytes))
    }

    fn submodule_covering(&self, rel: &str) -> Option<(&str, [u8; 20])> {
        let (Files::Listed(files) | Files::Repo { files, .. }) = self else { return None };
        for (path, bytes) in files.iter() {
            let ListedBytes::Submodule(commit) = bytes else { continue };
            if rel == path.as_str()
                || (rel.len() > path.len()
                    && rel.starts_with(path.as_str())
                    && rel.as_bytes().get(path.len()) == Some(&b'/'))
            {
                return Some((path.as_str(), *commit));
            }
        }
        None
    }

    fn find(&self, rel: &Path, follow: bool) -> Result<Option<Found>, String> {
        let mount = self.seen().mount();
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                if follow {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(real, top) => stat_of(&real, true, &top, mount),
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                }
                if rel.as_os_str().is_empty() {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(..) => Some(Found::Folder),
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                }
                if rel.is_absolute() {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(real, top) => stat_of(&real, true, &top, mount),
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                }
                let (Some(parent), Some(name)) = (rel.parent(), rel.file_name()) else {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(real, top) => stat_of(&real, true, &top, mount),
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                };
                Ok(match self.real(root, parent)? {
                    Real::Found(parent_real, top) => stat_of(&parent_real.join(name), false, &top, mount),
                    Real::Loop => Some(Found::Loop),
                    Real::Missing => None,
                })
            }
            Files::Listed(files) | Files::Repo { files, .. } => {
                let Some(rel) = rel.to_str() else { return Ok(None) };
                if let Some((path, commit)) = self.submodule_covering(rel) {
                    return Err(format!("`{rel}` is inside unpopulated git submodule `{path}` at commit {}", blaze_hex::Hex(&commit)));
                }
                if let Ok(at) = files.binary_search_by(|(path, _)| path.as_str().cmp(rel)) {
                    return Ok(Some(Found::File(files[at].1.len() as u64)));
                }
                Ok((rel.is_empty() || Files::under(files, rel).next().is_some()).then_some(Found::Folder))
            }
        }
    }

    /// The bytes of the file `rel`; `None` when absent.
    fn bytes(&self, rel: &Path) -> Result<Option<Vec<u8>>, String> {
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => Ok(match self.real(root, rel)? {
                Real::Found(real, _) => std::fs::read(real).ok(),
                Real::Missing | Real::Loop => None,
            }),
            Files::Listed(files) | Files::Repo { files, .. } => {
                let Some(rel) = rel.to_str() else { return Ok(None) };
                if let Some((path, commit)) = self.submodule_covering(rel) {
                    return Err(format!("`{rel}` is inside unpopulated git submodule `{path}` at commit {}", blaze_hex::Hex(&commit)));
                }
                Ok(files.binary_search_by(|(path, _)| path.as_str().cmp(rel)).ok().map(|at| files[at].1.to_vec()))
            }
        }
    }

    /// The canonical in-tree path and entries of the folder `rel`, sorted by name.
    fn listing(&self, rel: &Path) -> Result<(PathBuf, Vec<(Vec<u8>, Filetype)>), String> {
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => Ok(match self.real(root, rel)? {
                Real::Found(real, top) => (real.strip_prefix(&top).map(Path::to_path_buf).unwrap_or_default(), listing(&real)),
                Real::Missing | Real::Loop => Default::default(),
            }),
            Files::Listed(files) | Files::Repo { files, .. } => {
                let Some(rel) = rel.to_str() else { return Ok(Default::default()) };
                if let Some((path, commit)) = self.submodule_covering(rel) {
                    return Err(format!("`{rel}` is inside unpopulated git submodule `{path}` at commit {}", blaze_hex::Hex(&commit)));
                }
                let mut entries: Vec<(Vec<u8>, Filetype)> = Vec::new();
                for (rest, bytes) in Files::under(files, rel) {
                    let (name, filetype) = match rest.split_once('/') {
                        Some((name, _)) => (name, Filetype::Directory),
                        None if matches!(bytes, ListedBytes::Submodule(_)) => (rest, Filetype::Directory),
                        None => (rest, Filetype::RegularFile),
                    };
                    if entries.last().map(|(last, _)| last.as_slice()) != Some(name.as_bytes()) {
                        entries.push((name.as_bytes().to_vec(), filetype));
                    }
                }
                // Sorted by full path, a folder's `name/` sorts after `name.x`: sort by name.
                entries.sort_by(|a, b| a.0.cmp(&b.0));
                entries.dedup_by(|a, b| a.0 == b.0);
                Ok((PathBuf::from(rel), entries))
            }
        }
    }

    /// Strict directory listing for snapshot integrity: propagates ANY `read_dir`, entry, or
    /// `file_type` error (including `EACCES` on execute-only `0o111` directories) as `Err(())` so
    /// an unreadable directory can never silently masquerade as empty and produce a cacheable
    /// snapshot.
    fn listing_strict(&self, rel: &Path) -> Result<(PathBuf, Vec<(Vec<u8>, Filetype)>), ()> {
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => match self.real(root, rel).map_err(|_| ())? {
                Real::Found(real, top) => {
                    let entries = listing_strict(&real)?;
                    Ok((real.strip_prefix(&top).map(Path::to_path_buf).unwrap_or_default(), entries))
                }
                Real::Missing | Real::Loop => Err(()),
            },
            Files::Listed(_) | Files::Repo { .. } => self.listing(rel).map_err(|_| ()),
        }
    }
}

/// What a run read, in the order of its first read: a subject and the digest of its answer
/// (`None`: absent).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Read {
    pub subject: String,
    pub digest: Option<ContentId>,
}

/// The package a call is expanded in.
#[derive(Clone, Debug)]
pub struct Package {
    /// The package's files, served at their row ([`Files::seen`]); the path variables are that
    /// row's (`seen_env`). Made by [`Package::new`].
    pub files: Files,
    /// The variables of the calling crate the macro may read (cargo's `CARGO_*` of the crate
    /// and the like, paths in them under the root it is served), each set, unset or unknown
    /// (package_env.rs; the truth's home is blaze-scope's `CrateEnv`).
    pub env: PackageEnv,
}

impl Package {
    /// The folder the macro runs in: the root it sees (`CARGO_MANIFEST_DIR`, D96).
    pub fn cwd(&self) -> String {
        self.files.seen().to_string()
    }
}

/// A file or folder the macro opened.
struct Opened {
    /// Its whole bytes, read when opened.
    bytes: Vec<u8>,
    pos: u64,
    /// WASI base and inheriting rights granted when this descriptor was opened.
    rights_base: u64,
    rights_inheriting: u64,
    /// A folder's canonical in-tree path (`""` for the root) and its sorted entries.
    dir: Option<(PathBuf, Vec<(Vec<u8>, Filetype)>)>,
}

/// One run's sandbox.
pub struct Sandbox {
    package: std::sync::Arc<Package>,
    files: Vec<Option<Opened>>,
    pub(crate) reads: Vec<Read>,
    /// Why the sandbox stopped the run, when a limit did.
    pub(crate) refused: Option<(ProcLimit, String)>,
    /// The first variable read whose value this build does not know: the run stops with it.
    pub(crate) env_refused: Option<EnvRefused>,
}

static READ_DOMAIN: blaze_ids::Domain = blaze_ids::Domain::new("blaze proc-macro read");

fn digest(bytes: &[u8]) -> ContentId {
    ContentId::of_domain(&READ_DOMAIN, bytes)
}

enum StreamDigest {
    Digest(ContentId),
    Absent,
    Exceeded,
    TimedOut,
}

enum LinkDigest {
    Digest(ContentId),
    Uncacheable,
}

/// Result of snapshotting granted read-only filesystem roots for a confined native proc-macro call.
pub(crate) enum SnapshotOutcome {
    Complete(blaze_own::Vec<Read, blaze_own::SharedAlloc<'static>>),
    Uncacheable,
    TimedOut,
}

/// Result of verifying an on-disk materialized directory against an immutable `Files::Listed` or
/// `Files::Repo` tree.
#[cfg(feature = "runtime")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MaterializedCheck {
    Matched,
    Mismatch,
    TimedOut,
}

/// Minimum helper-thread concurrency cap for bounded snapshot walks; callers (e.g.
/// `NativeBinPool`) size [`SnapshotThreads`] to `max_workers.max(MIN_SNAPSHOT_THREADS)` so
/// concurrent workers never starve each other for snapshot capacity.
pub(crate) const MIN_SNAPSHOT_THREADS: usize = 16;

#[expect(
    clippy::disallowed_types,
    reason = "bounded snapshot helper-thread semaphore with Condvar deadline wait"
)]
struct SnapshotPoolInner {
    active: Mutex<usize>,
    max_threads: usize,
    slot_ready: Condvar,
}

/// Shared bounded helper-thread concurrency limiter owned by the caller (e.g. `NativeBinPool`),
/// waiting via `Condvar::wait_timeout_while` up to the caller's remaining timeout instead of
/// failing spuriously while budget remains.
pub(crate) struct SnapshotThreads {
    inner: blaze_own::Arc<SnapshotPoolInner, blaze_own::SharedAlloc<'static>>,
}

impl SnapshotThreads {
    pub(crate) fn new(max_threads: usize) -> Self {
        Self::with_cap(max_threads.max(MIN_SNAPSHOT_THREADS))
    }

    fn with_cap(max_threads: usize) -> Self {
        let inner = SnapshotPoolInner {
            active: Mutex::new(0),
            max_threads: max_threads.max(1),
            slot_ready: Condvar::new(),
        };
        Self { inner: blaze_own::Arc::new_in(inner, sandbox_shared_alloc()) }
    }

    pub(crate) fn share(&self) -> Self {
        Self { inner: blaze_own::Share::share(&self.inner) }
    }

    #[cfg(test)]
    pub(crate) fn active(&self) -> usize {
        match self.inner.active.lock() {
            Ok(g) => *g,
            Err(p) => *p.into_inner(),
        }
    }

    fn try_acquire(&self) -> Option<SnapshotSlotGuard> {
        let mut guard = match self.inner.active.lock() {
            Ok(g) => g,
            Err(p) => p.into_inner(),
        };
        if *guard < self.inner.max_threads {
            *guard += 1;
            return Some(SnapshotSlotGuard(Some(self.share())));
        }
        None
    }

    fn acquire(&self, timeout: Duration) -> Option<SnapshotSlotGuard> {
        let mut guard = match self.inner.active.lock() {
            Ok(g) => g,
            Err(p) => p.into_inner(),
        };
        if *guard < self.inner.max_threads {
            *guard += 1;
            return Some(SnapshotSlotGuard(Some(self.share())));
        }
        let (mut guard, _) = match self
            .inner
            .slot_ready
            .wait_timeout_while(guard, timeout, |active| *active >= self.inner.max_threads)
        {
            Ok(pair) => pair,
            Err(p) => p.into_inner(),
        };
        if *guard < self.inner.max_threads {
            *guard += 1;
            return Some(SnapshotSlotGuard(Some(self.share())));
        }
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SnapshotDeadlineError {
    TimedOut,
    Disconnected,
}

pub(crate) fn sandbox_shared_alloc() -> blaze_own::SharedAlloc<'static> {
    blaze_own::SharedAlloc::global()
}

/// Maximum concurrent helper threads used by deadline-bounded module verification I/O so repeated
/// stalled-mount lookups cannot spawn unbounded detached threads.
const MAX_IO_HELPER_THREADS: usize = 16;

static IO_HELPER_THREADS: std::sync::OnceLock<SnapshotThreads> = std::sync::OnceLock::new();

fn io_helper_threads() -> &'static SnapshotThreads {
    IO_HELPER_THREADS.get_or_init(|| SnapshotThreads::new(MAX_IO_HELPER_THREADS))
}

/// Runs a potentially blocking filesystem read/verification step through the bounded
/// [`SnapshotThreads`] pool and bounds wall-clock waiting (including slot wait) to `timeout`,
/// setting `cancel` and returning `Err(())` promptly if the underlying kernel `open`/`read` stalls
/// on FUSE or NFS.
pub(crate) fn run_with_io_timeout<T: Send + 'static>(
    timeout: Duration,
    work: impl FnOnce(blaze_own::Arc<bstd::sync::Flag, blaze_own::SharedAlloc<'static>>) -> T
        + Send
        + 'static,
) -> Result<T, ()> {
    run_with_io_timeout_in(timeout, io_helper_threads(), work)
}

fn run_with_io_timeout_in<T: Send + 'static>(
    timeout: Duration,
    threads: &SnapshotThreads,
    work: impl FnOnce(blaze_own::Arc<bstd::sync::Flag, blaze_own::SharedAlloc<'static>>) -> T
        + Send
        + 'static,
) -> Result<T, ()> {
    if timeout.is_zero() {
        return Err(());
    }
    // Fast path: non-blocking slot acquisition costs 0 ms so the full `timeout` goes to the I/O
    // operation. Saturated path: split `timeout` into `slot_budget + io_budget == timeout` so
    // total wall time stays strictly bounded by `timeout` with zero ambient clock calls.
    let (slot, io_budget) = match threads.try_acquire() {
        Some(guard) => (guard, timeout),
        None => {
            let slot_budget = timeout / 2;
            let io_budget = timeout.saturating_sub(slot_budget);
            if slot_budget.is_zero() || io_budget.is_zero() {
                return Err(());
            }
            let Some(guard) = threads.acquire(slot_budget) else {
                return Err(());
            };
            (guard, io_budget)
        }
    };
    let cancel = blaze_own::Arc::new_in(bstd::sync::Flag::new(), sandbox_shared_alloc());
    let worker_cancel = blaze_own::Share::share(&cancel);
    let (tx, rx) = mpsc::sync_channel(1);
    let spawned = thread::Builder::new()
        .name("blaze-pm-io".into())
        .spawn(move || {
            let _slot = slot;
            let result = work(worker_cancel);
            let _ = tx.send(result);
        });
    if spawned.is_err() {
        return Err(());
    }
    match rx.recv_timeout(io_budget) {
        Ok(val) => Ok(val),
        Err(mpsc::RecvTimeoutError::Timeout) => {
            cancel.set();
            Err(())
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => Err(()),
    }
}

struct SnapshotSlotGuard(Option<SnapshotThreads>);

impl Drop for SnapshotSlotGuard {
    fn drop(&mut self) {
        if let Some(ref pool) = self.0 {
            let mut guard = match pool.inner.active.lock() {
                Ok(g) => g,
                Err(p) => p.into_inner(),
            };
            *guard = guard.saturating_sub(1);
            pool.inner.slot_ready.notify_one();
        }
    }
}

fn is_cancelled(cancel: Option<&bstd::sync::Flag>) -> bool {
    cancel.is_some_and(bstd::sync::Flag::is_set)
}

/// Runs a potentially blocking filesystem snapshot walk on a bounded helper thread and enforces
/// `timeout` via `Condvar::wait_timeout_while` (for slot capacity) + `mpsc::recv_timeout` (for the
/// walk itself), guaranteeing prompt `TimedOut` even if an underlying kernel
/// `open`/`stat`/`read_dir`/`read` syscall stalls on FUSE or NFS.
fn run_with_snapshot_timeout<T: Send + 'static>(
    timeout: Duration,
    threads: Option<SnapshotThreads>,
    clock: &dyn blaze_core::wait::Clock,
    work: impl FnOnce(blaze_own::Arc<bstd::sync::Flag, blaze_own::SharedAlloc<'static>>) -> T
        + Send
        + 'static,
) -> Result<T, SnapshotDeadlineError> {
    if timeout.is_zero() {
        return Err(SnapshotDeadlineError::TimedOut);
    }
    let started = clock.now();
    let slot = match threads {
        Some(pool) => match pool.acquire(timeout) {
            Some(guard) => guard,
            None => return Err(SnapshotDeadlineError::TimedOut),
        },
        None => SnapshotSlotGuard(None),
    };
    let remaining = timeout.saturating_sub(clock.now().saturating_sub(started));
    if remaining.is_zero() {
        return Err(SnapshotDeadlineError::TimedOut);
    }
    let cancel = blaze_own::Arc::new_in(bstd::sync::Flag::new(), sandbox_shared_alloc());
    let worker_cancel = blaze_own::Share::share(&cancel);
    let (tx, rx) = mpsc::sync_channel(1);
    let spawned = thread::Builder::new()
        .name("blaze-pm-snapshot".into())
        .spawn(move || {
            let _slot = slot;
            let result = work(worker_cancel);
            let _ = tx.send(result);
        });
    if spawned.is_err() {
        return Err(SnapshotDeadlineError::TimedOut);
    }
    match rx.recv_timeout(remaining) {
        Ok(val) => Ok(val),
        Err(mpsc::RecvTimeoutError::Timeout) => {
            cancel.set();
            Err(SnapshotDeadlineError::TimedOut)
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => Err(SnapshotDeadlineError::Disconnected),
    }
}

fn stream_reader_digest(
    reader: &mut impl IoRead,
    max_file_bytes: u64,
    remaining_total_bytes: &mut u64,
    cancel: Option<&bstd::sync::Flag>,
) -> Result<StreamDigest, ()> {
    let mut hasher = blaze_ids::Hasher::of(&READ_DOMAIN);
    let mut buf = [0u8; 16 * 1024];
    let mut file_read: u64 = 0;
    loop {
        if is_cancelled(cancel) {
            return Ok(StreamDigest::TimedOut);
        }
        let n = match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(err) if err.kind() == ErrorKind::Interrupted => continue,
            Err(err) if err.kind() == ErrorKind::WouldBlock => return Ok(StreamDigest::Exceeded),
            Err(_) => return Err(()),
        };
        let n_u64 = u64::try_from(n).map_err(|_| ())?;
        file_read = file_read.saturating_add(n_u64);
        if file_read > max_file_bytes || file_read > *remaining_total_bytes {
            return Ok(StreamDigest::Exceeded);
        }
        if let Some(chunk) = buf.get(..n) {
            hasher.update(chunk);
        }
    }
    *remaining_total_bytes = remaining_total_bytes.saturating_sub(file_read);
    Ok(StreamDigest::Digest(hasher.finish()))
}

impl Files {
    /// Streams a file's bytes into the same domain-separated BLAKE3 hasher as [`digest`] using a
    /// fixed 16 KiB stack buffer, enforcing per-file (`max_file_bytes`), cumulative
    /// (`remaining_total_bytes`), and cancellation (`cancel`) bounds without blocking on FIFOs or
    /// loading oversized files into memory.
    fn stream_digest(
        &self,
        rel: &Path,
        max_file_bytes: u64,
        remaining_total_bytes: &mut u64,
        cancel: Option<&bstd::sync::Flag>,
    ) -> Result<StreamDigest, ()> {
        if is_cancelled(cancel) {
            return Ok(StreamDigest::TimedOut);
        }
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                let real = match self.real(root, rel).map_err(|_| ())? {
                    Real::Found(real, _) => real,
                    Real::Missing | Real::Loop => return Ok(StreamDigest::Absent),
                };
                // Reject non-regular files (FIFOs, sockets, char/block devices) before opening.
                let pre_meta = match fs::symlink_metadata(&real) {
                    Ok(m) => m,
                    Err(err) if err.kind() == ErrorKind::NotFound => return Ok(StreamDigest::Absent),
                    Err(_) => return Err(()),
                };
                if !pre_meta.file_type().is_file() {
                    return Ok(StreamDigest::Exceeded);
                }
                if pre_meta.len() > max_file_bytes || pre_meta.len() > *remaining_total_bytes {
                    return Ok(StreamDigest::Exceeded);
                }
                // Open with O_NONBLOCK | O_NOFOLLOW on Unix and re-verify via `fstat` so a race
                // swapping the file for a FIFO or symlink can never hang or escape.
                let mut opts = fs::OpenOptions::new();
                opts.read(true);
                #[cfg(unix)]
                opts.custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW);
                let mut file = match opts.open(&real) {
                    Ok(f) => f,
                    Err(err) if err.kind() == ErrorKind::NotFound => return Ok(StreamDigest::Absent),
                    #[cfg(unix)]
                    Err(err) if err.raw_os_error() == Some(libc::ELOOP) => return Ok(StreamDigest::Exceeded),
                    Err(_) => return Err(()),
                };
                let meta = file.metadata().map_err(|_| ())?;
                if !meta.file_type().is_file() {
                    return Ok(StreamDigest::Exceeded);
                }
                let meta_len = meta.len();
                if meta_len > max_file_bytes || meta_len > *remaining_total_bytes {
                    return Ok(StreamDigest::Exceeded);
                }
                stream_reader_digest(&mut file, max_file_bytes, remaining_total_bytes, cancel)
            }
            Files::Listed(files) | Files::Repo { files, .. } => {
                let Some(rel) = rel.to_str() else {
                    return Ok(StreamDigest::Absent);
                };
                if self.submodule_covering(rel).is_some() {
                    return Err(());
                }
                let Ok(at) = files.binary_search_by(|(path, _)| path.as_str().cmp(rel)) else {
                    return Ok(StreamDigest::Absent);
                };
                let Some((_, listed)) = files.get(at) else {
                    return Ok(StreamDigest::Absent);
                };
                let slice = listed.as_slice();
                let len_u64 = u64::try_from(slice.len()).map_err(|_| ())?;
                if len_u64 > max_file_bytes || len_u64 > *remaining_total_bytes {
                    return Ok(StreamDigest::Exceeded);
                }
                *remaining_total_bytes = remaining_total_bytes.saturating_sub(len_u64);
                Ok(StreamDigest::Digest(digest(slice)))
            }
        }
    }

    /// Computes the machine-independent `link:` target digest of symlink `rel` matching
    /// [`answer_now`] 1:1, or returns [`LinkDigest::Uncacheable`] if the symlink cannot be read or
    /// points outside the served tree.
    fn read_link_digest(&self, rel: &Path) -> LinkDigest {
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                if rel.as_os_str().is_empty() || rel.is_absolute() {
                    return LinkDigest::Uncacheable;
                }
                let (Some(parent), Some(name)) = (rel.parent(), rel.file_name()) else {
                    return LinkDigest::Uncacheable;
                };
                match self.real(root, parent) {
                    Ok(Real::Found(parent_real, top)) => match fs::read_link(parent_real.join(name)) {
                        Ok(target) => match normalize_link_target(&top, &target) {
                            Some((is_abs, norm)) => LinkDigest::Digest(link_target_digest(is_abs, &norm)),
                            None => LinkDigest::Uncacheable,
                        },
                        Err(_) => LinkDigest::Uncacheable,
                    },
                    _ => LinkDigest::Uncacheable,
                }
            }
            Files::Listed(_) | Files::Repo { .. } => LinkDigest::Uncacheable,
        }
    }

    /// Deterministically snapshots every directory listing (`dir:<rel>`), regular file
    /// (`file:<rel>`), and symlink (`lstat:<rel>`, `link:<rel>`, plus followed target) beneath
    /// `rel_roots` under entry, byte, and wall-clock `timeout` bounds.
    ///
    /// For on-disk trees (`Files::Folder` and `Files::Member`) with a `timeout`, the entire walk
    /// executes on a bounded helper thread guarded by `recv_timeout`, so stalled FUSE/NFS kernel
    /// syscalls can never hang the caller past `timeout`.
    pub(crate) fn snapshot_granted_roots(
        &self,
        rel_roots: &[&Path],
        max_entries: usize,
        max_file_bytes: u64,
        max_total_bytes: u64,
        timeout: Option<Duration>,
        threads: Option<&SnapshotThreads>,
        clock: &dyn blaze_core::wait::Clock,
    ) -> SnapshotOutcome {
        let Some(t) = timeout else {
            return self.snapshot_granted_roots_sync(
                rel_roots,
                max_entries,
                max_file_bytes,
                max_total_bytes,
                None,
            );
        };
        if t.is_zero() {
            return SnapshotOutcome::TimedOut;
        }
        let owned_files = match self {
            Files::Folder(root) => Files::Folder(root.to_path_buf()),
            Files::Member { workspace, root } => Files::Member {
                workspace: workspace.to_path_buf(),
                root: blaze_own::Share::share(root),
            },
            Files::Listed(_) | Files::Repo { .. } => {
                return self.snapshot_granted_roots_sync(
                    rel_roots,
                    max_entries,
                    max_file_bytes,
                    max_total_bytes,
                    None,
                );
            }
        };
        let shared = sandbox_shared_alloc();
        let mut owned_roots = blaze_own::Vec::with_capacity_in(rel_roots.len(), shared);
        for &r in rel_roots {
            owned_roots.push(r.to_path_buf());
        }
        let shared_threads = threads.map(SnapshotThreads::share);
        match run_with_snapshot_timeout(t, shared_threads, clock, move |cancel| {
            let mut refs = blaze_own::Vec::with_capacity_in(owned_roots.len(), shared);
            for p in owned_roots.iter() {
                refs.push(p.as_path());
            }
            owned_files.snapshot_granted_roots_sync(
                refs.as_slice(),
                max_entries,
                max_file_bytes,
                max_total_bytes,
                Some(&cancel),
            )
        }) {
            Ok(outcome) => outcome,
            Err(SnapshotDeadlineError::TimedOut) => SnapshotOutcome::TimedOut,
            Err(SnapshotDeadlineError::Disconnected) => SnapshotOutcome::Uncacheable,
        }
    }

    fn snapshot_granted_roots_sync(
        &self,
        rel_roots: &[&Path],
        max_entries: usize,
        max_file_bytes: u64,
        max_total_bytes: u64,
        cancel: Option<&bstd::sync::Flag>,
    ) -> SnapshotOutcome {
        let shared = sandbox_shared_alloc();
        let mut out = blaze_own::Vec::new_in(shared);
        let mut stack = blaze_own::Vec::new_in(shared);
        let mut visited: usize = 0;
        let mut remaining_bytes: u64 = max_total_bytes;

        let push_read = |out: &mut blaze_own::Vec<Read, blaze_own::SharedAlloc<'static>>,
                         subject,
                         digest| {
            if !out.iter().any(|it| it.subject == subject) {
                out.push(Read { subject, digest });
            }
        };

        for &rel_root in rel_roots {
            if is_cancelled(cancel) {
                return SnapshotOutcome::TimedOut;
            }
            match self.find(rel_root, false) {
                Ok(Some(Found::Folder)) => {
                    stack.push(rel_root.to_path_buf());
                }
                Ok(Some(Found::File(_))) => {
                    match self.stream_digest(rel_root, max_file_bytes, &mut remaining_bytes, cancel) {
                        Ok(StreamDigest::Digest(id)) => push_read(&mut out, Sandbox::subject("file", rel_root), Some(id)),
                        Ok(StreamDigest::Absent) => push_read(&mut out, Sandbox::subject("file", rel_root), None),
                        Ok(StreamDigest::Exceeded) | Err(()) => return SnapshotOutcome::Uncacheable,
                        Ok(StreamDigest::TimedOut) => return SnapshotOutcome::TimedOut,
                    }
                }
                Ok(Some(Found::Link(_) | Found::Loop)) => return SnapshotOutcome::Uncacheable,
                Ok(None) => {
                    push_read(&mut out, Sandbox::subject("stat", rel_root), None);
                }
                Err(_) => return SnapshotOutcome::Uncacheable,
            }
        }

        while let Some(dir_rel) = stack.pop() {
            if is_cancelled(cancel) {
                return SnapshotOutcome::TimedOut;
            }
            let Ok((canon, entries)) = self.listing_strict(&dir_rel) else {
                return SnapshotOutcome::Uncacheable;
            };
            let list_digest = listing_digest(&canon, &entries);
            push_read(&mut out, Sandbox::subject("dir", &dir_rel), Some(list_digest));
            for (name_bytes, filetype) in entries {
                if is_cancelled(cancel) {
                    return SnapshotOutcome::TimedOut;
                }
                visited = visited.saturating_add(1);
                if visited > max_entries {
                    return SnapshotOutcome::Uncacheable;
                }
                let child_rel = if dir_rel.as_os_str().is_empty() {
                    PathBuf::from(OsStr::from_bytes(&name_bytes))
                } else {
                    dir_rel.join(OsStr::from_bytes(&name_bytes))
                };
                match filetype {
                    Filetype::Directory => stack.push(child_rel),
                    Filetype::RegularFile => {
                        match self.stream_digest(&child_rel, max_file_bytes, &mut remaining_bytes, cancel) {
                            Ok(StreamDigest::Digest(id)) => {
                                push_read(&mut out, Sandbox::subject("file", &child_rel), Some(id));
                            }
                            Ok(StreamDigest::Absent) => {
                                push_read(&mut out, Sandbox::subject("file", &child_rel), None);
                            }
                            Ok(StreamDigest::Exceeded) | Err(()) => return SnapshotOutcome::Uncacheable,
                            Ok(StreamDigest::TimedOut) => return SnapshotOutcome::TimedOut,
                        }
                    }
                    Filetype::SymbolicLink => {
                        let Ok(lstat) = self.find(&child_rel, false) else {
                            return SnapshotOutcome::Uncacheable;
                        };
                        let lstat_dig = match lstat {
                            Some(Found::Link(size)) => Some(stat_digest(Filetype::SymbolicLink, size)),
                            Some(Found::File(size)) => Some(stat_digest(Filetype::RegularFile, size)),
                            Some(Found::Folder) => Some(stat_digest(Filetype::Directory, 0)),
                            Some(Found::Loop) => Some(stat_digest(Filetype::Unknown, 0)),
                            None => None,
                        };
                        push_read(&mut out, Sandbox::subject("lstat", &child_rel), lstat_dig);
                        match self.read_link_digest(&child_rel) {
                            LinkDigest::Digest(id) => {
                                push_read(&mut out, Sandbox::subject("link", &child_rel), Some(id));
                            }
                            LinkDigest::Uncacheable => return SnapshotOutcome::Uncacheable,
                        }
                        match self.find(&child_rel, true) {
                            Ok(Some(Found::File(_))) => {
                                match self.stream_digest(
                                    &child_rel,
                                    max_file_bytes,
                                    &mut remaining_bytes,
                                    cancel,
                                ) {
                                    Ok(StreamDigest::Digest(id)) => {
                                        push_read(&mut out, Sandbox::subject("file", &child_rel), Some(id));
                                    }
                                    Ok(StreamDigest::Absent) => {
                                        push_read(&mut out, Sandbox::subject("file", &child_rel), None);
                                    }
                                    Ok(StreamDigest::Exceeded) | Err(()) => return SnapshotOutcome::Uncacheable,
                                    Ok(StreamDigest::TimedOut) => return SnapshotOutcome::TimedOut,
                                }
                            }
                            Ok(Some(Found::Loop)) => {
                                push_read(
                                    &mut out,
                                    Sandbox::subject("stat", &child_rel),
                                    Some(stat_digest(Filetype::Unknown, 0)),
                                );
                                push_read(&mut out, Sandbox::subject("file", &child_rel), None);
                            }
                            Ok(None) => {
                                push_read(&mut out, Sandbox::subject("stat", &child_rel), None);
                                push_read(&mut out, Sandbox::subject("file", &child_rel), None);
                            }
                            Ok(Some(Found::Folder | Found::Link(_))) | Err(_) => {
                                return SnapshotOutcome::Uncacheable;
                            }
                        }
                    }
                    _ => return SnapshotOutcome::Uncacheable,
                }
            }
        }
        SnapshotOutcome::Complete(out)
    }
}

/// Snapshots a concrete on-disk directory tree (used for materialized `Files::Listed` directories
/// so pre/post snapshots verify the exact bytes on disk that the worker reads).
pub(crate) fn snapshot_disk_tree(
    disk_root: &Path,
    rel_roots: &[&Path],
    max_entries: usize,
    max_file_bytes: u64,
    max_total_bytes: u64,
    timeout: Option<Duration>,
    threads: Option<&SnapshotThreads>,
    clock: &dyn blaze_core::wait::Clock,
) -> SnapshotOutcome {
    Files::Folder(disk_root.to_path_buf()).snapshot_granted_roots(
        rel_roots,
        max_entries,
        max_file_bytes,
        max_total_bytes,
        timeout,
        threads,
        clock,
    )
}

/// Verifies that every file on disk under `disk_root` matches the immutable `Files::Listed` or
/// `Files::Repo` listing byte-for-byte (with zero extra files, missing files, symlinks, or special
/// files), bounded by `timeout`. Used when a listed package exceeds snapshot entry/byte caps so
/// tampered materialized directories are still refused before execution.
#[cfg(feature = "runtime")]
pub(crate) fn verify_materialized_listed_tree(
    disk_root: &Path,
    files: &Files,
    timeout: Option<Duration>,
    threads: Option<&SnapshotThreads>,
    clock: &dyn blaze_core::wait::Clock,
) -> MaterializedCheck {
    if timeout.is_some_and(|t| t.is_zero()) {
        return MaterializedCheck::TimedOut;
    }
    let (Files::Listed(list) | Files::Repo { files: list, .. }) = files else {
        return MaterializedCheck::Mismatch;
    };
    let shared = sandbox_shared_alloc();
    let mut expected = blaze_own::Vec::with_capacity_in(list.len(), shared);
    for (name, bytes) in list.iter() {
        if matches!(bytes, ListedBytes::Submodule(_)) {
            return MaterializedCheck::Mismatch;
        }
        expected.push((blaze_own::String::from_str_in(name, shared), digest(bytes.as_slice())));
    }
    expected.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));

    let root_owned = disk_root.to_path_buf();
    let verify_sync = move |cancel: Option<&bstd::sync::Flag>| -> MaterializedCheck {
        let mut stack = blaze_own::Vec::new_in(shared);
        stack.push(PathBuf::new());
        let mut found = blaze_own::Vec::with_capacity_in(expected.len(), shared);
        while let Some(rel_dir) = stack.pop() {
            if is_cancelled(cancel) {
                return MaterializedCheck::TimedOut;
            }
            let abs_dir = if rel_dir.as_os_str().is_empty() {
                root_owned.to_path_buf()
            } else {
                root_owned.join(&rel_dir)
            };
            let Ok(read_dir) = fs::read_dir(&abs_dir) else {
                return MaterializedCheck::Mismatch;
            };
            for entry in read_dir {
                if is_cancelled(cancel) {
                    return MaterializedCheck::TimedOut;
                }
                let Ok(entry) = entry else {
                    return MaterializedCheck::Mismatch;
                };
                let Ok(ft) = entry.file_type() else {
                    return MaterializedCheck::Mismatch;
                };
                let child_rel = if rel_dir.as_os_str().is_empty() {
                    PathBuf::from(entry.file_name())
                } else {
                    rel_dir.join(entry.file_name())
                };
                if ft.is_dir() {
                    stack.push(child_rel);
                } else if ft.is_file() {
                    let Some(rel_str) = child_rel.to_str() else {
                        return MaterializedCheck::Mismatch;
                    };
                    let mut opts = fs::OpenOptions::new();
                    opts.read(true);
                    #[cfg(unix)]
                    opts.custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW);
                    let Ok(mut file) = opts.open(entry.path()) else {
                        return MaterializedCheck::Mismatch;
                    };
                    let Ok(meta) = file.metadata() else {
                        return MaterializedCheck::Mismatch;
                    };
                    if !meta.file_type().is_file() {
                        return MaterializedCheck::Mismatch;
                    }
                    let mut rem = u64::MAX;
                    match stream_reader_digest(&mut file, u64::MAX, &mut rem, cancel) {
                        Ok(StreamDigest::Digest(id)) => {
                            found.push((blaze_own::String::from_str_in(rel_str, shared), id));
                        }
                        Ok(StreamDigest::TimedOut) => return MaterializedCheck::TimedOut,
                        _ => return MaterializedCheck::Mismatch,
                    }
                } else {
                    return MaterializedCheck::Mismatch;
                }
            }
        }
        found.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        if found == expected {
            MaterializedCheck::Matched
        } else {
            MaterializedCheck::Mismatch
        }
    };

    if let Some(t) = timeout {
        let shared_threads = threads.map(SnapshotThreads::share);
        match run_with_snapshot_timeout(t, shared_threads, clock, move |cancel| verify_sync(Some(&cancel))) {
            Ok(res) => res,
            Err(SnapshotDeadlineError::TimedOut) => MaterializedCheck::TimedOut,
            Err(SnapshotDeadlineError::Disconnected) => MaterializedCheck::Mismatch,
        }
    } else {
        verify_sync(None)
    }
}

/// Strict directory listing: propagates any `read_dir`, entry iteration, or `file_type` error.
fn listing_strict(real: &Path) -> Result<Vec<(Vec<u8>, Filetype)>, ()> {
    let dir = fs::read_dir(real).map_err(|_| ())?;
    let mut entries = Vec::new();
    for entry_res in dir {
        let entry = entry_res.map_err(|_| ())?;
        let ft = entry.file_type().map_err(|_| ())?;
        let filetype = if ft.is_symlink() {
            Filetype::SymbolicLink
        } else if ft.is_dir() {
            Filetype::Directory
        } else if ft.is_file() {
            Filetype::RegularFile
        } else {
            Filetype::Unknown
        };
        entries.push((entry.file_name().into_encoded_bytes(), filetype));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(entries)
}

/// A folder's entries, sorted by name.
fn listing(real: &Path) -> Vec<(Vec<u8>, Filetype)> {
    listing_strict(real).unwrap_or_default()
}

/// What a folder's read is answered by: its canonical in-tree path and its names, in order.
fn listing_digest(canon: &Path, entries: &[(Vec<u8>, Filetype)]) -> ContentId {
    let mut names = Vec::new();
    names.extend_from_slice(canon.as_os_str().as_encoded_bytes());
    names.push(0);
    for (name, filetype) in entries {
        names.extend_from_slice(name);
        names.push(0);
        names.push(*filetype as u8);
    }
    digest(&names)
}

/// What a stat is answered by: the type and the size.
fn stat_digest(filetype: Filetype, size: u64) -> ContentId {
    let mut bytes = vec![filetype as u8];
    bytes.extend_from_slice(&size.to_le_bytes());
    digest(&bytes)
}

/// Virtualized byte length of a symlink target: relative targets keep their byte length;
/// absolute in-tree targets report the length of their virtual `{mount}/{rel}` pathname so
/// `lstat` sizes and digests are independent of the host checkout path; out-of-tree absolute
/// targets report `0`.
fn virtual_link_len(top: &Path, mount: &str, path: &Path, fallback: u64) -> u64 {
    let Ok(target) = fs::read_link(path) else {
        return fallback;
    };
    let len = match normalize_link_target(top, &target) {
        Some((false, rel)) => rel.as_os_str().as_encoded_bytes().len(),
        Some((true, norm)) => {
            let n = norm.as_os_str().as_encoded_bytes().len();
            if n == 0 { mount.len() } else { mount.len() + 1 + n }
        }
        None => return 0,
    };
    u64::try_from(len).unwrap_or(u64::MAX)
}

fn stat_of(path: &Path, follow: bool, top: &Path, mount: &str) -> Option<Found> {
    let meta = if follow { std::fs::metadata(path) } else { std::fs::symlink_metadata(path) }.ok()?;
    let ft = meta.file_type();
    Some(if ft.is_symlink() {
        Found::Link(virtual_link_len(top, mount, path, meta.len()))
    } else if ft.is_dir() {
        Found::Folder
    } else {
        Found::File(meta.len())
    })
}

/// The subject of the read `Span::file` makes (server.rs): the file holding the call, as the
/// host shows it (blaze-expand `ProcCall::file`, D96). A fact of the call, not of the package:
/// [`answer_now`] knows no answer to it, and the table values it against the call it finds a
/// row for (table.rs `list_holds`).
pub const CALL_FILE: &str = "place:file";

/// What the read [`CALL_FILE`] is answered by: the shown path's bytes. The path is the
/// member's workspace-relative one or a dependency's `<name>-<version>/<path>`, never the
/// machine's folder (rule 25).
pub fn call_file_digest(shown: &str) -> ContentId {
    digest(shown.as_bytes())
}

/// Why a read's subject has no answer now: a subject of no known form, or a variable whose
/// value this build does not know in the package (package_env.rs).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UnknownSubject(pub String);

fn decode_hex_path(hex: &str) -> Option<PathBuf> {
    if !hex.len().is_multiple_of(2) {
        return None;
    }
    let mut bytes = [0u8; 0].to_vec();
    for i in (0..hex.len()).step_by(2) {
        bytes.push(u8::from_str_radix(hex.get(i..i + 2)?, 16).ok()?);
    }
    Some(PathBuf::from(OsStr::from_bytes(&bytes)))
}

/// Canonical in-tree normalization of a symlink `target` relative to `top`: absolute targets
/// inside `top` (including dangling targets under a host-symlinked workspace root) are stripped
/// to their `top`-relative path (machine-independent); absolute targets outside `top` or climbing
/// above `top` return `None`.
fn normalize_link_target(top: &Path, target: &Path) -> Option<(bool, PathBuf)> {
    if !target.is_absolute() {
        return Some((false, target.to_path_buf()));
    }
    let mut comps = target.components();
    let mut tail = [Component::CurDir; 0].to_vec();
    let canon = loop {
        if let Ok(canon) = fs::canonicalize(comps.as_path()) {
            break canon;
        }
        let comp = comps.next_back()?;
        tail.push(comp);
    };
    let base = canon.strip_prefix(top).ok()?;
    let mut out = base.to_path_buf();
    let mut depth = base.components().count();
    for comp in tail.into_iter().rev() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
                out.push("..");
            }
            Component::Normal(seg) => {
                depth += 1;
                out.push(seg);
            }
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    Some((true, out))
}

/// Deterministic digest of a normalized symlink target (`is_abs`, `target`), independent of
/// the machine checkout path.
fn link_target_digest(is_abs: bool, target: &Path) -> ContentId {
    let mut bytes = [u8::from(is_abs)].to_vec();
    bytes.extend_from_slice(target.as_os_str().as_encoded_bytes());
    digest(&bytes)
}

/// What the read `subject` (as a [`Read`] names it) is answered by now, in `package`: the
/// same answer a run would record. `None`: absent.
pub fn answer_now(package: &Package, subject: &str) -> Result<Option<ContentId>, UnknownSubject> {
    let unknown = || UnknownSubject(subject.to_owned());
    let (raw_kind, rest) = subject.split_once(':').ok_or_else(unknown)?;
    let files = &package.files;
    if raw_kind == "env" {
        return Ok(if let Some(row) = package.row_var(rest) {
            Some(digest(row.as_bytes()))
        } else {
            match package.env.get(rest) {
                EnvAnswer::Set(value) => Some(digest(value.as_bytes())),
                EnvAnswer::Unset => None,
                EnvAnswer::Unknown => return Err(unknown()),
            }
        });
    }
    let (kind, decoded);
    let path = if let Some(base) = raw_kind.strip_suffix("-hex") {
        kind = base;
        decoded = decode_hex_path(rest).ok_or_else(unknown)?;
        decoded.as_path()
    } else {
        kind = raw_kind;
        Path::new(rest)
    };
    // A link out of the package now answers as absent: the run that reads it is refused.
    Ok(match kind {
        "file" => files.bytes(path).map_err(UnknownSubject)?.map(|bytes| digest(&bytes)),
        "dir" => match files.find(path, true).map_err(UnknownSubject)? {
            Some(Found::Folder) => {
                let (canon, entries) = files.listing(path).map_err(UnknownSubject)?;
                Some(listing_digest(&canon, &entries))
            }
            _ => None,
        },
        "stat" | "lstat" if path.as_os_str().is_empty() => Some(stat_digest(Filetype::Directory, 0)),
        "stat" | "lstat" => match files.find(path, kind == "stat").map_err(UnknownSubject)? {
            Some(Found::Folder) => Some(stat_digest(Filetype::Directory, 0)),
            Some(Found::File(size)) => Some(stat_digest(Filetype::RegularFile, size)),
            Some(Found::Link(size)) => Some(stat_digest(Filetype::SymbolicLink, size)),
            Some(Found::Loop) => Some(stat_digest(Filetype::Unknown, 0)),
            None => None,
        },
        "link" => match files {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                if path.as_os_str().is_empty() || path.is_absolute() {
                    None
                } else if let (Some(parent), Some(name)) = (path.parent(), path.file_name()) {
                    match files.real(root, parent).map_err(UnknownSubject)? {
                        Real::Found(parent_real, top) => match fs::read_link(parent_real.join(name)) {
                            Ok(target) => match normalize_link_target(&top, &target) {
                                Some((is_abs, norm)) => Some(link_target_digest(is_abs, &norm)),
                                None => return Err(unknown()),
                            },
                            Err(_) => None,
                        },
                        Real::Missing | Real::Loop => None,
                    }
                } else {
                    None
                }
            }
            Files::Listed(_) | Files::Repo { .. } => None,
        },
        _ => return Err(unknown()),
    })
}

impl Sandbox {
    pub fn new(package: std::sync::Arc<Package>) -> Sandbox {
        Sandbox { package, files: Vec::new(), reads: Vec::new(), refused: None, env_refused: None }
    }

    pub fn package(&self) -> &Package {
        &self.package
    }

    fn record(&mut self, subject: String, digest: Option<ContentId>) {
        if !self.reads.iter().any(|it| it.subject == subject) {
            self.reads.push(Read { subject, digest });
        }
    }

    /// Deterministically snapshots every directory listing (`dir:<rel>`), regular file
    /// (`file:<rel>`), and symlink (`lstat:<rel>`, `link:<rel>`, plus followed target) beneath
    /// `rel_roots` under entry, byte, and wall-clock `deadline` bounds (delegating to
    /// [`Files::snapshot_granted_roots`]).
    pub(crate) fn snapshot_granted_roots(
        &self,
        rel_roots: &[&Path],
        max_entries: usize,
        max_file_bytes: u64,
        max_total_bytes: u64,
        timeout: Option<Duration>,
        threads: Option<&SnapshotThreads>,
        clock: &dyn blaze_core::wait::Clock,
    ) -> SnapshotOutcome {
        self.package.files.snapshot_granted_roots(
            rel_roots,
            max_entries,
            max_file_bytes,
            max_total_bytes,
            timeout,
            threads,
            clock,
        )
    }

    /// Appends a verified granted-tree snapshot's reads into [`Self::reads`], deduplicating by
    /// subject.
    pub(crate) fn record_reads(
        &mut self,
        reads: blaze_own::Vec<Read, blaze_own::SharedAlloc<'static>>,
    ) {
        for read in reads {
            self.record(read.subject, read.digest);
        }
    }

    /// Formats a path read subject (`kind:rel`, or `kind-hex:<hex>` when `rel` is not UTF-8).
    fn subject(kind: &str, rel: &Path) -> String {
        match rel.to_str() {
            Some(s) => format!("{kind}:{s}"),
            None => {
                let mut out = format!("{kind}-hex:");
                for &b in rel.as_os_str().as_encoded_bytes() {
                    let _ = core::fmt::Write::write_fmt(&mut out, format_args!("{b:02x}"));
                }
                out
            }
        }
    }

    /// The variable `name`, recorded: `Ok(Some(value))` set, `Ok(None)` unset (the macro's
    /// `Err(NotPresent)`). One whose value this build does not know is never answered: it is
    /// not recorded, the sandbox keeps the first such refusal for the run's error, and the
    /// caller stops the run with it.
    pub fn var(&mut self, name: &str) -> Result<Option<String>, EnvRefused> {
        // D96: `CARGO_MANIFEST_DIR` / `_PATH` from the package's mount row, the one fact the
        // sandbox serves its files by (seen_env.rs), never a value given apart from it.
        let row = self.package.row_var(name);
        let value = match self.package.env.get(name) {
            _ if row.is_some() => row,
            EnvAnswer::Set(value) => Some(value.to_owned()),
            EnvAnswer::Unset => None,
            EnvAnswer::Unknown => {
                let refused = EnvRefused { name: name.to_owned(), krate: self.package.env.crate_name().map(str::to_owned) };
                self.env_refused.get_or_insert_with(|| refused.clone());
                return Err(refused);
            }
        };
        self.record(format!("env:{name}"), value.as_deref().map(|it| digest(it.as_bytes())));
        Ok(value)
    }

    /// A `track_path` of the macro: the file's digest, recorded like an open.
    pub fn track_path(&mut self, path: &str) -> Result<(), Stop> {
        let Ok((rel, _)) = self.resolve_at(ROOT_FD, path.trim_start_matches('/').as_bytes(), RIGHT_PATH_OPEN, None)? else {
            return Ok(());
        };
        let bytes = self.package.files.bytes(&rel).map_err(|why| self.refuse(why))?;
        self.record(Self::subject("file", &rel), bytes.as_deref().map(digest));
        Ok(())
    }

    fn refuse(&mut self, why: String) -> Stop {
        let stop = Stop(why.clone());
        self.refused.get_or_insert((ProcLimit::Paths, why));
        stop
    }

    /// `path`, named from the directory descriptor `at` (`ROOT_FD` for `/`, or an open folder's
    /// descriptor), as a path from the served tree's root together with `at`'s inheriting rights:
    /// walks components in POSIX/WASI order so intermediate symlinks expand before `..` is
    /// applied; verifies `at` holds `required_right` (and, when `child_rights` is given, that
    /// requested base/inheriting rights do not exceed `at`'s inheriting rights); a path that
    /// leaves the tree, climbs above `/`, or passes an absolute path to a non-root descriptor is
    /// refused, naming it.
    fn resolve_at(&mut self, at: u32, path: &[u8], required_right: u64, child_rights: Option<(u64, u64)>) -> Answer<(PathBuf, u64)> {
        const MAX_SYMLINK_HOPS: u8 = 40;
        let mount = self.package.files.seen().mount();
        let mount_name = OsStr::new(mount.trim_start_matches('/'));
        let top = match &self.package.files {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                let root = if root.as_os_str().is_empty() { Path::new(".") } else { root.as_path() };
                fs::canonicalize(root).ok()
            }
            Files::Listed(_) | Files::Repo { .. } => None,
        };
        let mut parts: Vec<OsString> = Vec::new();
        let mut pending = [OsString::new(); 0].to_vec();
        let has_trailing_slash = path.ends_with(b"/");
        let (parent_inheriting, from_dir_fd, raw_shown) = if at == ROOT_FD {
            let Ok(text) = core::str::from_utf8(path) else {
                return Err(self.refuse(format!("named the path {:?}, which is not UTF-8", String::from_utf8_lossy(path))));
            };
            for part in text.split('/').rev() {
                if !part.is_empty() {
                    pending.push(OsString::from(part));
                }
            }
            let slash = if text.starts_with('/') { "" } else { "/" };
            (u64::MAX, false, format!("{slash}{text}"))
        } else {
            let slot = at.checked_sub(ROOT_FD + 1).and_then(|i| usize::try_from(i).ok());
            let (folder, rights_base, rights_inheriting) = match slot.and_then(|i| self.files.get(i)).and_then(Option::as_ref) {
                Some(Opened { rights_base, rights_inheriting, dir: Some((folder, _)), .. }) => (folder.as_path(), *rights_base, *rights_inheriting),
                Some(_) => return Ok(Err(Errno::NOTDIR)),
                None => return Ok(Err(Errno::BADF)),
            };
            if rights_base & required_right == 0 {
                return Ok(Err(Errno::NOTCAPABLE));
            }
            if let Some((req_base, req_inheriting)) = child_rights
                && ((req_base & !rights_inheriting) != 0 || (req_inheriting & !rights_inheriting) != 0)
            {
                return Ok(Err(Errno::NOTCAPABLE));
            }
            if path.starts_with(b"/") {
                let shown = OsStr::from_bytes(path).to_string_lossy();
                return Err(self.refuse(format!("named absolute path {shown} from a directory descriptor, outside {mount}, the tree the macro is served")));
            }
            if path.is_empty() {
                return Ok(Err(Errno::NOENT));
            }
            parts.push(mount_name.to_os_string());
            for comp in folder.components() {
                if let Component::Normal(seg) = comp {
                    parts.push(seg.to_os_string());
                }
            }
            for part in path.split(|&b| b == b'/').rev() {
                if !part.is_empty() {
                    pending.push(OsStr::from_bytes(part).to_os_string());
                }
            }
            let shown_dir = folder.to_string_lossy();
            let shown_path = OsStr::from_bytes(path).to_string_lossy();
            let shown = if shown_dir.is_empty() { format!("{mount}/{shown_path}") } else { format!("{mount}/{shown_dir}/{shown_path}") };
            (rights_inheriting, true, shown)
        };

        let mut hops: u8 = 0;
        let mut last_link: Option<PathBuf> = None;
        while let Some(seg) = pending.pop() {
            if seg.is_empty() || seg.as_os_str() == OsStr::new(".") {
                continue;
            }
            if seg.as_os_str() == OsStr::new("..") {
                if parts.len() == 1 && parts.first().map(OsString::as_os_str) == Some(mount_name) && (from_dir_fd || last_link.is_some()) {
                    let why = match &last_link {
                        Some(link) => format!("opened {mount}/{}, a link out of {mount}, the tree the macro is served", link.to_string_lossy()),
                        None => format!("named {raw_shown}, outside {mount}, the tree the macro is served, the only one it may read"),
                    };
                    return Err(self.refuse(why));
                }
                if parts.pop().is_none() {
                    return Err(self.refuse(format!("named {raw_shown:?}, which leaves the root")));
                }
                continue;
            }
            parts.push(seg);
            let is_intermediate = !pending.is_empty() || has_trailing_slash;
            if is_intermediate && parts.len() > 1 && parts.first().map(OsString::as_os_str) == Some(mount_name) {
                let mut cur_rel = PathBuf::new();
                for s in parts.iter().skip(1) {
                    cur_rel.push(s);
                }
                if let Some(top_dir) = &top {
                    let cur_disk = top_dir.join(&cur_rel);
                    match fs::symlink_metadata(&cur_disk) {
                        Ok(meta) => {
                            if meta.file_type().is_symlink() {
                                hops += 1;
                                if hops > MAX_SYMLINK_HOPS {
                                    let len = virtual_link_len(top_dir, mount, &cur_disk, meta.len());
                                    self.record(Self::subject("lstat", &cur_rel), Some(stat_digest(Filetype::SymbolicLink, len)));
                                    return Ok(Err(Errno::LOOP));
                                }
                                let Ok(target) = fs::read_link(&cur_disk) else {
                                    return Ok(Err(Errno::IO));
                                };
                                let link_shown = cur_rel.to_string_lossy().into_owned();
                                let Some((is_abs, norm)) = normalize_link_target(top_dir, &target) else {
                                    return Err(self.refuse(format!("opened {mount}/{link_shown}, a link out of {mount}, the tree the macro is served")));
                                };
                                self.record(Self::subject("link", &cur_rel), Some(link_target_digest(is_abs, &norm)));
                                last_link = Some(cur_rel);
                                parts.pop();
                                if is_abs {
                                    parts.truncate(1);
                                }
                                for part in norm.as_os_str().as_encoded_bytes().split(|&b| b == b'/').rev() {
                                    if !part.is_empty() {
                                        pending.push(OsStr::from_bytes(part).to_os_string());
                                    }
                                }
                            } else if !meta.file_type().is_dir() {
                                self.record(Self::subject("stat", &cur_rel), Some(stat_digest(Filetype::RegularFile, meta.len())));
                                return Ok(Err(Errno::NOTDIR));
                            }
                        }
                        Err(err) if err.kind() == ErrorKind::NotFound => {
                            self.record(Self::subject("lstat", &cur_rel), None);
                            return Ok(Err(Errno::NOENT));
                        }
                        Err(err) if err.kind() == ErrorKind::NotADirectory => return Ok(Err(Errno::NOTDIR)),
                        Err(_) => return Ok(Err(Errno::IO)),
                    }
                } else if matches!(&self.package.files, Files::Listed(_) | Files::Repo { .. }) {
                    match self.package.files.find(&cur_rel, true).map_err(|why| self.refuse(why))? {
                        Some(Found::Folder) => {}
                        Some(Found::File(size)) => {
                            self.record(Self::subject("stat", &cur_rel), Some(stat_digest(Filetype::RegularFile, size)));
                            return Ok(Err(Errno::NOTDIR));
                        }
                        None => {
                            self.record(Self::subject("lstat", &cur_rel), None);
                            return Ok(Err(Errno::NOENT));
                        }
                        Some(Found::Link(_) | Found::Loop) => return Ok(Err(Errno::LOOP)),
                    }
                }
            }
        }
        if parts.first().map(OsString::as_os_str) != Some(mount_name) {
            let why = match &last_link {
                Some(link) => format!("opened {mount}/{}, a link out of {mount}, the tree the macro is served", link.to_string_lossy()),
                None => format!("named {raw_shown}, outside {mount}, the tree the macro is served, the only one it may read"),
            };
            return Err(self.refuse(why));
        }
        let mut rel = PathBuf::new();
        for seg in parts.iter().skip(1) {
            rel.push(seg);
        }
        Ok(Ok((rel, parent_inheriting)))
    }

    /// What `rel` is in the package, refused when a link takes it out of the package.
    fn found(&mut self, rel: &Path, follow: bool) -> Result<Option<Found>, Stop> {
        self.package.files.find(rel, follow).map_err(|why| self.refuse(why))
    }

    fn opened(&mut self, fd: u32) -> Option<&mut Opened> {
        fd.checked_sub(ROOT_FD + 1).and_then(|at| self.files.get_mut(at as usize)).and_then(Option::as_mut)
    }

}

fn filestat(filetype: Filetype, size: u64) -> Filestat {
    Filestat { dev: 0, ino: 0, filetype, nlink: 1, size, atim: 0, mtim: 0, ctim: 0 }
}

impl System for Sandbox {
    fn args(&mut self) -> Result<(&[u8], usize), Stop> {
        Ok((&[], 0))
    }

    fn environ(&mut self) -> Result<(&[u8], usize), Stop> {
        // The variables are read one at a time (`getenv`); the list is empty, so a macro that
        // walks it reads nothing unrecorded.
        Ok((&[], 0))
    }

    fn clock_res(&mut self, _id: u32) -> Answer<u64> {
        Ok(Ok(1))
    }

    fn clock_time(&mut self, _id: u32, _fuel_left: Option<u64>) -> Answer<u64> {
        Ok(Ok(0))
    }

    fn random(&mut self, into: &mut [u8]) -> Result<(), Stop> {
        into.fill(0);
        Ok(())
    }

    fn write(&mut self, fd: u32, bytes: &[u8]) -> Answer<usize> {
        match fd {
            1 | 2 => Ok(Ok(bytes.len())),
            _ => Ok(Err(Errno::BADF)),
        }
    }

    fn read(&mut self, fd: u32, into: &mut [u8]) -> Answer<usize> {
        let Some(file) = self.opened(fd) else { return Ok(Err(Errno::BADF)) };
        if file.dir.is_some() {
            return Ok(Err(Errno::ISDIR));
        }
        let at = (file.pos as usize).min(file.bytes.len());
        let n = into.len().min(file.bytes.len() - at);
        into[..n].copy_from_slice(&file.bytes[at..at + n]);
        file.pos += n as u64;
        Ok(Ok(n))
    }

    fn fd_filetype(&mut self, fd: u32) -> Answer<Filetype> {
        Ok(match fd {
            0..=2 => Ok(Filetype::CharacterDevice),
            ROOT_FD => Ok(Filetype::Directory),
            _ => match self.opened(fd) {
                Some(file) if file.dir.is_some() => Ok(Filetype::Directory),
                Some(_) => Ok(Filetype::RegularFile),
                None => Err(Errno::BADF),
            },
        })
    }

    fn fd_fdstat(&mut self, fd: u32) -> Answer<Fdstat> {
        Ok(match fd {
            0..=2 => Ok(Fdstat { filetype: Filetype::CharacterDevice, rights_base: u64::MAX, rights_inheriting: u64::MAX }),
            ROOT_FD => Ok(Fdstat { filetype: Filetype::Directory, rights_base: u64::MAX, rights_inheriting: u64::MAX }),
            _ => match self.opened(fd) {
                Some(file) => Ok(Fdstat {
                    filetype: if file.dir.is_some() { Filetype::Directory } else { Filetype::RegularFile },
                    rights_base: file.rights_base,
                    rights_inheriting: file.rights_inheriting,
                }),
                None => Err(Errno::BADF),
            },
        })
    }

    fn set_fd_flags(&mut self, _fd: u32, _flags: u32) -> Answer<()> {
        Ok(Ok(()))
    }

    fn close(&mut self, fd: u32) -> Answer<()> {
        let slot = fd.checked_sub(ROOT_FD + 1).and_then(|at| self.files.get_mut(at as usize));
        Ok(match slot.and_then(Option::take) {
            Some(_) => Ok(()),
            None => Err(Errno::BADF),
        })
    }

    fn seek(&mut self, fd: u32, offset: i64, whence: u32) -> Answer<u64> {
        let Some(file) = self.opened(fd) else { return Ok(Err(Errno::BADF)) };
        let base = match whence {
            0 => 0,
            1 => file.pos as i64,
            2 => file.bytes.len() as i64,
            _ => return Ok(Err(Errno::INVAL)),
        };
        let Some(pos) = base.checked_add(offset).filter(|it| *it >= 0) else { return Ok(Err(Errno::INVAL)) };
        file.pos = pos as u64;
        Ok(Ok(file.pos))
    }

    fn fd_stat(&mut self, fd: u32) -> Answer<Filestat> {
        Ok(match fd {
            0..=2 => Ok(filestat(Filetype::CharacterDevice, 0)),
            ROOT_FD => Ok(filestat(Filetype::Directory, 0)),
            _ => match self.opened(fd) {
                Some(file) if file.dir.is_some() => Ok(filestat(Filetype::Directory, 0)),
                Some(file) => Ok(filestat(Filetype::RegularFile, file.bytes.len() as u64)),
                None => Err(Errno::BADF),
            },
        })
    }

    fn open(&mut self, at: u32, path: &[u8], how: Open) -> Answer<u32> {
        let (rel, parent_inheriting) = match self.resolve_at(at, path, RIGHT_PATH_OPEN, Some((how.rights_base, how.rights_inheriting)))? {
            Ok(resolved) => resolved,
            Err(errno) => return Ok(Err(errno)),
        };
        if how.create() || how.truncate() || how.write() || how.append() {
            return Ok(Err(Errno::ROFS));
        }
        let follow = how.follow() || path.ends_with(b"/");
        let Some(found) = self.found(&rel, follow)? else {
            let kind = if follow { "stat" } else { "lstat" };
            self.record(Self::subject(kind, &rel), None);
            return Ok(Err(Errno::NOENT));
        };
        let rights_base = how.rights_base & parent_inheriting;
        let rights_inheriting = how.rights_inheriting & parent_inheriting;
        let opened = match found {
            Found::Folder => {
                let (canon, entries) = self.package.files.listing(&rel).map_err(|why| self.refuse(why))?;
                self.record(Self::subject("dir", &rel), Some(listing_digest(&canon, &entries)));
                Opened { bytes: Vec::new(), pos: 0, rights_base, rights_inheriting, dir: Some((canon, entries)) }
            }
            Found::File(size) => {
                if how.directory() {
                    let kind = if follow { "stat" } else { "lstat" };
                    self.record(Self::subject(kind, &rel), Some(stat_digest(Filetype::RegularFile, size)));
                    return Ok(Err(Errno::NOTDIR));
                }
                let Some(bytes) = self.package.files.bytes(&rel).map_err(|why| self.refuse(why))? else {
                    let kind = if follow { "stat" } else { "lstat" };
                    self.record(Self::subject(kind, &rel), None);
                    return Ok(Err(Errno::IO));
                };
                self.record(Self::subject("file", &rel), Some(digest(&bytes)));
                Opened { bytes, pos: 0, rights_base, rights_inheriting, dir: None }
            }
            Found::Link(size) => {
                self.record(Self::subject("lstat", &rel), Some(stat_digest(Filetype::SymbolicLink, size)));
                return Ok(Err(Errno::LOOP));
            }
            Found::Loop => {
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::Unknown, 0)));
                return Ok(Err(Errno::LOOP));
            }
        };
        let slot = match self.files.iter().position(Option::is_none) {
            Some(slot) => slot,
            None => {
                self.files.push(None);
                self.files.len() - 1
            }
        };
        self.files[slot] = Some(opened);
        Ok(Ok(ROOT_FD + 1 + slot as u32))
    }

    fn path_stat(&mut self, at: u32, path: &[u8], follow: bool) -> Answer<Filestat> {
        let (rel, _) = match self.resolve_at(at, path, RIGHT_PATH_FILESTAT_GET, None)? {
            Ok(resolved) => resolved,
            Err(errno) => return Ok(Err(errno)),
        };
        if rel.as_os_str().is_empty() {
            return Ok(Ok(filestat(Filetype::Directory, 0)));
        }
        let follow = follow || path.ends_with(b"/");
        let found = match self.found(&rel, follow)? {
            Some(Found::Folder) => Some((Filetype::Directory, 0)),
            Some(Found::File(size)) => Some((Filetype::RegularFile, size)),
            Some(Found::Link(size)) => Some((Filetype::SymbolicLink, size)),
            Some(Found::Loop) => {
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::Unknown, 0)));
                return Ok(Err(Errno::LOOP));
            }
            None => None,
        };
        let kind = if follow { "stat" } else { "lstat" };
        self.record(Self::subject(kind, &rel), found.map(|(filetype, size)| stat_digest(filetype, size)));
        Ok(match found {
            Some((filetype, size)) => Ok(filestat(filetype, size)),
            None => Err(Errno::NOENT),
        })
    }

    fn readlink(&mut self, _at: u32, _path: &[u8]) -> Answer<&[u8]> {
        // A link is followed by the host, inside the workspace, never shown.
        Ok(Err(Errno::INVAL))
    }

    fn dir_entry(&mut self, fd: u32, cookie: u64) -> Answer<Option<Dirent<'_>>> {
        let Some(file) = self.opened(fd) else { return Ok(Err(Errno::BADF)) };
        let Some((_, entries)) = &file.dir else { return Ok(Err(Errno::NOTDIR)) };
        Ok(Ok(entries.get(cookie as usize).map(|(name, filetype)| Dirent { ino: 0, filetype: *filetype, name })))
    }

    fn poll_oneoff(&mut self) -> Stop {
        Stop("waited (`poll_oneoff`, as `thread::sleep` does), which an expansion may not".to_owned())
    }

    fn exit(&mut self, code: u32) -> Stop {
        Stop(format!("exited with code {code} (`std::process::exit`), which an expansion may not"))
    }
}

#[cfg(test)]
mod seen_tests {
    use std::path::PathBuf;
    use std::sync::Arc;

    use super::{Files, Package, Sandbox};
    use crate::package_env::PackageEnv;
    use crate::script_sandbox::ScriptRoot;

    /// D96 (3): a member's macro runs in `/workspace/<dir>` and opens its workspace's files by
    /// their path from the workspace's folder; `/package` is not its tree. A dependency's runs
    /// in `/package`. The cargo book: "CARGO_MANIFEST_DIR — The directory containing the
    /// manifest of your package." No macro runs (plan only). Expected line:
    /// `test sandbox::seen_tests::a_member_s_macro_runs_in_its_workspace_dir ... ok`.
    #[test]
    fn a_member_s_macro_runs_in_its_workspace_dir() {
        let root = ScriptRoot::member("crates/m").unwrap_or_else(|e| panic!("{e}"));
        let member = Package::new(Files::Member { workspace: PathBuf::from("/nonexistent-ws"), root }, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(member.cwd(), "/workspace/crates/m");
        let dependency = Package::new(
            Files::Listed(Arc::from([(String::from("src/lib.rs"), super::ListedBytes::Static(b""))])),
            PackageEnv::default(),
        )
        .unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(dependency.cwd(), "/package");
        let mut sandbox = Sandbox::new(Arc::new(member));
        assert_eq!(
            sandbox.resolve_at(blaze_wasi::ROOT_FD, b"/workspace/crates/m/Cargo.toml", super::RIGHT_PATH_OPEN, None).ok().and_then(Result::ok).map(|(p, _)| p),
            Some(PathBuf::from("crates/m/Cargo.toml"))
        );
        assert_eq!(
            sandbox.resolve_at(blaze_wasi::ROOT_FD, b"workspace/Cargo.toml", super::RIGHT_PATH_OPEN, None).ok().and_then(Result::ok).map(|(p, _)| p),
            Some(PathBuf::from("Cargo.toml"))
        );
        assert!(sandbox.resolve_at(blaze_wasi::ROOT_FD, b"/package/Cargo.toml", super::RIGHT_PATH_OPEN, None).is_err(), "a member's macro is not served /package");
        let mut dep = Sandbox::new(Arc::new(dependency));
        assert_eq!(
            dep.resolve_at(blaze_wasi::ROOT_FD, b"/package/src/lib.rs", super::RIGHT_PATH_OPEN, None).ok().and_then(Result::ok).map(|(p, _)| p),
            Some(PathBuf::from("src/lib.rs"))
        );
        assert!(dep.resolve_at(blaze_wasi::ROOT_FD, b"/workspace/x", super::RIGHT_PATH_OPEN, None).is_err());

        // Package-local submodules in `Files::Listed` appear as directories in parent listings
        // and fail closed on find/bytes/listing.
        let oid = [0xcd; 20];
        let with_sub = Files::Listed(Arc::from([
            (String::from("Cargo.toml"), super::ListedBytes::Static(b"[package]\n")),
            (String::from("v8"), super::ListedBytes::Submodule(oid)),
        ]));
        assert!(with_sub.bytes(std::path::Path::new("Cargo.toml")).expect("manifest").is_some());
        let (_, root_list) = with_sub.listing(std::path::Path::new("")).expect("root listing");
        assert!(root_list.iter().any(|(name, ft)| name.as_slice() == b"v8" && *ft == blaze_wasi::Filetype::Directory));
        for bad in ["v8", "v8/include/v8.h"] {
            let bad_p = std::path::Path::new(bad);
            assert!(with_sub.find(bad_p, true).is_err(), "{bad} find must fail closed");
            assert!(with_sub.find(bad_p, false).is_err(), "{bad} lstat find must fail closed");
            assert!(with_sub.bytes(bad_p).is_err(), "{bad} bytes must fail closed");
            assert!(with_sub.listing(bad_p).is_err(), "{bad} listing must fail closed");
        }
        let sub_pkg = Package::new(with_sub, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}"));
        assert!(super::answer_now(&sub_pkg, "file:v8/include/v8.h").is_err(), "answer_now file must propagate submodule refusal");
        assert!(super::answer_now(&sub_pkg, "dir:v8").is_err(), "answer_now dir must propagate submodule refusal");
        assert!(super::answer_now(&sub_pkg, "stat:v8").is_err(), "answer_now stat must propagate submodule refusal");
        assert!(super::answer_now(&sub_pkg, "lstat:v8").is_err(), "answer_now lstat must propagate submodule refusal");
    }

    /// MX (2026-11-17): every proc-macro call written in a workspace member at a non-empty dir
    /// was refused, `Limit(Paths)` (port27/mini/serde: `crates/app` deriving `Serialize`; tempo:
    /// 321 call groups), while the same crate as a root package expanded. The command serves a
    /// member's workspace from the checkout as `FetchEnv::checkout` names it, `""` when blaze
    /// runs in the workspace's root (blaze-cli proc_callers.rs `shown`), and the shim, at each
    /// call, enters `CARGO_MANIFEST_DIR` (`std::env::set_current_dir("/workspace/<dir>")`, which
    /// wasi-libc's `chdir` asks as `path_filestat_get(root fd, "workspace/<dir>")`). For dir `""`
    /// that stat is the tree's root and asks no file; for `crates/app` it asked `Files::real`,
    /// whose `canonicalize("")` is `ENOENT`: refused. The Reference, "Procedural Macros": a proc
    /// macro is run on the crate that invokes it; cargo's `CARGO_MANIFEST_DIR` is "the directory
    /// containing the manifest of your package", wherever the package is in its workspace.
    ///
    /// Here the workspace is `""` as the command gives it: cargo runs a test in its package's
    /// folder (crates/blaze-proc-macro), so the member is its `src`. The shim's calls, in order:
    /// the stat of the member's folder, an open of a file the macro names relative to it (as
    /// wasi-libc joins it to its cwd), a stat of the member's folder by its absolute path.
    /// CONTROLS: a path above the workspace is still refused by name, as the macro wrote it;
    /// with `Files::real`'s `""` arm taken out the first assertion fails with "cannot be
    /// resolved". Expected line:
    /// `test sandbox::seen_tests::a_member_of_a_checkout_named_here_is_entered_and_read ... ok`.
    #[test]
    fn a_member_of_a_checkout_named_here_is_entered_and_read() {
        use blaze_wasi::{Filetype, Open, ROOT_FD, System};
        let root = ScriptRoot::member("src").unwrap_or_else(|e| panic!("{e}"));
        let member = Package::new(Files::Member { workspace: PathBuf::new(), root }, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(member.cwd(), "/workspace/src");
        let mut sandbox = Sandbox::new(Arc::new(member));
        let entered = sandbox.path_stat(ROOT_FD, b"workspace/src", true);
        assert!(
            matches!(&entered, Ok(Ok(stat)) if stat.filetype == Filetype::Directory),
            "the shim's chdir into the member's folder: {:?}, refused {:?}",
            entered.as_ref().map_err(|stop| &stop.0).map(|it| it.as_ref().map(|s| s.filetype)),
            sandbox.refused
        );
        let how = Open { dirflags: 1, oflags: 0, rights_base: 1 << 1, rights_inheriting: 0, fdflags: 0 };
        let fd = sandbox.open(ROOT_FD, b"workspace/src/sandbox.rs", how);
        let Ok(Ok(fd)) = fd else { panic!("the member's file: {:?}, refused {:?}", fd.map_err(|stop| stop.0), sandbox.refused) };
        let mut head = [0u8; 3];
        assert!(matches!(sandbox.read(fd, &mut head), Ok(Ok(3))));
        assert_eq!(&head, b"//!", "the member's own file is read");
        assert!(matches!(sandbox.path_stat(ROOT_FD, b"/workspace/src", true), Ok(Ok(_))));
        assert!(sandbox.refused.is_none(), "{:?}", sandbox.refused);
        // The controls: climbing out of the workspace is refused, naming the path as written.
        let above = sandbox.path_stat(ROOT_FD, b"/workspace/../etc/passwd", true);
        let Err(stop) = above else { panic!("a path above the workspace was answered") };
        assert!(stop.0.contains("/workspace/../etc/passwd") && stop.0.contains("outside /workspace"), "{}", stop.0);
        assert!(!stop.0.contains(env!("CARGO_MANIFEST_DIR")), "the words hold no path of this machine: {}", stop.0);
    }
}

#[cfg(test)]
mod dir_fd_tests {
    use std::path::PathBuf;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU32, Ordering};

    use blaze_expand::ProcLimit;
    use blaze_wasi::{Errno, Filetype, Open, ROOT_FD, System};

    use super::{Files, ListedBytes, Package, RIGHT_PATH_FILESTAT_GET, RIGHT_PATH_OPEN, Sandbox, answer_now};
    use crate::package_env::PackageEnv;
    use crate::script_sandbox::ScriptRoot;

    const RIGHT_FD_READ: u64 = 1 << 1;
    const RIGHT_FD_READDIR: u64 = 1 << 14;
    const READ_ONLY: Open = Open {
        dirflags: 1,
        oflags: 0,
        rights_base: RIGHT_FD_READ | RIGHT_PATH_OPEN | RIGHT_FD_READDIR | RIGHT_PATH_FILESTAT_GET,
        rights_inheriting: u64::MAX,
        fdflags: 0,
    };
    const WRITE_ONLY: Open = Open { dirflags: 1, oflags: 1, rights_base: 1 << 6, rights_inheriting: 0, fdflags: 0 };

    fn read_all(sandbox: &mut Sandbox, fd: u32) -> Vec<u8> {
        let mut out = Vec::new();
        let mut buf = [0u8; 64];
        loop {
            match sandbox.read(fd, &mut buf) {
                Ok(Ok(0)) => return out,
                Ok(Ok(n)) => out.extend_from_slice(&buf[..n]),
                other => panic!("unexpected read result: {other:?}"),
            }
        }
    }

    fn collect_dir_entries(sandbox: &mut Sandbox, fd: u32) -> Vec<(Vec<u8>, Filetype)> {
        let mut out = Vec::new();
        let mut cookie = 0u64;
        loop {
            match sandbox.dir_entry(fd, cookie) {
                Ok(Ok(Some(ent))) => {
                    out.push((ent.name.to_vec(), ent.filetype));
                    cookie += 1;
                }
                Ok(Ok(None)) => return out,
                Ok(Err(errno)) => panic!("unexpected dir_entry errno: {errno:?}"),
                Err(stop) => panic!("unexpected dir_entry stop: {stop}"),
            }
        }
    }

    struct TempTree {
        base: PathBuf,
        ws: PathBuf,
    }

    impl Drop for TempTree {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.base);
        }
    }

    fn make_workspace(tag: &str) -> TempTree {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let n = COUNT.fetch_add(1, Ordering::Relaxed);
        let base = std::env::temp_dir().join(format!("blaze-sandbox-dirfd-{}-{tag}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let ws = base.join("ws");
        std::fs::create_dir_all(base.join("outside")).expect("outside dir");
        std::fs::write(base.join("outside/secret.txt"), b"top-secret").expect("outside file");
        for (rel, content) in [
            ("Cargo.toml", b"[workspace]\nmembers = [\"crates/m\"]\n".as_slice()),
            ("crates/m/Cargo.toml", b"[package]\nname = \"m\"\n".as_slice()),
            ("crates/m/parts/a.rs", b"pub fn a() {}\n".as_slice()),
            ("crates/m/parts/sub/b.rs", b"pub fn b() {}\n".as_slice()),
            ("crates/m/parts/sub/deep/c.rs", b"pub fn c() {}\n".as_slice()),
        ] {
            let at = ws.join(rel);
            std::fs::create_dir_all(at.parent().expect("parent")).expect("dir");
            std::fs::write(&at, content).expect("file");
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            symlink("sub/b.rs", ws.join("crates/m/parts/inside_link")).expect("inside symlink");
            symlink("../../../../outside/secret.txt", ws.join("crates/m/parts/escape")).expect("escape symlink");
        }
        TempTree { base, ws }
    }

    fn member_sandbox(tree: &TempTree) -> (Arc<Package>, Sandbox) {
        let root = ScriptRoot::member("crates/m").unwrap_or_else(|e| panic!("{e}"));
        let pkg = Arc::new(
            Package::new(Files::Member { workspace: tree.ws.clone(), root }, PackageEnv::default())
                .unwrap_or_else(|e| panic!("{e}")),
        );
        let sandbox = Sandbox::new(Arc::clone(&pkg));
        (pkg, sandbox)
    }

    /// Positive: open a directory via `ROOT_FD`, iterate `fd_readdir`, then call `path_stat` and
    /// `open` relative to the opened dir fd on a child file and nested subdirectories
    /// (`dir_fd -> sub_fd -> deep_fd -> c.rs`), verifying bytes AND Rule 21 recorded read parity.
    #[test]
    fn dir_fd_readdir_stat_and_nested_open_record_normalized_reads() {
        let tree = make_workspace("pos");
        let (pkg, mut sandbox) = member_sandbox(&tree);

        let dir_fd = sandbox
            .open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY)
            .expect("not stopped")
            .expect("parts dir opens");
        let entries = collect_dir_entries(&mut sandbox, dir_fd);
        assert!(entries.iter().any(|(name, ft)| name.as_slice() == b"a.rs" && *ft == Filetype::RegularFile));
        assert!(entries.iter().any(|(name, ft)| name.as_slice() == b"sub" && *ft == Filetype::Directory));

        // Child file: path_stat + open relative to dir_fd
        let a_stat = sandbox.path_stat(dir_fd, b"a.rs", false).expect("not stopped").expect("a.rs stat");
        assert_eq!(a_stat.filetype, Filetype::RegularFile);
        assert_eq!(a_stat.size, b"pub fn a() {}\n".len() as u64);
        let a_fd = sandbox.open(dir_fd, b"a.rs", READ_ONLY).expect("not stopped").expect("a.rs open");
        assert_eq!(read_all(&mut sandbox, a_fd), b"pub fn a() {}\n");

        // Nested subdir: dir_fd -> sub_fd -> b.rs AND sub_fd -> deep_fd -> c.rs
        let sub_stat = sandbox.path_stat(dir_fd, b"sub", false).expect("not stopped").expect("sub stat");
        assert_eq!(sub_stat.filetype, Filetype::Directory);
        let sub_fd = sandbox.open(dir_fd, b"sub", READ_ONLY).expect("not stopped").expect("sub open");
        let sub_entries = collect_dir_entries(&mut sandbox, sub_fd);
        assert_eq!(sub_entries, vec![(b"b.rs".to_vec(), Filetype::RegularFile), (b"deep".to_vec(), Filetype::Directory)]);

        let b_fd = sandbox.open(sub_fd, b"b.rs", READ_ONLY).expect("not stopped").expect("b.rs open");
        assert_eq!(read_all(&mut sandbox, b_fd), b"pub fn b() {}\n");

        let deep_fd = sandbox.open(sub_fd, b"deep", READ_ONLY).expect("not stopped").expect("deep open");
        let c_stat = sandbox.path_stat(deep_fd, b"c.rs", true).expect("not stopped").expect("c.rs stat");
        assert_eq!(c_stat.filetype, Filetype::RegularFile);
        assert_eq!(c_stat.size, b"pub fn c() {}\n".len() as u64);
        let c_fd = sandbox.open(deep_fd, b"c.rs", READ_ONLY).expect("not stopped").expect("c.rs open");
        assert_eq!(read_all(&mut sandbox, c_fd), b"pub fn c() {}\n");

        // Inside-workspace symlink relative to dir_fd succeeds and records normalized path.
        #[cfg(unix)]
        {
            let link_fd = sandbox.open(dir_fd, b"inside_link", READ_ONLY).expect("not stopped").expect("inside symlink");
            assert_eq!(read_all(&mut sandbox, link_fd), b"pub fn b() {}\n");
        }

        // Absent child file/stat relative to dir_fd returns ENOENT and records type-sensitive absence.
        assert_eq!(sandbox.open(dir_fd, b"missing.rs", READ_ONLY).expect("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.path_stat(dir_fd, b"missing_stat.rs", true).expect("not stopped"), Err(Errno::NOENT));

        // Normalized read tracking and Rule 21 `answer_now` parity.
        let subjects: Vec<&str> = sandbox.reads.iter().map(|r| r.subject.as_str()).collect();
        for expected in [
            "dir:crates/m/parts",
            "lstat:crates/m/parts/a.rs",
            "file:crates/m/parts/a.rs",
            "lstat:crates/m/parts/sub",
            "dir:crates/m/parts/sub",
            "file:crates/m/parts/sub/b.rs",
            "dir:crates/m/parts/sub/deep",
            "stat:crates/m/parts/sub/deep/c.rs",
            "file:crates/m/parts/sub/deep/c.rs",
            "stat:crates/m/parts/missing.rs",
            "stat:crates/m/parts/missing_stat.rs",
        ] {
            assert!(subjects.contains(&expected), "missing recorded read {expected:?} in {subjects:?}");
        }
        for read in &sandbox.reads {
            assert_eq!(
                answer_now(&pkg, &read.subject),
                Ok(read.digest),
                "answer_now parity mismatch for {}",
                read.subject
            );
        }
        assert!(sandbox.refused.is_none(), "{:?}", sandbox.refused);
    }

    /// Positive: opening `"."` at the mount root (via `ROOT_FD` and via an open root dir fd where
    /// `folder` is empty) and relative to a subdirectory fd works cleanly on `Files::Listed`,
    /// while `open(ROOT_FD, b".")` stays refused (outside `/package`).
    #[test]
    fn dot_open_and_stat_work_at_mount_root_and_subdir_fd() {
        let listed = Files::Listed(Arc::from([
            (String::from("Cargo.toml"), ListedBytes::Static(b"[package]\nname = \"dep\"\n")),
            (String::from("src/lib.rs"), ListedBytes::Static(b"pub mod sub;\n")),
            (String::from("src/sub/mod.rs"), ListedBytes::Static(b"pub const X: u32 = 1;\n")),
        ]));
        let pkg = Arc::new(Package::new(listed, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}")));
        let mut sandbox = Sandbox::new(Arc::clone(&pkg));

        // Opening `/package/.` via ROOT_FD opens the package root (folder == "").
        let root_fd = sandbox.open(ROOT_FD, b"/package/.", READ_ONLY).expect("not stopped").expect("package/. opens");
        let root_entries = collect_dir_entries(&mut sandbox, root_fd);
        assert_eq!(
            root_entries,
            vec![(b"Cargo.toml".to_vec(), Filetype::RegularFile), (b"src".to_vec(), Filetype::Directory)]
        );

        // Opening and statting "." relative to the root dir fd (empty folder).
        let dot_root_fd = sandbox.open(root_fd, b".", READ_ONLY).expect("not stopped").expect("root_fd . opens");
        assert_eq!(collect_dir_entries(&mut sandbox, dot_root_fd), root_entries);
        let dot_root_stat = sandbox.path_stat(root_fd, b".", true).expect("not stopped").expect("root_fd . stat");
        assert_eq!(dot_root_stat.filetype, Filetype::Directory);

        let manifest_fd = sandbox.open(root_fd, b"Cargo.toml", READ_ONLY).expect("not stopped").expect("Cargo.toml");
        assert_eq!(read_all(&mut sandbox, manifest_fd), b"[package]\nname = \"dep\"\n");

        // Opening and statting "." relative to a subdirectory fd, plus nested traversal.
        let src_fd = sandbox.open(root_fd, b"src", READ_ONLY).expect("not stopped").expect("src opens");
        let dot_src_fd = sandbox.open(src_fd, b".", READ_ONLY).expect("not stopped").expect("src_fd . opens");
        assert_eq!(
            collect_dir_entries(&mut sandbox, dot_src_fd),
            vec![(b"lib.rs".to_vec(), Filetype::RegularFile), (b"sub".to_vec(), Filetype::Directory)]
        );
        let dot_src_stat = sandbox.path_stat(src_fd, b".", true).expect("not stopped").expect("src_fd . stat");
        assert_eq!(dot_src_stat.filetype, Filetype::Directory);

        let sub_fd = sandbox.open(src_fd, b"sub", READ_ONLY).expect("not stopped").expect("sub opens");
        let mod_fd = sandbox.open(sub_fd, b"mod.rs", READ_ONLY).expect("not stopped").expect("mod.rs opens");
        assert_eq!(read_all(&mut sandbox, mod_fd), b"pub const X: u32 = 1;\n");

        // `answer_now` parity for all recorded reads.
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Control: `ROOT_FD` itself is `/`, outside `/package`, so `open(ROOT_FD, b".")` stays refused.
        let Err(stop) = sandbox.open(ROOT_FD, b".", READ_ONLY) else {
            panic!("opening `/` via ROOT_FD `.` must be refused");
        };
        assert!(stop.0.contains("outside /package"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Negative security controls: invalid/closed fd (`BADF`), regular file fd (`NOTDIR`),
    /// empty path (`NOENT`), write flags (`ROFS`), `..` traversal outside workspace, absolute
    /// path via subdir fd, and symlink inside subdir pointing outside workspace are all blocked.
    #[test]
    fn dir_fd_negative_security_controls() {
        let tree = make_workspace("neg");
        let ws_str = tree.ws.to_string_lossy().into_owned();

        // 1. Invalid, stdio, and closed fds -> Errno::BADF; regular file fd -> Errno::NOTDIR;
        //    empty path -> Errno::NOENT; write flags -> Errno::ROFS.
        {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            for bad_fd in [0, 1, 2, 99] {
                assert_eq!(sandbox.open(bad_fd, b"a.rs", READ_ONLY).expect("not stopped"), Err(Errno::BADF));
                assert_eq!(sandbox.path_stat(bad_fd, b"a.rs", true).expect("not stopped"), Err(Errno::BADF));
            }
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let file_fd = sandbox.open(dir_fd, b"a.rs", READ_ONLY).expect("not stopped").expect("file");

            // Regular file fd used as dir fd -> NOTDIR.
            assert_eq!(sandbox.open(file_fd, b"b.rs", READ_ONLY).expect("not stopped"), Err(Errno::NOTDIR));
            assert_eq!(sandbox.path_stat(file_fd, b"b.rs", true).expect("not stopped"), Err(Errno::NOTDIR));

            // Empty path on dir fd -> NOENT; write flags on dir fd -> ROFS.
            assert_eq!(sandbox.open(dir_fd, b"", READ_ONLY).expect("not stopped"), Err(Errno::NOENT));
            assert_eq!(sandbox.path_stat(dir_fd, b"", true).expect("not stopped"), Err(Errno::NOENT));
            assert_eq!(sandbox.open(dir_fd, b"a.rs", WRITE_ONLY).expect("not stopped"), Err(Errno::ROFS));

            // Closed dir fd -> BADF.
            assert_eq!(sandbox.close(dir_fd).expect("not stopped"), Ok(()));
            assert_eq!(sandbox.open(dir_fd, b"a.rs", READ_ONLY).expect("not stopped"), Err(Errno::BADF));
            assert_eq!(sandbox.path_stat(dir_fd, b"a.rs", true).expect("not stopped"), Err(Errno::BADF));
            assert!(sandbox.refused.is_none());
        }

        // 2. Path traversal (`..`) escaping `/workspace` via subdir fd -> refused with ProcLimit::Paths.
        for escape_path in [b"../../../../outside/secret.txt".as_slice(), b"../../../../../../../etc/passwd".as_slice()] {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let Err(open_stop) = sandbox.open(dir_fd, escape_path, READ_ONLY) else {
                panic!("traversal open {:?} must be refused", std::str::from_utf8(escape_path));
            };
            assert!(!open_stop.0.contains(&ws_str), "must not leak host path: {}", open_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let Err(stat_stop) = sandbox.path_stat(dir_fd, escape_path, true) else {
                panic!("traversal stat {:?} must be refused", std::str::from_utf8(escape_path));
            };
            assert!(!stat_stop.0.contains(&ws_str), "must not leak host path: {}", stat_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }

        // 3. Traversal escaping `/workspace` from root dir fd (`folder == ""`) -> refused.
        {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let root_dir_fd = sandbox.open(ROOT_FD, b"/workspace", READ_ONLY).expect("not stopped").expect("ws root");
            let Err(stop) = sandbox.open(root_dir_fd, b"../outside/secret.txt", READ_ONLY) else {
                panic!("root dir fd `..` escape must be refused");
            };
            assert!(stop.0.contains("outside /workspace"), "{}", stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }

        // 4. Absolute paths via subdir fd -> refused (even if pointing under `/workspace`).
        for abs_path in [b"/etc/passwd".as_slice(), b"/workspace/crates/m/parts/a.rs".as_slice()] {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let Err(open_stop) = sandbox.open(dir_fd, abs_path, READ_ONLY) else {
                panic!("absolute open {:?} via dir_fd must be refused", std::str::from_utf8(abs_path));
            };
            assert!(open_stop.0.contains("absolute path"), "{}", open_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let Err(stat_stop) = sandbox.path_stat(dir_fd, abs_path, true) else {
                panic!("absolute stat {:?} via dir_fd must be refused", std::str::from_utf8(abs_path));
            };
            assert!(stat_stop.0.contains("absolute path"), "{}", stat_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }

        // 5. Symlink inside subdir pointing outside workspace accessed via subdir fd:
        //    `open` and `path_stat(..., follow=true)` are refused; `path_stat(..., follow=false)`
        //    preserves final-component symlink metadata without dereferencing the target.
        #[cfg(unix)]
        {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let Err(stat_stop) = sandbox.path_stat(dir_fd, b"escape", true) else {
                panic!("symlink escape stat (follow=true) must be refused");
            };
            assert!(stat_stop.0.contains("a link out of /workspace"), "{}", stat_stop.0);
            assert!(!stat_stop.0.contains(&ws_str), "must not leak host path: {}", stat_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let lstat = sandbox.path_stat(dir_fd, b"escape", false).expect("lstat does not dereference target").expect("symlink exists");
            assert_eq!(lstat.filetype, Filetype::SymbolicLink);
            assert_eq!(lstat.size, b"../../../../outside/secret.txt".len() as u64, "WASI lstat size is target pathname byte length");

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let Err(open_stop) = sandbox.open(dir_fd, b"escape", READ_ONLY) else {
                panic!("symlink escape open must be refused");
            };
            assert!(open_stop.0.contains("a link out of /workspace"), "{}", open_stop.0);
            assert!(!open_stop.0.contains(&ws_str), "must not leak host path: {}", open_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }
    }

    /// Codex P1: an absent `open` (via `ROOT_FD` or via dir-fd) records a type-sensitive `stat:`
    /// read so that when the absent path later becomes a directory (or file), `answer_now` changes
    /// and invalidates any cached expansion. Likewise `O_DIRECTORY` on a regular file (`NOTDIR`)
    /// records a type-sensitive `stat:` read that changes if replaced by a directory.
    #[test]
    fn absent_open_and_notdir_record_type_sensitive_reads_that_invalidate_on_dir_creation() {
        let tree = make_workspace("absent_becomes_dir");
        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        // Probe absent paths via both dir-fd and ROOT_FD.
        assert_eq!(sandbox.open(dir_fd, b"future_dir", READ_ONLY).expect("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.open(ROOT_FD, b"/workspace/crates/m/parts/future_root_dir", READ_ONLY).expect("not stopped"), Err(Errno::NOENT));

        // Probe regular file with O_DIRECTORY -> NOTDIR.
        let dir_only = Open { dirflags: 1, oflags: 2, rights_base: 1 << 1, rights_inheriting: 0, fdflags: 0 };
        assert_eq!(sandbox.open(dir_fd, b"a.rs", dir_only).expect("not stopped"), Err(Errno::NOTDIR));

        let future_dir_read = sandbox.reads.iter().find(|r| r.subject == "stat:crates/m/parts/future_dir").expect("stat read for dir-fd absent open").clone();
        let future_root_read = sandbox.reads.iter().find(|r| r.subject == "stat:crates/m/parts/future_root_dir").expect("stat read for ROOT_FD absent open").clone();
        let notdir_read = sandbox.reads.iter().find(|r| r.subject == "stat:crates/m/parts/a.rs").expect("stat read for NOTDIR open").clone();
        assert_eq!(future_dir_read.digest, None);
        assert_eq!(future_root_read.digest, None);
        assert!(notdir_read.digest.is_some());
        assert_eq!(answer_now(&pkg, &future_dir_read.subject), Ok(None));
        assert_eq!(answer_now(&pkg, &future_root_read.subject), Ok(None));
        assert_eq!(answer_now(&pkg, &notdir_read.subject), Ok(notdir_read.digest));

        // Turn both absent paths into directories, and replace `a.rs` with a directory.
        std::fs::create_dir(tree.ws.join("crates/m/parts/future_dir")).expect("create future_dir");
        std::fs::create_dir(tree.ws.join("crates/m/parts/future_root_dir")).expect("create future_root_dir");
        std::fs::remove_file(tree.ws.join("crates/m/parts/a.rs")).expect("remove a.rs");
        std::fs::create_dir(tree.ws.join("crates/m/parts/a.rs")).expect("dir at a.rs");

        // Every recorded read must now disagree with `answer_now` (cache invalidation!).
        assert_ne!(answer_now(&pkg, &future_dir_read.subject), Ok(future_dir_read.digest), "absent dir-fd open must invalidate when path becomes a directory");
        assert_ne!(answer_now(&pkg, &future_root_read.subject), Ok(future_root_read.digest), "absent ROOT_FD open must invalidate when path becomes a directory");
        assert_ne!(answer_now(&pkg, &notdir_read.subject), Ok(notdir_read.digest), "NOTDIR open must invalidate when file becomes a directory");
    }

    /// Codex P2 (symlink dir-fd `..` resolution): opening a directory through an in-tree symlink
    /// `alias -> real/sub` stores the canonical in-tree target `crates/m/real/sub` on the opened
    /// dir fd, so `../sibling.txt` resolves to `crates/m/real/sibling.txt` (NOT `crates/m/sibling.txt`),
    /// retargeting `alias` invalidates the `dir:` digest even if the entries are identical, and
    /// `..` climbing out of `/workspace` is still refused.
    #[cfg(unix)]
    #[test]
    fn symlink_dir_fd_resolves_dotdot_from_canonical_target_and_blocks_escapes() {
        use std::os::unix::fs::symlink;

        let tree = make_workspace("symlink_dirfd");
        let m = tree.ws.join("crates/m");
        std::fs::create_dir_all(m.join("real/sub")).expect("real/sub");
        std::fs::create_dir_all(m.join("other/sub")).expect("other/sub");
        std::fs::write(m.join("real/sub/item.rs"), b"real item").expect("real item");
        std::fs::write(m.join("other/sub/item.rs"), b"other item").expect("other item");
        std::fs::write(m.join("real/sibling.txt"), b"from-real-sibling").expect("real sibling");
        std::fs::write(m.join("sibling.txt"), b"from-wrong-lexical-sibling").expect("lexical sibling");
        symlink("real/sub", m.join("alias")).expect("alias symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let alias_fd = sandbox
            .open(ROOT_FD, b"/workspace/crates/m/alias", READ_ONLY)
            .expect("not stopped")
            .expect("alias dir opens");

        // `../sibling.txt` relative to `alias` (`-> real/sub`) must read `real/sibling.txt`, NOT `sibling.txt`.
        let sib_fd = sandbox.open(alias_fd, b"../sibling.txt", READ_ONLY).expect("not stopped").expect("../sibling.txt opens");
        assert_eq!(read_all(&mut sandbox, sib_fd), b"from-real-sibling");
        assert!(
            sandbox.reads.iter().any(|r| r.subject == "file:crates/m/real/sibling.txt"),
            "read key must record resolved target path, got {:?}",
            sandbox.reads
        );
        assert!(
            !sandbox.reads.iter().any(|r| r.subject == "file:crates/m/sibling.txt"),
            "must not read lexical sibling"
        );
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Retargeting `alias` to `other/sub` (which has the exact same entry name `item.rs`!)
        // must still change `answer_now("dir:crates/m/alias")` so cached expansions invalidate.
        let alias_dir_read = sandbox.reads.iter().find(|r| r.subject == "dir:crates/m/alias").expect("dir read").clone();
        std::fs::remove_file(m.join("alias")).expect("unlink alias");
        symlink("other/sub", m.join("alias")).expect("retarget alias");
        assert_ne!(
            answer_now(&pkg, &alias_dir_read.subject),
            Ok(alias_dir_read.digest),
            "retargeting directory symlink must invalidate dir read even when listings match"
        );

        // Escape control: climbing past `/workspace` via `alias_fd` (canonical depth 4:
        // `crates/m/real/sub`) is still refused.
        let Err(stop) = sandbox.open(alias_fd, b"../../../../../outside/secret.txt", READ_ONLY) else {
            panic!("escape via symlink dir fd must be refused");
        };
        assert!(stop.0.contains("outside /workspace"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Codex P2 (`follow=false` on `path_stat`): `path_stat(..., follow=false)` preserves
    /// final-component `Filetype::SymbolicLink` for directory symlinks and dangling symlinks
    /// (both via `ROOT_FD` and via dir-fd), while `follow=true` follows directory symlinks to
    /// `Directory`, reports `NOENT` for dangling symlinks, and refuses out-of-tree targets.
    /// Intermediate directory symlinks escaping the tree are refused even when `follow=false`.
    #[cfg(unix)]
    #[test]
    fn path_stat_honors_no_follow_for_dir_and_dangling_symlinks_and_blocks_intermediate_escapes() {
        use std::os::unix::fs::symlink;

        let tree = make_workspace("nofollow");
        let ws_str = tree.ws.to_string_lossy().into_owned();
        let parts = tree.ws.join("crates/m/parts");
        symlink("sub", parts.join("dir_link")).expect("dir symlink");
        symlink("does_not_exist", parts.join("dangling")).expect("dangling symlink");
        symlink("../../../../outside", parts.join("out_dir_link")).expect("out-of-tree dir symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        // `fd_readdir` listing also reports symlinks as `SymbolicLink`, not `Directory`/`RegularFile`.
        let entries = collect_dir_entries(&mut sandbox, dir_fd);
        assert!(entries.iter().any(|(n, ft)| n.as_slice() == b"dir_link" && *ft == Filetype::SymbolicLink), "{entries:?}");
        assert!(entries.iter().any(|(n, ft)| n.as_slice() == b"dangling" && *ft == Filetype::SymbolicLink), "{entries:?}");

        // Directory symlink: follow=false -> SymbolicLink (`lstat:`), follow=true -> Directory (`stat:`).
        let lstat_dir = sandbox.path_stat(dir_fd, b"dir_link", false).expect("not stopped").expect("dir_link lstat");
        assert_eq!(lstat_dir.filetype, Filetype::SymbolicLink);
        let stat_dir = sandbox.path_stat(dir_fd, b"dir_link", true).expect("not stopped").expect("dir_link stat");
        assert_eq!(stat_dir.filetype, Filetype::Directory);
        // Same via ROOT_FD.
        let root_lstat_dir = sandbox.path_stat(ROOT_FD, b"/workspace/crates/m/parts/dir_link", false).expect("not stopped").expect("root dir_link lstat");
        assert_eq!(root_lstat_dir.filetype, Filetype::SymbolicLink);

        // Dangling symlink: follow=false -> SymbolicLink (`lstat:`), follow=true -> NOENT (`stat:`).
        let lstat_dangling = sandbox.path_stat(dir_fd, b"dangling", false).expect("not stopped").expect("dangling lstat");
        assert_eq!(lstat_dangling.filetype, Filetype::SymbolicLink);
        assert_eq!(sandbox.path_stat(dir_fd, b"dangling", true).expect("not stopped"), Err(Errno::NOENT));

        // Verify both `lstat:` and `stat:` subjects are recorded and match `answer_now`.
        let subjects: Vec<&str> = sandbox.reads.iter().map(|r| r.subject.as_str()).collect();
        for expected in [
            "lstat:crates/m/parts/dir_link",
            "stat:crates/m/parts/dir_link",
            "lstat:crates/m/parts/dangling",
            "stat:crates/m/parts/dangling",
        ] {
            assert!(subjects.contains(&expected), "missing {expected:?} in {subjects:?}");
        }
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Security control: intermediate out-of-tree directory symlink is STILL refused even with follow=false.
        for follow in [false, true] {
            let (_pkg, mut sb) = member_sandbox(&tree);
            let fd = sb.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");
            let Err(stop) = sb.path_stat(fd, b"out_dir_link/secret.txt", follow) else {
                panic!("intermediate out-of-tree symlink stat (follow={follow}) must be refused");
            };
            assert!(stop.0.contains("a link out of /workspace"), "{}", stop.0);
            assert!(!stop.0.contains(&ws_str), "must not leak host path: {}", stop.0);
            assert!(matches!(sb.refused, Some((ProcLimit::Paths, _))));
        }

        // Security control: crafted `lstat:..` directly into `answer_now` cannot escape `top`.
        assert!(answer_now(&pkg, "lstat:..").is_err(), "crafted `lstat:..` must fail closed");
    }

    /// Codex Round 2 P2 #1 (`O_NOFOLLOW`): opening a symlink via a dir fd with `how.follow() == false`
    /// returns `Errno::LOOP` and records a type-sensitive `lstat:` read, while `how.follow() == true`
    /// reads the target.
    #[cfg(unix)]
    #[test]
    fn open_honors_o_nofollow_on_symlinks_via_dir_fd() {
        use std::os::unix::fs::symlink;

        let tree = make_workspace("o_nofollow");
        let parts = tree.ws.join("crates/m/parts");
        symlink("sub", parts.join("dir_link")).expect("dir symlink");
        symlink("does_not_exist", parts.join("dangling")).expect("dangling symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        let nofollow = Open { dirflags: 0, ..READ_ONLY };
        // Regular file with O_NOFOLLOW still opens cleanly.
        let reg_fd = sandbox.open(dir_fd, b"a.rs", nofollow).expect("not stopped").expect("regular file opens with O_NOFOLLOW");
        assert_eq!(read_all(&mut sandbox, reg_fd), b"pub fn a() {}\n");

        // File symlink, directory symlink, and dangling symlink with O_NOFOLLOW all return ELOOP.
        assert_eq!(sandbox.open(dir_fd, b"inside_link", nofollow).expect("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.open(dir_fd, b"dir_link", nofollow).expect("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.open(dir_fd, b"dangling", nofollow).expect("not stopped"), Err(Errno::LOOP));

        // Out-of-tree symlink with O_NOFOLLOW also returns ELOOP without dereferencing the target.
        assert_eq!(sandbox.open(dir_fd, b"escape", nofollow).expect("not stopped"), Err(Errno::LOOP));

        // Same in-tree symlink with follow=true succeeds and reads the target.
        let followed_fd = sandbox.open(dir_fd, b"inside_link", READ_ONLY).expect("not stopped").expect("followed symlink");
        assert_eq!(read_all(&mut sandbox, followed_fd), b"pub fn b() {}\n");

        // Verify type-sensitive `lstat:` reads were recorded and match `answer_now`.
        for expected in ["lstat:crates/m/parts/inside_link", "lstat:crates/m/parts/dir_link", "lstat:crates/m/parts/dangling"] {
            let read = sandbox.reads.iter().find(|r| r.subject == expected).unwrap_or_else(|| panic!("missing {expected}"));
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {expected}");
        }
    }

    /// Codex Round 2 P2 #2 (non-UTF-8 canonical directory target): a UTF-8 symlink pointing to
    /// an in-tree directory whose real name contains non-UTF-8 bytes opens, lists via `fd_readdir`,
    /// resolves children and `..` siblings relative to that dir fd, records hex-encoded subjects
    /// with full `answer_now` parity, and still blocks escapes past `/workspace`.
    #[cfg(unix)]
    #[test]
    fn symlink_to_non_utf8_dir_opens_lists_and_reads_children_via_dir_fd() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::symlink;

        let tree = make_workspace("non_utf8_dir");
        let m = tree.ws.join("crates/m");
        let non_utf8_parent = m.join(OsStr::from_bytes(b"real_\xff"));
        let non_utf8_sub = non_utf8_parent.join("sub");
        std::fs::create_dir_all(&non_utf8_sub).expect("non-utf8 dir");
        std::fs::write(non_utf8_sub.join("child.txt"), b"from-non-utf8-child").expect("child");
        std::fs::write(non_utf8_parent.join("sibling.txt"), b"from-non-utf8-sibling").expect("sibling");
        symlink(OsStr::from_bytes(b"real_\xff/sub"), m.join("utf8_alias")).expect("utf8 symlink to non-utf8 dir");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let alias_fd = sandbox
            .open(ROOT_FD, b"/workspace/crates/m/utf8_alias", READ_ONLY)
            .expect("not stopped")
            .expect("utf8 alias to non-utf8 dir opens");

        let entries = collect_dir_entries(&mut sandbox, alias_fd);
        assert_eq!(entries, vec![(b"child.txt".to_vec(), Filetype::RegularFile)]);

        let child_fd = sandbox.open(alias_fd, b"child.txt", READ_ONLY).expect("not stopped").expect("child opens");
        assert_eq!(read_all(&mut sandbox, child_fd), b"from-non-utf8-child");

        let sib_fd = sandbox.open(alias_fd, b"../sibling.txt", READ_ONLY).expect("not stopped").expect("sibling opens");
        assert_eq!(read_all(&mut sandbox, sib_fd), b"from-non-utf8-sibling");

        // All recorded reads (including `-hex:` subjects for non-UTF-8 paths) match `answer_now`.
        assert!(sandbox.reads.iter().any(|r| r.subject.starts_with("file-hex:")), "expected hex subject in {:?}", sandbox.reads);
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Security control: climbing past `/workspace` from the non-UTF-8 canonical dir is still refused.
        let Err(stop) = sandbox.open(alias_fd, b"../../../../../outside/secret.txt", READ_ONLY) else {
            panic!("escape past /workspace via non-utf8 dir fd must be refused");
        };
        assert!(stop.0.contains("outside /workspace"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Codex Round 2 P2 #3 (WASI descriptor rights): opening a directory with restricted
    /// `rights_base` or `rights_inheriting` retains those limits and returns `Errno::NOTCAPABLE`
    /// when child `open` or `path_stat` exceeds them, while full read-only dir rights succeed.
    #[test]
    fn dir_fd_enforces_base_and_inheriting_wasi_rights() {
        let tree = make_workspace("rights");
        let (_pkg, mut sandbox) = member_sandbox(&tree);

        // 1. Directory opened with only `FD_READDIR` (no `PATH_OPEN`, no `PATH_FILESTAT_GET`):
        //    `dir_entry` works, but child `open` and `path_stat` both fail with `ENOTCAPABLE`.
        let list_only = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_FD_READDIR, rights_inheriting: u64::MAX, fdflags: 0 };
        let list_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", list_only).expect("not stopped").expect("list_only dir");
        assert!(!collect_dir_entries(&mut sandbox, list_fd).is_empty());
        assert_eq!(sandbox.open(list_fd, b"a.rs", READ_ONLY).expect("not stopped"), Err(Errno::NOTCAPABLE));
        assert_eq!(sandbox.path_stat(list_fd, b"a.rs", true).expect("not stopped"), Err(Errno::NOTCAPABLE));

        // 2. Directory opened with `PATH_OPEN | PATH_FILESTAT_GET` but `rights_inheriting = 0`:
        //    `path_stat` works, but child `open` requesting `RIGHT_FD_READ` fails with `ENOTCAPABLE`.
        let no_inherit = Open {
            dirflags: 1,
            oflags: 0,
            rights_base: RIGHT_PATH_OPEN | RIGHT_PATH_FILESTAT_GET,
            rights_inheriting: 0,
            fdflags: 0,
        };
        let no_inherit_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", no_inherit).expect("not stopped").expect("no_inherit dir");
        assert_eq!(sandbox.path_stat(no_inherit_fd, b"a.rs", true).expect("not stopped").expect("stat ok").filetype, Filetype::RegularFile);
        let read_file = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_FD_READ, rights_inheriting: 0, fdflags: 0 };
        assert_eq!(sandbox.open(no_inherit_fd, b"a.rs", read_file).expect("not stopped"), Err(Errno::NOTCAPABLE));

        // 3. Directory opened with `rights_inheriting = RIGHT_PATH_FILESTAT_GET` only:
        //    opening nested `sub` with `RIGHT_PATH_OPEN` fails (`ENOTCAPABLE`), opening `sub`
        //    with `RIGHT_PATH_FILESTAT_GET` succeeds, and `sub` can `path_stat` but not `open`.
        let stat_inherit = Open {
            dirflags: 1,
            oflags: 0,
            rights_base: RIGHT_PATH_OPEN | RIGHT_PATH_FILESTAT_GET,
            rights_inheriting: RIGHT_PATH_FILESTAT_GET,
            fdflags: 0,
        };
        let parent_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", stat_inherit).expect("not stopped").expect("stat_inherit dir");
        assert_eq!(sandbox.open(parent_fd, b"sub", READ_ONLY).expect("not stopped"), Err(Errno::NOTCAPABLE));
        let stat_only_child = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_PATH_FILESTAT_GET, rights_inheriting: RIGHT_PATH_FILESTAT_GET, fdflags: 0 };
        let sub_fd = sandbox.open(parent_fd, b"sub", stat_only_child).expect("not stopped").expect("sub opens with stat right");
        assert_eq!(sandbox.path_stat(sub_fd, b"b.rs", true).expect("not stopped").expect("b.rs stat").filetype, Filetype::RegularFile);
        assert_eq!(sandbox.open(sub_fd, b"b.rs", read_file).expect("not stopped"), Err(Errno::NOTCAPABLE));

        // 4. Positive: full read-only dir rights succeed across nested opens and stats.
        let full_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("full dir");
        let a_fd = sandbox.open(full_fd, b"a.rs", READ_ONLY).expect("not stopped").expect("a.rs opens");
        assert_eq!(read_all(&mut sandbox, a_fd), b"pub fn a() {}\n");
        assert!(sandbox.refused.is_none());
    }

    /// Codex Round 3 P2 #1 (`fd_fdstat_get` retained rights): `fd_fdstat` returns the exact
    /// retained `rights_base` and `rights_inheriting` on a restricted directory fd, so a guest
    /// following `wasi_rt::open_under` (`max & dir.rights_inheriting`) succeeds on permitted
    /// children while requesting rights beyond `rights_inheriting` fails with `Errno::NOTCAPABLE`.
    #[test]
    fn fd_fdstat_returns_retained_rights_and_matches_libc_open_under_flow() {
        let tree = make_workspace("fdstat_rights");
        let (_pkg, mut sandbox) = member_sandbox(&tree);

        let root_stat = sandbox.fd_fdstat(ROOT_FD).expect("not stopped").expect("ROOT_FD fdstat");
        assert_eq!(root_stat.filetype, Filetype::Directory);
        assert_eq!((root_stat.rights_base, root_stat.rights_inheriting), (u64::MAX, u64::MAX));

        let restricted_base = RIGHT_PATH_OPEN | RIGHT_PATH_FILESTAT_GET | RIGHT_FD_READDIR;
        let restricted_inheriting = RIGHT_FD_READ | RIGHT_PATH_FILESTAT_GET;
        let dir_fd = sandbox
            .open(
                ROOT_FD,
                b"/workspace/crates/m/parts",
                Open { dirflags: 1, oflags: 0, rights_base: restricted_base, rights_inheriting: restricted_inheriting, fdflags: 0 },
            )
            .expect("not stopped")
            .expect("restricted dir opens");

        let dir_stat = sandbox.fd_fdstat(dir_fd).expect("not stopped").expect("dir_fd fdstat");
        assert_eq!(dir_stat.filetype, Filetype::Directory);
        assert_eq!(dir_stat.rights_base, restricted_base);
        assert_eq!(dir_stat.rights_inheriting, restricted_inheriting);

        // Simulate `wasi_rt::open_under` using the advertised `dir_stat.rights_inheriting`: succeeds!
        let advertised = Open {
            dirflags: 1,
            oflags: 0,
            rights_base: RIGHT_FD_READ & dir_stat.rights_inheriting,
            rights_inheriting: dir_stat.rights_inheriting,
            fdflags: 0,
        };
        let a_fd = sandbox.open(dir_fd, b"a.rs", advertised).expect("not stopped").expect("advertised child open succeeds");
        assert_eq!(read_all(&mut sandbox, a_fd), b"pub fn a() {}\n");

        let file_stat = sandbox.fd_fdstat(a_fd).expect("not stopped").expect("file fdstat");
        assert_eq!(file_stat.filetype, Filetype::RegularFile);
        assert_eq!(file_stat.rights_base, RIGHT_FD_READ);
        assert_eq!(file_stat.rights_inheriting, restricted_inheriting);

        // Exceeding `dir_stat.rights_inheriting` (asking for `RIGHT_PATH_OPEN`) fails with NOTCAPABLE.
        let excessive = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_PATH_OPEN, rights_inheriting: 0, fdflags: 0 };
        assert_eq!(sandbox.open(dir_fd, b"sub", excessive).expect("not stopped"), Err(Errno::NOTCAPABLE));
    }

    /// Codex Round 3 P2 #2 (symlink length in no-follow stats): `path_stat(..., follow=false)`
    /// preserves the symlink's `meta.len()` (target pathname byte length) and records it in
    /// `lstat:` so retargeting the symlink to a different-length target invalidates `answer_now`.
    #[cfg(unix)]
    #[test]
    fn no_follow_stat_preserves_symlink_target_length_and_invalidates_on_retarget() {
        use std::os::unix::fs::symlink;

        let tree = make_workspace("lstat_len");
        let parts = tree.ws.join("crates/m/parts");
        symlink("sub", parts.join("var_link")).expect("short symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        let st1 = sandbox.path_stat(dir_fd, b"var_link", false).expect("not stopped").expect("lstat short");
        assert_eq!(st1.filetype, Filetype::SymbolicLink);
        assert_eq!(st1.size, b"sub".len() as u64);

        let read = sandbox.reads.iter().find(|r| r.subject == "lstat:crates/m/parts/var_link").expect("lstat read").clone();
        assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest));

        // Retarget to a different-length target (`sub/deep`): `answer_now` must change!
        std::fs::remove_file(parts.join("var_link")).expect("unlink");
        symlink("sub/deep", parts.join("var_link")).expect("longer symlink");
        let st2 = sandbox.path_stat(dir_fd, b"var_link", false).expect("not stopped").expect("lstat long");
        assert_eq!(st2.filetype, Filetype::SymbolicLink);
        assert_eq!(st2.size, b"sub/deep".len() as u64);
        assert_ne!(answer_now(&pkg, &read.subject), Ok(read.digest), "lstat digest must change when symlink target length changes");
    }

    /// Codex Round 3 P2 #3 (intermediate symlink before `..` & symlink loops): with
    /// `link -> sub/deep` and a decoy `b.rs` in `parts/`, opening `link/../b.rs` relative to
    /// `parts`'s dir-fd resolves `link` first and reads `sub/b.rs` (NOT `parts/b.rs`), records
    /// both `link:` and `file:` reads with `answer_now` parity, rejects `a.rs/..` with `NOTDIR`,
    /// and returns `Errno::LOOP` on symlink cycles (`loop_a -> loop_b`, `loop_b -> loop_a`).
    #[cfg(unix)]
    #[test]
    fn intermediate_symlink_resolves_before_dotdot_and_loops_return_eloop() {
        use std::os::unix::fs::symlink;

        let tree = make_workspace("intermediate_symlink");
        let parts = tree.ws.join("crates/m/parts");
        std::fs::write(parts.join("b.rs"), b"WRONG decoy in parts/").expect("decoy b.rs");
        symlink("sub/deep", parts.join("link")).expect("link -> sub/deep");
        symlink("loop_b", parts.join("loop_a")).expect("loop_a -> loop_b");
        symlink("loop_a", parts.join("loop_b")).expect("loop_b -> loop_a");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        // `link/../b.rs` must resolve through `link` (`sub/deep`), then pop `deep`, reading `sub/b.rs`.
        let b_fd = sandbox.open(dir_fd, b"link/../b.rs", READ_ONLY).expect("not stopped").expect("link/../b.rs opens");
        assert_eq!(read_all(&mut sandbox, b_fd), b"pub fn b() {}\n");
        assert!(sandbox.reads.iter().any(|r| r.subject == "file:crates/m/parts/sub/b.rs"), "{:?}", sandbox.reads);
        assert!(!sandbox.reads.iter().any(|r| r.subject == "file:crates/m/parts/b.rs"), "must not read decoy");
        let link_read = sandbox.reads.iter().find(|r| r.subject == "link:crates/m/parts/link").expect("link read").clone();
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Traversing `..` through a regular file (`a.rs/..`) fails with ENOTDIR.
        assert_eq!(sandbox.open(dir_fd, b"a.rs/..", READ_ONLY).expect("not stopped"), Err(Errno::NOTDIR));

        // Symlink cycles return ELOOP both as intermediate component (`loop_a/x`) and final component (`loop_a`).
        assert_eq!(sandbox.open(dir_fd, b"loop_a/x", READ_ONLY).expect("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.open(dir_fd, b"loop_a", READ_ONLY).expect("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.path_stat(dir_fd, b"loop_a", true).expect("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.path_stat(dir_fd, b"loop_a", false).expect("not stopped").expect("lstat loop_a").filetype, Filetype::SymbolicLink);

        // Retargeting the intermediate symlink invalidates its recorded `link:` read!
        std::fs::remove_file(parts.join("link")).expect("unlink");
        symlink("sub", parts.join("link")).expect("retarget link");
        assert_ne!(answer_now(&pkg, &link_read.subject), Ok(link_read.digest), "retargeting intermediate symlink must invalidate link read");
    }

    /// Codex Round 4 P2 #1: a missing intermediate component before `..` (`missing/../a.rs`)
    /// returns `Errno::NOENT` instead of silently popping `missing` and opening `a.rs`, and
    /// creating `missing/` invalidates the recorded read.
    #[test]
    fn missing_intermediate_before_dotdot_returns_enoent_and_invalidates_when_created() {
        let tree = make_workspace("missing_dotdot");
        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        assert_eq!(sandbox.open(dir_fd, b"missing/../a.rs", READ_ONLY).expect("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.path_stat(dir_fd, b"missing/../a.rs", true).expect("not stopped"), Err(Errno::NOENT));
        assert!(
            !sandbox.reads.iter().any(|r| r.subject == "file:crates/m/parts/a.rs"),
            "must not open a.rs through missing/../a.rs"
        );
        let missing_read = sandbox
            .reads
            .iter()
            .find(|r| r.subject == "lstat:crates/m/parts/missing")
            .expect("missing intermediate component must be recorded")
            .clone();
        assert_eq!(missing_read.digest, None);
        assert_eq!(answer_now(&pkg, &missing_read.subject), Ok(None));

        // Creating `missing/` makes `missing/../a.rs` valid and must invalidate the cached read.
        std::fs::create_dir(tree.ws.join("crates/m/parts/missing")).expect("create missing dir");
        assert_ne!(answer_now(&pkg, &missing_read.subject), Ok(missing_read.digest));

        let a_fd = sandbox.open(dir_fd, b"missing/../a.rs", READ_ONLY).expect("not stopped").expect("now opens");
        assert_eq!(read_all(&mut sandbox, a_fd), b"pub fn a() {}\n");
    }

    /// Codex Round 4 P2 #2: a 41-symlink intermediate chain hits the hop limit (`Errno::LOOP`)
    /// AND records the 41st symlink so replacing it with a real directory invalidates `answer_now`.
    #[cfg(unix)]
    #[test]
    fn hop_limit_records_41st_symlink_so_replacing_with_dir_invalidates() {
        use std::os::unix::fs::symlink;

        let tree = make_workspace("hop_limit_41");
        let parts = tree.ws.join("crates/m/parts");
        // Chain: l0 -> l1 -> ... -> l40 -> sub (41 symlinks total; l40 is the 41st hop).
        for i in 0..40 {
            symlink(format!("l{}", i + 1), parts.join(format!("l{i}"))).expect("chain symlink");
        }
        symlink("sub", parts.join("l40")).expect("41st symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        assert_eq!(sandbox.open(dir_fd, b"l0/b.rs", READ_ONLY).expect("not stopped"), Err(Errno::LOOP));

        let last_read = sandbox
            .reads
            .iter()
            .find(|r| r.subject == "lstat:crates/m/parts/l40")
            .expect("41st symlink that exhausted hops must be recorded")
            .clone();
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Replace the 41st symlink with a real directory while leaving the first 40 links untouched:
        // the recorded read for `l40` must now disagree with `answer_now`.
        std::fs::remove_file(parts.join("l40")).expect("unlink l40");
        std::fs::create_dir(parts.join("l40")).expect("create dir l40");
        assert_ne!(answer_now(&pkg, &last_read.subject), Ok(last_read.digest), "replacing 41st link with dir must invalidate");
    }

    /// Codex Round 4 P2 #3: an intermediate absolute in-tree symlink hashes its normalized
    /// tree-relative target so two checkouts at different machine paths produce the exact same
    /// `link:` digest in `sandbox.reads` (and `answer_now` matches).
    #[cfg(unix)]
    #[test]
    fn absolute_in_tree_symlink_hashes_identically_across_checkout_paths() {
        use std::os::unix::fs::symlink;

        let tree_a = make_workspace("abs_checkout_alpha");
        let tree_b = make_workspace("abs_checkout_beta_longer_machine_path");
        let target_a = std::fs::canonicalize(&tree_a.ws).expect("canon a").join("crates/m/parts/sub/deep");
        let target_b = std::fs::canonicalize(&tree_b.ws).expect("canon b").join("crates/m/parts/sub/deep");
        assert_ne!(target_a, target_b);
        symlink(&target_a, tree_a.ws.join("crates/m/parts/abs_link")).expect("abs link a");
        symlink(&target_b, tree_b.ws.join("crates/m/parts/abs_link")).expect("abs link b");

        let (pkg_a, mut sb_a) = member_sandbox(&tree_a);
        let (pkg_b, mut sb_b) = member_sandbox(&tree_b);

        let fd_a = sb_a.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir a");
        let fd_b = sb_b.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir b");

        let b_fd_a = sb_a.open(fd_a, b"abs_link/../b.rs", READ_ONLY).expect("not stopped").expect("open a");
        let b_fd_b = sb_b.open(fd_b, b"abs_link/../b.rs", READ_ONLY).expect("not stopped").expect("open b");
        assert_eq!(read_all(&mut sb_a, b_fd_a), b"pub fn b() {}\n");
        assert_eq!(read_all(&mut sb_b, b_fd_b), b"pub fn b() {}\n");

        let link_a = sb_a.reads.iter().find(|r| r.subject == "link:crates/m/parts/abs_link").expect("link a");
        let link_b = sb_b.reads.iter().find(|r| r.subject == "link:crates/m/parts/abs_link").expect("link b");
        assert_eq!(link_a.digest, link_b.digest, "absolute in-tree symlink digest must be checkout-path independent");
        assert_eq!(answer_now(&pkg_a, &link_a.subject), Ok(link_a.digest));
        assert_eq!(answer_now(&pkg_b, &link_b.subject), Ok(link_b.digest));
    }

    /// Codex Round 5 P2 #1 (`Files::Listed` intermediate validation): traversing `..` through a
    /// regular file (`Cargo.toml/../src/lib.rs`) returns `Errno::NOTDIR` and through a missing
    /// directory (`missing/../src/lib.rs`) returns `Errno::NOENT`, while a real directory
    /// (`src/../Cargo.toml`) succeeds.
    #[test]
    fn listed_tree_rejects_file_and_missing_intermediates_before_dotdot() {
        let listed = Files::Listed(Arc::from([
            (String::from("Cargo.toml"), ListedBytes::Static(b"[package]\nname = \"dep\"\n")),
            (String::from("src/lib.rs"), ListedBytes::Static(b"pub fn lib() {}\n")),
        ]));
        let pkg = Arc::new(Package::new(listed, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}")));
        let mut sandbox = Sandbox::new(Arc::clone(&pkg));
        let root_fd = sandbox.open(ROOT_FD, b"/package", READ_ONLY).expect("not stopped").expect("package root");

        assert_eq!(sandbox.open(root_fd, b"Cargo.toml/../src/lib.rs", READ_ONLY).expect("not stopped"), Err(Errno::NOTDIR));
        assert_eq!(sandbox.path_stat(root_fd, b"Cargo.toml/../src/lib.rs", true).expect("not stopped"), Err(Errno::NOTDIR));
        assert_eq!(sandbox.open(root_fd, b"missing/../src/lib.rs", READ_ONLY).expect("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.path_stat(root_fd, b"missing/../src/lib.rs", true).expect("not stopped"), Err(Errno::NOENT));

        // Positive control: `src/../Cargo.toml` goes through real directory `src` and succeeds.
        let m_fd = sandbox.open(root_fd, b"src/../Cargo.toml", READ_ONLY).expect("not stopped").expect("src/../Cargo.toml opens");
        assert_eq!(read_all(&mut sandbox, m_fd), b"[package]\nname = \"dep\"\n");
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }
    }

    /// Codex Round 5 P2 #2 (dangling absolute targets under symlinked workspace roots): when the
    /// served workspace root is reached through a host symlink `/checkout-alias -> /real-ws`, an
    /// absolute dangling in-tree symlink `dangling_abs -> /checkout-alias/missing` resolves inside
    /// the tree and returns `Errno::NOENT` (NOT an out-of-sandbox refusal), while an absolute
    /// dangling symlink outside the workspace is still refused.
    #[cfg(unix)]
    #[test]
    fn dangling_absolute_link_under_symlinked_workspace_root_returns_enoent() {
        use std::os::unix::fs::symlink;

        let tree = make_workspace("symlinked_ws_root");
        let alias_root = tree.base.join("checkout-alias");
        symlink(&tree.ws, &alias_root).expect("host symlink to ws");
        let parts = tree.ws.join("crates/m/parts");
        symlink(alias_root.join("missing"), parts.join("dangling_in_tree")).expect("dangling in-tree abs link");
        symlink(tree.base.join("outside/missing"), parts.join("dangling_outside")).expect("dangling out-of-tree abs link");

        let root = ScriptRoot::member("crates/m").unwrap_or_else(|e| panic!("{e}"));
        let pkg = Arc::new(
            Package::new(Files::Member { workspace: alias_root, root }, PackageEnv::default())
                .unwrap_or_else(|e| panic!("{e}")),
        );
        let mut sandbox = Sandbox::new(Arc::clone(&pkg));
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir");

        // Intermediate dangling absolute target inside symlinked workspace root -> ENOENT, NOT refused!
        assert_eq!(sandbox.open(dir_fd, b"dangling_in_tree/child.rs", READ_ONLY).expect("must not refuse in-tree dangling link"), Err(Errno::NOENT));
        assert!(sandbox.refused.is_none());
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Security control: dangling absolute target outside the workspace is STILL refused!
        let Err(stop) = sandbox.open(dir_fd, b"dangling_outside/child.rs", READ_ONLY) else {
            panic!("out-of-tree dangling absolute symlink must be refused");
        };
        assert!(stop.0.contains("a link out of /workspace"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Codex Round 5 P2 #3 (virtualized absolute symlink length in `lstat`): two identical
    /// workspaces at different-length host checkout paths with an absolute in-tree symlink
    /// `abs_link -> <root>/crates/m/parts/sub` return the exact same `path_stat(..., false).size`
    /// (`"/workspace/crates/m/parts/sub".len()`) and the exact same `lstat:` digest.
    #[cfg(unix)]
    #[test]
    fn absolute_in_tree_symlink_reports_identical_lstat_size_and_digest_across_checkouts() {
        use std::os::unix::fs::symlink;

        let tree_a = make_workspace("lstat_a");
        let tree_b = make_workspace("lstat_beta_with_a_much_longer_checkout_directory_name");
        let target_a = std::fs::canonicalize(&tree_a.ws).expect("canon a").join("crates/m/parts/sub");
        let target_b = std::fs::canonicalize(&tree_b.ws).expect("canon b").join("crates/m/parts/sub");
        assert_ne!(target_a.as_os_str().len(), target_b.as_os_str().len());
        symlink(&target_a, tree_a.ws.join("crates/m/parts/abs_link")).expect("abs link a");
        symlink(&target_b, tree_b.ws.join("crates/m/parts/abs_link")).expect("abs link b");
        symlink(tree_a.base.join("outside/secret.txt"), tree_a.ws.join("crates/m/parts/abs_escape")).expect("abs escape");

        let (pkg_a, mut sb_a) = member_sandbox(&tree_a);
        let (pkg_b, mut sb_b) = member_sandbox(&tree_b);
        let fd_a = sb_a.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir a");
        let fd_b = sb_b.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).expect("not stopped").expect("dir b");

        let st_a = sb_a.path_stat(fd_a, b"abs_link", false).expect("not stopped").expect("lstat a");
        let st_b = sb_b.path_stat(fd_b, b"abs_link", false).expect("not stopped").expect("lstat b");
        assert_eq!(st_a.filetype, Filetype::SymbolicLink);
        assert_eq!(st_a.size, b"/workspace/crates/m/parts/sub".len() as u64);
        assert_eq!(st_a.size, st_b.size, "virtualized symlink size must be identical across checkout paths");

        let read_a = sb_a.reads.iter().find(|r| r.subject == "lstat:crates/m/parts/abs_link").expect("lstat a");
        let read_b = sb_b.reads.iter().find(|r| r.subject == "lstat:crates/m/parts/abs_link").expect("lstat b");
        assert_eq!(read_a.digest, read_b.digest, "lstat digest must be identical across checkout paths");
        assert_eq!(answer_now(&pkg_a, &read_a.subject), Ok(read_a.digest));
        assert_eq!(answer_now(&pkg_b, &read_b.subject), Ok(read_b.digest));

        // Security control: out-of-tree absolute symlink reports size 0 (never leaks host path length).
        let st_out = sb_a.path_stat(fd_a, b"abs_escape", false).expect("not stopped").expect("lstat abs_escape");
        assert_eq!(st_out.filetype, Filetype::SymbolicLink);
        assert_eq!(st_out.size, 0, "out-of-tree absolute symlink must not leak host path length");
    }

    #[cfg(unix)]
    #[test]
    fn stalled_kernel_pipe_read_times_out_promptly_under_snapshot_deadline() {
        use std::os::fd::FromRawFd as _;
        use std::thread;
        use std::time::{Duration, Instant};
        use super::{
            SnapshotDeadlineError, SnapshotThreads, run_with_snapshot_timeout, stream_reader_digest,
        };

        // Create a real blocking OS pipe (NO O_NONBLOCK!) whose write end stays open so
        // `read()` inside `stream_reader_digest` blocks in the kernel just like a stalled FUSE/NFS read.
        let mut fds = [-1i32; 2];
        // SAFETY: `fds` is a valid 2-int buffer passed to POSIX `pipe(2)`.
        assert_eq!(unsafe { libc::pipe(fds.as_mut_ptr()) }, 0, "pipe failed");
        // SAFETY: `pipe(2)` returned two owned open file descriptors.
        let mut read_end = unsafe { std::fs::File::from_raw_fd(fds[0]) };
        // SAFETY: `pipe(2)` returned two owned open file descriptors.
        let write_end = unsafe { std::fs::File::from_raw_fd(fds[1]) };

        struct StdClock(Instant);
        impl blaze_core::wait::Clock for StdClock {
            fn now(&self) -> Duration {
                self.0.elapsed()
            }
        }

        let pool = SnapshotThreads::new(16);
        let clock = StdClock(Instant::now());
        let start = Instant::now();
        let res = run_with_snapshot_timeout(
            Duration::from_millis(80),
            Some(pool.share()),
            &clock,
            move |cancel| {
                let mut rem = 64 * 1024u64;
                stream_reader_digest(&mut read_end, 64 * 1024, &mut rem, Some(&cancel))
            },
        );
        let elapsed = start.elapsed();

        assert_eq!(
            res.err(),
            Some(SnapshotDeadlineError::TimedOut),
            "blocking kernel read must time out promptly under snapshot timeout"
        );
        assert!(
            elapsed >= Duration::from_millis(60) && elapsed < Duration::from_millis(500),
            "expected prompt timeout around 80ms (not hang), elapsed={elapsed:?}"
        );

        // Closing the write end unblocks the helper thread's `read()` immediately so it exits
        // and releases its snapshot thread slot cleanly.
        drop(write_end);
        let wait_limit = Instant::now() + Duration::from_secs(2);
        while pool.active() > 0 && Instant::now() < wait_limit {
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(
            pool.active(),
            0,
            "unblocked helper thread must release its snapshot slot"
        );
    }

    #[cfg(unix)]
    #[test]
    fn execute_only_directory_marks_snapshot_uncacheable() {
        use std::os::unix::fs::PermissionsExt as _;
        use std::path::Path;
        use super::SnapshotOutcome;

        // SAFETY: `geteuid` has no preconditions.
        if unsafe { libc::geteuid() } == 0 {
            return;
        }
        struct RestorePerm(PathBuf);
        impl Drop for RestorePerm {
            fn drop(&mut self) {
                let _ = std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(0o700));
            }
        }

        let dir = std::env::temp_dir().join(format!("blaze-sandbox-exec-only-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let hidden = dir.join("hidden");
        std::fs::create_dir_all(&hidden).expect("mkdir hidden");
        std::fs::write(hidden.join("secret.sql"), b"SELECT 1").expect("write secret");
        std::fs::set_permissions(&hidden, std::fs::Permissions::from_mode(0o111)).expect("chmod 0111");
        let guard = RestorePerm(hidden.clone());

        struct StdClock(std::time::Instant);
        impl blaze_core::wait::Clock for StdClock {
            fn now(&self) -> std::time::Duration {
                self.0.elapsed()
            }
        }
        let clock = StdClock(std::time::Instant::now());
        let files = Files::Folder(dir.clone());
        let outcome = files.snapshot_granted_roots(
            &[Path::new("")],
            1024,
            1024 * 1024,
            4 * 1024 * 1024,
            Some(std::time::Duration::from_secs(5)),
            None,
            &clock,
        );
        assert!(
            matches!(outcome, SnapshotOutcome::Uncacheable),
            "execute-only (0o111) directory must NOT produce a cacheable snapshot"
        );

        // Restoring 0o700 allows full enumeration -> snapshot succeeds as Complete!
        drop(guard);
        let clean = files.snapshot_granted_roots(
            &[Path::new("")],
            1024,
            1024 * 1024,
            4 * 1024 * 1024,
            Some(std::time::Duration::from_secs(5)),
            None,
            &clock,
        );
        assert!(
            matches!(clean, SnapshotOutcome::Complete(ref reads) if reads.iter().any(|r| r.subject == "file:hidden/secret.sql")),
            "readable directory must snapshot hidden/secret.sql"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn snapshot_thread_pool_waits_for_free_slot_before_deadline_and_times_out_after() {
        use std::sync::mpsc;
        use std::thread;
        use std::time::{Duration, Instant};
        use super::{SnapshotDeadlineError, SnapshotThreads, run_with_snapshot_timeout};

        struct StdClock(Instant);
        impl blaze_core::wait::Clock for StdClock {
            fn now(&self) -> Duration {
                self.0.elapsed()
            }
        }

        let pool = SnapshotThreads::with_cap(1);
        let clock = StdClock(Instant::now());

        // 1. Occupy the single slot for 70ms; a caller with 1s timeout MUST wait cleanly and succeed!
        let (entered_tx, entered_rx) = mpsc::sync_channel(1);
        let holder_pool = pool.share();
        let h1 = thread::spawn(move || {
            let _slot = holder_pool.acquire(Duration::from_secs(1)).expect("acquire slot");
            let _ = entered_tx.send(());
            thread::sleep(Duration::from_millis(70));
        });
        entered_rx.recv().expect("holder entered");
        let start = Instant::now();
        let ok = run_with_snapshot_timeout(
            Duration::from_secs(1),
            Some(pool.share()),
            &clock,
            |_cancel| 42u32,
        );
        assert_eq!(ok, Ok(42), "caller must wait for slot to free up before deadline and succeed");
        assert!(start.elapsed() >= Duration::from_millis(50), "expected wait while slot was held");
        h1.join().expect("join h1");

        // 2. Occupy the single slot for 250ms; a caller with 50ms timeout MUST return TimedOut promptly!
        let (entered_tx2, entered_rx2) = mpsc::sync_channel(1);
        let holder_pool2 = pool.share();
        let h2 = thread::spawn(move || {
            let _slot = holder_pool2.acquire(Duration::from_secs(1)).expect("acquire slot 2");
            let _ = entered_tx2.send(());
            thread::sleep(Duration::from_millis(250));
        });
        entered_rx2.recv().expect("holder 2 entered");
        let start2 = Instant::now();
        let timed_out = run_with_snapshot_timeout(
            Duration::from_millis(50),
            Some(pool.share()),
            &clock,
            |_cancel| 99u32,
        );
        let elapsed2 = start2.elapsed();
        assert_eq!(timed_out, Err(SnapshotDeadlineError::TimedOut));
        assert!(
            elapsed2 >= Duration::from_millis(35) && elapsed2 < Duration::from_millis(200),
            "expected prompt timeout around 50ms while slot stayed occupied, elapsed={elapsed2:?}"
        );
        h2.join().expect("join h2");
        assert_eq!(pool.active(), 0);

        // 3. Slot-wait time MUST be subtracted from the remaining walk budget: total timeout is
        //    120ms, slot is held for 80ms (leaving ~40ms for the walk), and the walk takes 150ms.
        //    Total wall time MUST end around ~120ms (well under 80ms + 120ms = 200ms)!
        let (entered_tx3, entered_rx3) = mpsc::sync_channel(1);
        let holder_pool3 = pool.share();
        let h3 = thread::spawn(move || {
            let _slot = holder_pool3.acquire(Duration::from_secs(1)).expect("acquire slot 3");
            let _ = entered_tx3.send(());
            thread::sleep(Duration::from_millis(80));
        });
        entered_rx3.recv().expect("holder 3 entered");
        let start3 = Instant::now();
        let sub_res = run_with_snapshot_timeout(
            Duration::from_millis(120),
            Some(pool.share()),
            &clock,
            |_cancel| {
                thread::sleep(Duration::from_millis(150));
                7u32
            },
        );
        let elapsed3 = start3.elapsed();
        assert_eq!(sub_res, Err(SnapshotDeadlineError::TimedOut));
        assert!(
            elapsed3 >= Duration::from_millis(100) && elapsed3 < Duration::from_millis(190),
            "slot-wait (80ms) must be subtracted from 120ms budget so total stays ~120ms, elapsed={elapsed3:?}"
        );
        h3.join().expect("join h3");
        let drain_limit = Instant::now() + Duration::from_secs(2);
        while pool.active() > 0 && Instant::now() < drain_limit {
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(pool.active(), 0);
    }

    #[test]
    fn io_helper_timeout_bounds_concurrent_stalled_threads() {
        use std::{sync::mpsc, thread, time::{Duration, Instant}};
        use super::{SnapshotThreads, run_with_io_timeout_in};
        let pool = SnapshotThreads::with_cap(1);
        let (entered_tx, entered_rx) = mpsc::sync_channel(1);
        let (release_tx, release_rx) = mpsc::sync_channel(1);
        let pool_first = pool.share();
        let h1 = thread::spawn(move || {
            run_with_io_timeout_in(Duration::from_millis(20), &pool_first, move |_cancel| {
                let _ = entered_tx.send(());
                let _ = release_rx.recv();
                1u32
            })
        });
        entered_rx.recv().expect("first stalled io helper entered");
        assert_eq!(pool.active(), 1);

        // Second concurrent stalled verification read MUST time out promptly within `timeout`
        // without spawning a second helper thread beyond `max_threads = 1`.
        let t0 = Instant::now();
        let res2 = run_with_io_timeout_in(Duration::from_millis(80), &pool, |_cancel| 2u32);
        let elapsed = t0.elapsed();
        assert_eq!(res2, Err(()));
        assert!(
            elapsed >= Duration::from_millis(25) && elapsed < Duration::from_millis(250),
            "expected bounded slot wait timeout <= 80ms, elapsed={elapsed:?}"
        );
        assert_eq!(pool.active(), 1, "must never exceed bounded helper thread cap");

        let _ = release_tx.send(());
        assert_eq!(h1.join().expect("join h1"), Err(()));
        let drain_limit = Instant::now() + Duration::from_secs(2);
        while pool.active() > 0 && Instant::now() < drain_limit {
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(pool.active(), 0);
    }
}
