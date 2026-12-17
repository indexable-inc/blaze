//! Typed errors for what `bgit` reads and writes in a user's `.git` / `.bgit` directories, its
//! in-process file-system monitor, and its network transports.
//!
//! The crate's drivers still return `io::Result` (the `std` → bstd move replaces that layer); a
//! [`BgitError`] travels inside the `io::Error` (`io::Error::new(kind, BgitError)`), keeps the
//! underlying `io::ErrorKind`, and names the operation, the path or peer, and the cause, so one
//! failing run lists exactly which file or ref bgit could not write.

use core::{error::Error as StdError, fmt};
use std::{fs, io, path::Path, path::PathBuf};

use blaze_git::{GitError, storage::RefUpdateStatus, vfs::VfsError};
use blaze_git_fetch::{
    Kind as ObjectKind, Oid,
    store::{CommitWhy, StoreWhy},
};

/// The file-system operation that failed, named by what bgit was doing with the path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FsOp {
    CreateDir,
    ReadWorktreeFile,
    WriteWorktreeFile,
    WriteTemp,
    SyncTemp,
    RenameIntoPlace,
    WriteRef,
    RemoveRef,
    ReadPackedRefs,
    WritePackedRefs,
    WriteHead,
    WriteLooseObject,
    ReadGitdirFile,
    ReadCommondirFile,
    ReadConfig,
    ReadCredentials,
    ReadHook,
    WriteHook,
    RemoveFile,
    CreateSymlink,
    ReadStateFile,
    WriteStateFile,
    Canonicalize,
}

/// The `blaze-git` operation that failed, with the object it was applied to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GitOp {
    /// Reading `.bgit/refs.bgref` into the overlay before a ref flush.
    MaterializeRefs,
    /// Listing the overlay's new objects to mirror them into `.git/objects`.
    ListOverlayObjects,
    ReadObject(Oid),
    EncodeLooseObject(Oid),
}

/// The lock inside the in-process monitor that a panicking holder poisoned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MonitorLock {
    Registry,
    Repo,
}

/// The socket option or write that failed on a connection to a remote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SocketOp {
    SetNoDelay,
    SetReadTimeout,
    SetWriteTimeout,
    SetNonBlocking,
    WriteH2Frames,
    FlushH2Frames,
}

/// One failure of `bgit`, naming what and where.
#[derive(Debug)]
pub(crate) enum BgitError {
    Fs { op: FsOp, path: PathBuf, source: io::Error },
    Git { op: GitOp, source: GitError },
    /// The overlay listed `oid` as written but cannot read it back.
    OverlayObjectMissing { oid: Oid },
    /// The ref store refused one update of a batch (`apply_ref_updates` status other than `Ok`).
    RefUpdateRefused { name: String, status: RefUpdateStatus },
    /// `oid` was named as a `want` (a cloned `HEAD`'s commit, a tree entry's blob or subtree) but
    /// is absent from the store (`got: None`) or of another kind.
    WrongObject { oid: Oid, want: ObjectKind, got: Option<ObjectKind> },
    /// A commit object that does not parse (the byte offset and rule from `Commit::parse`).
    CommitParse { oid: Oid, at: u64, why: CommitWhy },
    LooseParse { oid: Oid, at: u64, why: StoreWhy },
    /// A tree entry whose name is not UTF-8 (bgit's index paths are UTF-8 text).
    NonUtf8TreeEntry { tree: Oid, name: Box<[u8]> },
    /// A tree entry with an invalid path component or a reserved metadata name.
    UnsafeTreeEntry { tree: Oid, name: String },
    /// A blob that is checked out as a symlink but whose target bytes are not UTF-8.
    NonUtf8SymlinkTarget { path: PathBuf },
    MonitorLockPoisoned { lock: MonitorLock, cause: String },
    OutsideRepository { path: String, root: PathBuf, source: std::path::StripPrefixError },
    /// The OS trust store returned a certificate `blaze-tls` refuses (`index` in the store's order).
    RootCertificate { index: usize, source: blaze_tls::X509Error },
    Socket { op: SocketOp, peer: String, source: io::Error },
    /// The mounted VFS could not compute its overlay's dirty set at `generation` (publishing
    /// `overlay.bgov` for `bgit status` on the mount).
    VfsDirtyStatus { generation: u64, source: VfsError },
}

impl BgitError {
    fn kind(&self) -> io::ErrorKind {
        match self {
            BgitError::Fs { source, .. } | BgitError::Socket { source, .. } => source.kind(),
            BgitError::Git { .. }
            | BgitError::OverlayObjectMissing { .. }
            | BgitError::RefUpdateRefused { .. }
            | BgitError::WrongObject { .. }
            | BgitError::CommitParse { .. }
            | BgitError::LooseParse { .. }
            | BgitError::NonUtf8TreeEntry { .. }
            | BgitError::UnsafeTreeEntry { .. }
            | BgitError::NonUtf8SymlinkTarget { .. }
            | BgitError::RootCertificate { .. }
            | BgitError::VfsDirtyStatus { .. } => io::ErrorKind::InvalidData,
            BgitError::MonitorLockPoisoned { .. } => io::ErrorKind::Other,
            BgitError::OutsideRepository { .. } => io::ErrorKind::InvalidInput,
        }
    }
}

impl fmt::Display for BgitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BgitError::Fs { op, path, source } => {
                write!(f, "bgit: {op:?} `{}`: {source}", path.display())
            }
            BgitError::Git { op, source } => write!(f, "bgit: {op:?}: {source}"),
            BgitError::OverlayObjectMissing { oid } => {
                write!(f, "bgit: object {oid} is listed in the overlay but cannot be read")
            }
            BgitError::RefUpdateRefused { name, status } => {
                write!(f, "bgit: update of ref `{name}` refused: {status:?}")
            }
            BgitError::WrongObject { oid, want, got } => {
                write!(f, "bgit: object {oid} should be a {want:?} in the store, found {got:?}")
            }
            BgitError::CommitParse { oid, at, why } => {
                write!(f, "bgit: commit {oid} does not parse at byte {at}: {why:?}")
            }
            BgitError::LooseParse { oid, at, why } => {
                write!(f, "bgit: loose object {oid} does not parse at byte {at}: {why:?}")
            }
            BgitError::NonUtf8TreeEntry { tree, name } => write!(
                f,
                "bgit: tree {tree} has an entry whose name is not UTF-8: {:?}",
                name.escape_ascii().to_string()
            ),
            BgitError::UnsafeTreeEntry { tree, name } => {
                write!(f, "bgit: tree {tree} has an unsafe entry name {name:?}")
            }
            BgitError::NonUtf8SymlinkTarget { path } => {
                write!(f, "bgit: symlink target for `{}` is not UTF-8", path.display())
            }
            BgitError::MonitorLockPoisoned { lock, cause } => {
                write!(f, "bgit fsmonitor: the {lock:?} lock was poisoned by a panic: {cause}")
            }
            BgitError::OutsideRepository { path, root, source } => {
                write!(f, "path `{path}` is outside repository `{}`: {source}", root.display())
            }
            BgitError::RootCertificate { index, source } => {
                write!(f, "bgit: OS trust store certificate #{index} refused by blaze-tls: {source}")
            }
            BgitError::Socket { op, peer, source } => write!(f, "bgit: {op:?} to {peer}: {source}"),
            BgitError::VfsDirtyStatus { generation, source: VfsError::Io(source) } => {
                write!(f, "bgit vfs: overlay dirty status (gen {generation}): {source}")
            }
            BgitError::VfsDirtyStatus { generation, source } => {
                write!(f, "bgit vfs: overlay dirty status (gen {generation}): {source:?}")
            }
        }
    }
}

impl StdError for BgitError {
    fn source(&self) -> Option<&(dyn StdError + 'static)> {
        match self {
            BgitError::Fs { source, .. } | BgitError::Socket { source, .. } => Some(source),
            BgitError::RootCertificate { source, .. } => Some(source),
            BgitError::OutsideRepository { source, .. } => Some(source),
            BgitError::Git { .. }
            | BgitError::OverlayObjectMissing { .. }
            | BgitError::RefUpdateRefused { .. }
            | BgitError::WrongObject { .. }
            | BgitError::CommitParse { .. }
            | BgitError::LooseParse { .. }
            | BgitError::NonUtf8TreeEntry { .. }
            | BgitError::UnsafeTreeEntry { .. }
            | BgitError::NonUtf8SymlinkTarget { .. }
            | BgitError::MonitorLockPoisoned { .. }
            | BgitError::VfsDirtyStatus { .. } => None,
        }
    }
}

/// Preserve the CLI diagnostic and error kind while exposing the original failure.
#[derive(Debug)]
struct Context<E> {
    context: io::Error,
    cause: E,
}

impl<E> fmt::Display for Context<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.context, f)
    }
}

impl<E: StdError + 'static> StdError for Context<E> {
    fn source(&self) -> Option<&(dyn StdError + 'static)> {
        Some(&self.cause)
    }
}

pub(crate) fn with_cause<E: StdError + Send + Sync + 'static>(context: io::Error, cause: E) -> io::Error {
    io::Error::new(context.kind(), Context { context, cause })
}

/// Some APIs return the rejected value itself instead of an Error.
#[derive(Debug)]
struct Rejected<T>(T);

impl<T: fmt::Debug> fmt::Display for Rejected<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

impl<T: fmt::Debug> StdError for Rejected<T> {}

pub(crate) fn with_detail<T: fmt::Debug + Send + Sync + 'static>(context: io::Error, detail: T) -> io::Error {
    with_cause(context, Rejected(detail))
}

/// Keep the decoder's byte offset alongside the tree entry or symlink context.
#[derive(Debug)]
struct Utf8Failure {
    context: BgitError,
    source: core::str::Utf8Error,
}

impl fmt::Display for Utf8Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.context, self.source)
    }
}

impl StdError for Utf8Failure {
    fn source(&self) -> Option<&(dyn StdError + 'static)> {
        Some(&self.source)
    }
}

impl BgitError {
    pub(crate) fn with_utf8_source(self, source: core::str::Utf8Error) -> io::Error {
        io::Error::new(self.kind(), Utf8Failure { context: self, source })
    }
}

impl From<BgitError> for io::Error {
    fn from(e: BgitError) -> io::Error {
        io::Error::new(e.kind(), e)
    }
}

/// `map_err` adapter naming the operation and path of a failed file-system call.
pub(crate) fn fs_err(op: FsOp, path: &Path) -> impl FnOnce(io::Error) -> io::Error + '_ {
    move |source| BgitError::Fs { op, path: path.to_path_buf(), source }.into()
}

/// `map_err` adapter naming the `blaze-git` operation that failed.
pub(crate) fn git_err(op: GitOp) -> impl FnOnce(GitError) -> io::Error {
    move |source| BgitError::Git { op, source }.into()
}

/// Removes `path`, where "already absent" is the normal answer; every other error propagates.
pub(crate) fn remove_file_if_present(path: &Path, op: FsOp) -> io::Result<()> {
    // Unlinking a symlink is safe, following one in a parent directory is not.
    let parent = path.parent().ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidInput, format!("invalid file path: {}", path.display()))
    })?;
    crate::check_dir(parent).map_err(io::Error::other)?;
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(fs_err(op, path)(e)),
    }
}

/// The [`BgitError`] an `io::Error` carries, if it carries one (for tests and callers that match).
#[cfg(test)]
pub(crate) fn bgit_error(e: &io::Error) -> Option<&BgitError> {
    let inner = e.get_ref()?;
    if let Some(failure) = inner.downcast_ref::<Utf8Failure>() {
        return Some(&failure.context);
    }
    inner.downcast_ref::<BgitError>()
}
