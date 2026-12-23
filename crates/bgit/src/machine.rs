//! Explicit typestate sans-IO machine for lock-protected atomic Git ref updates
//! (`.git/refs/heads/<branch>`) over [`blaze_core::request::FsRequest`]
//! (`docs/plan/design/sans-io-machines.md`).
//!
//! Durability & lock sequence:
//! 1. `Lock(lock_path, Exclusive)` -> acquires linear `Lock<'io>` handle (`Contended` fails
//!    immediately with [`RefUpdateError::Locked`] without touching `ref_path`).
//! 2. `OpenWrite(lock_path)` -> acquires linear `File<'io, Unflushed>`.
//! 3. `WriteFrom(file, oid_buf)` -> writes 41-byte hex OID + `\n`.
//! 4. `Flush(file)` -> transitions to `File<'io, Flushed>` + [`FlushedProof`] (skipped under
//!    planted bug [`RefUpdatePlant::SkipFlushBeforeRename`]).
//! 5. `Close(file)` -> consumes linear `File`.
//! 6. `RenameFlushed(lock_path -> ref_path)` -> atomic ref flip.
//! 7. `SyncDir` -> makes directory entry durable.
//! 8. `Unlock(lock)` -> consumes linear `Lock<'io>` -> `Turn::Done(RefUpdated)`.
//!
//! Invariants:
//! - Two linear handles tracked simultaneously (`HandleSlot(0)` for `Lock<'io>`, `HandleSlot(1)`
//!   for `File<'io, _>`): on ANY error while holding an open `File` and/or `Lock`, the machine
//!   transitions through `ClosingFileOnError` and/or `UnlockingOnError` so ZERO handles leak
//!   (outside the explicit planted-bug control [`RefUpdatePlant::SkipUnlockOnError`]).
//! - Bounded cancellation cleanup: `on_cancel` returns [`CancelAction::Cleanup`] closing any open
//!   file and releasing the lock within `grace_max_steps = 2`.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_core::handle::{Dir, File, Lock, ReadWrite, Unflushed};
use blaze_core::request::{
    ByteOffset, DmaBuf, FlushedProof, FsAnswer, FsError, FsRequest, LockOpts, LockOutcome,
    OpenOpts, RenameFlushedOpts, RenameUnsyncedOpts, WriteFromOpts,
};
use blaze_core::{FileName, LockMode};
use blaze_machine::{
    CancelAction, CancelReason, EdgeKind, GraphEdge, HandleOp, HandleSlot, Machine, MachineGraph,
    StateId, StateNode, Stopped, Turn,
};
use blaze_own::Share;
use blaze_own::planted::{NoPlant, Planted, Plants};

/// Planted-bug switches for [`AtomicRefUpdateMachine`] DST controls (rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum RefUpdatePlant {
    #[default]
    None,
    /// Planted bug: skip `Flush` and `SyncDir`, closing the unflushed lock file and renaming via
    /// `RenameUnsynced` so a crash can lose or tear the updated ref.
    SkipFlushBeforeRename,
    /// Planted bug: return `Turn::Fail` on error without releasing the held linear `Lock<'io>`
    /// handle (caught by `DriverHandler::finish_task(ExitKind::Normal)`).
    SkipUnlockOnError,
}

impl Plants for RefUpdatePlant {}

/// Options for constructing [`AtomicRefUpdateMachine`] (`#[blaze::args]`, rule 83).
#[blaze::args]
pub struct RefUpdateOpts<'io, 'a> {
    /// Directory scope holding both `lock_path` and `ref_path`.
    pub dir: Dir<'io, ReadWrite>,
    /// Lock file path (e.g. `.git/refs/heads/main.lock`).
    pub lock_path: FileName,
    /// Final target ref path (e.g. `.git/refs/heads/main`).
    pub ref_path: FileName,
    /// Caller-owned DMA buffer holding the 41-byte hex OID + `\n` payload.
    pub oid_buf: DmaBuf<'a>,
}

/// Terminal success outcome of [`AtomicRefUpdateMachine`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RefUpdated {
    pub ref_path: FileName,
    pub bytes: u64,
}

/// Terminal failure outcome of [`AtomicRefUpdateMachine`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RefUpdateError {
    /// Another writer holds the exclusive advisory lock on `lock_path`.
    Locked { lock_path: FileName },
    /// Underlying filesystem error.
    Fs(FsError),
    /// External cancellation / deadline expiry after bounded cleanup.
    Cancelled(CancelReason),
    /// Internal state/answer protocol mismatch.
    UnexpectedState(&'static str),
}

impl fmt::Display for RefUpdateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RefUpdateError::Locked { lock_path } => {
                write!(f, "git ref update contended on lock {lock_path}")
            }
            RefUpdateError::Fs(err) => write!(f, "git ref update failed: {err}"),
            RefUpdateError::Cancelled(reason) => {
                write!(f, "git ref update cancelled ({reason:?})")
            }
            RefUpdateError::UnexpectedState(msg) => {
                write!(f, "git ref update unexpected state: {msg}")
            }
        }
    }
}

enum RenameFrom {
    Flushed(FlushedProof),
    Unsynced(FileName),
}

enum State<'io, 'a> {
    Init {
        lock_path: FileName,
        ref_path: FileName,
        oid_buf: DmaBuf<'a>,
    },
    Locking {
        lock_path: FileName,
        ref_path: FileName,
        oid_buf: DmaBuf<'a>,
    },
    Opening {
        lock_path: FileName,
        ref_path: FileName,
        oid_buf: DmaBuf<'a>,
        lock: Lock<'io>,
    },
    Writing {
        lock_path: FileName,
        ref_path: FileName,
        lock: Lock<'io>,
        file: File<'io, Unflushed>,
    },
    Flushing {
        ref_path: FileName,
        lock: Lock<'io>,
    },
    ClosingBeforeRename {
        ref_path: FileName,
        lock: Lock<'io>,
        from: RenameFrom,
    },
    Renaming {
        ref_path: FileName,
        lock: Lock<'io>,
        sync_dir: bool,
    },
    SyncingDir {
        ref_path: FileName,
        lock: Lock<'io>,
    },
    Unlocking {
        ref_path: FileName,
    },
    ClosingFileOnError {
        lock: Lock<'io>,
        err: FsError,
    },
    UnlockingOnError {
        err: FsError,
    },
    ClosingFileOnCancel {
        lock: Lock<'io>,
        reason: CancelReason,
    },
    UnlockingOnCancel {
        reason: CancelReason,
    },
    ClosingUnexpected {
        pending: Option<FsRequest<'io, 'a>>,
        second: Option<FsRequest<'io, 'a>>,
        message: &'static str,
    },
}

/// Intentionally abandons a linear [`Lock`] handle without issuing [`FsRequest::Unlock`] ONLY
/// under the [`RefUpdatePlant::SkipUnlockOnError`] DST planted-bug seam, so
/// `DriverHandler::finish_task` proves it catches leaked handles (rules 43 & 53).
#[blaze::consumes]
#[inline]
fn abandon_lock_for_planted_bug(_lock: Lock<'_>) {}

fn cleanup_unexpected_answer<'io, 'a>(answer: FsAnswer<'io, 'a, '_>) -> Option<FsRequest<'io, 'a>> {
    match answer {
        FsAnswer::OpenedWrite(Ok(file)) => Some(FsRequest::Close(file.close())),
        FsAnswer::OpenedRead(Ok(file)) => Some(FsRequest::Close(file.close())),
        FsAnswer::Flushed(Ok((file, _))) => Some(FsRequest::Close(file.close())),
        FsAnswer::Flushed(Err((file, _))) => Some(FsRequest::Close(file.close())),
        FsAnswer::Locked(Ok(LockOutcome::Acquired(lock))) => Some(FsRequest::Unlock(lock.unlock())),
        FsAnswer::ReadInto(Ok(filled)) | FsAnswer::ReadAll(Ok(filled)) => {
            filled.buf.release();
            None
        }
        FsAnswer::ReadInto(Err(be))
        | FsAnswer::ReadAll(Err(be))
        | FsAnswer::Written(Err(be))
        | FsAnswer::WrittenDurable(Err(be)) => {
            be.buf.release();
            None
        }
        FsAnswer::Written(Ok(buf)) | FsAnswer::WrittenDurable(Ok(buf)) => {
            buf.release();
            None
        }
        FsAnswer::OpenedWrite(Err(_))
        | FsAnswer::OpenedRead(Err(_))
        | FsAnswer::Closed(_)
        | FsAnswer::Read(_)
        | FsAnswer::Renamed(_)
        | FsAnswer::SyncedDir(_)
        | FsAnswer::Stat(_)
        | FsAnswer::Listed(_)
        | FsAnswer::Removed(_)
        | FsAnswer::MadeDir(_)
        | FsAnswer::RemovedDir(_)
        | FsAnswer::Truncated(_)
        | FsAnswer::Locked(Ok(LockOutcome::Contended))
        | FsAnswer::Locked(Err(_))
        | FsAnswer::Unlocked(_)
        | FsAnswer::CopiedData(_) => None,
    }
}

/// Explicit typestate sans-IO machine performing a lock-protected atomic Git ref update over
/// [`FsRequest`].
pub struct AtomicRefUpdateMachine<'io, 'a, P: Planted<RefUpdatePlant> = NoPlant> {
    dir: Dir<'io, ReadWrite>,
    bytes: u64,
    state: State<'io, 'a>,
    plant: P,
}

impl<'io, 'a> AtomicRefUpdateMachine<'io, 'a, NoPlant> {
    /// Creates a production [`AtomicRefUpdateMachine`] with zero planted bugs.
    #[inline]
    pub fn new(opts: RefUpdateOpts<'io, 'a>) -> Self {
        let bytes = u64::try_from(opts.oid_buf.len()).unwrap_or(u64::MAX);
        Self {
            dir: opts.dir,
            bytes,
            state: State::Init {
                lock_path: opts.lock_path,
                ref_path: opts.ref_path,
                oid_buf: opts.oid_buf,
            },
            plant: NoPlant,
        }
    }
}

impl<'io, 'a, P: Planted<RefUpdatePlant>> AtomicRefUpdateMachine<'io, 'a, P> {
    /// Creates an [`AtomicRefUpdateMachine`] carrying a planted-bug seam for DST controls.
    #[inline]
    pub fn with_plant(opts: RefUpdateOpts<'io, 'a>, plant: P) -> Self {
        let bytes = u64::try_from(opts.oid_buf.len()).unwrap_or(u64::MAX);
        Self {
            dir: opts.dir,
            bytes,
            state: State::Init {
                lock_path: opts.lock_path,
                ref_path: opts.ref_path,
                oid_buf: opts.oid_buf,
            },
            plant,
        }
    }

    fn unlock_or_fail_on_error(
        dir: Dir<'io, ReadWrite>,
        bytes: u64,
        plant: P,
        lock: Lock<'io>,
        err: FsError,
    ) -> Turn<Self, FsRequest<'io, 'a>, RefUpdated, RefUpdateError> {
        if plant.has(RefUpdatePlant::SkipUnlockOnError) {
            abandon_lock_for_planted_bug(lock);
            Turn::Fail(RefUpdateError::Fs(err))
        } else {
            Turn::Ask {
                request: FsRequest::Unlock(lock.unlock()),
                next: Self { dir, bytes, state: State::UnlockingOnError { err }, plant },
            }
        }
    }
}

impl<'io, 'a, P: Planted<RefUpdatePlant>> Machine<()> for AtomicRefUpdateMachine<'io, 'a, P> {
    type Req = FsRequest<'io, 'a>;
    type Out = RefUpdated;
    type Err = RefUpdateError;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        const MSG: &str = "AtomicRefUpdateMachine::start called on non-Init state";
        let Self { dir, bytes, state, plant } = self;
        match state {
            State::Init { lock_path, ref_path, oid_buf } => {
                // OpenWrite truncates its target. Only open the sibling lock of
                // this ref, whether the caller scoped the directory at .git or above.
                let path = ref_path.as_str();
                let name = path.strip_prefix(".git/").unwrap_or(path);
                if lock_path.as_str().strip_suffix(".lock") != Some(path)
                    || !crate::valid_path(name.as_bytes())
                    || !blaze_git::refs::ref_name_safe(name)
                {
                    oid_buf.release();
                    return Turn::Fail(RefUpdateError::UnexpectedState("invalid ref or lock path"));
                }
                let line = oid_buf.as_slice();
                if !line.strip_suffix(b"\n").is_some_and(|hex| {
                    hex.len() == 40
                        && hex.iter().all(u8::is_ascii_hexdigit)
                        && hex.iter().any(|&byte| byte != b'0')
                }) {
                    oid_buf.release();
                    return Turn::Fail(RefUpdateError::UnexpectedState("invalid Git ref OID line"));
                }
                let req = dir.lock(LockOpts {
                    path: lock_path.share(),
                    mode: LockMode::Exclusive,
                });
                Turn::Ask {
                    request: FsRequest::Lock(req),
                    next: Self {
                        dir,
                        bytes,
                        state: State::Locking { lock_path, ref_path, oid_buf },
                        plant,
                    },
                }
            }
            State::Locking { oid_buf, .. } => {
                oid_buf.release();
                Turn::Fail(RefUpdateError::UnexpectedState(MSG))
            }
            State::Opening { oid_buf, lock, .. } => {
                oid_buf.release();
                Turn::Ask {
                    request: FsRequest::Unlock(lock.unlock()),
                    next: Self {
                        dir,
                        bytes,
                        state: State::ClosingUnexpected { pending: None, second: None, message: MSG },
                        plant,
                    },
                }
            }
            State::Writing { lock, file, .. } => Turn::Ask {
                request: FsRequest::Close(file.close()),
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingUnexpected {
                        pending: Some(FsRequest::Unlock(lock.unlock())),
                        second: None,
                        message: MSG,
                    },
                    plant,
                },
            },
            State::Flushing { lock, .. }
            | State::ClosingBeforeRename { lock, .. }
            | State::Renaming { lock, .. }
            | State::SyncingDir { lock, .. }
            | State::ClosingFileOnError { lock, .. }
            | State::ClosingFileOnCancel { lock, .. } => Turn::Ask {
                request: FsRequest::Unlock(lock.unlock()),
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingUnexpected { pending: None, second: None, message: MSG },
                    plant,
                },
            },
            State::ClosingUnexpected { pending: Some(req), second, message } => Turn::Ask {
                request: req,
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingUnexpected { pending: second, second: None, message },
                    plant,
                },
            },
            State::ClosingUnexpected { pending: None, second: Some(req), message } => Turn::Ask {
                request: req,
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingUnexpected { pending: None, second: None, message },
                    plant,
                },
            },
            State::Unlocking { .. }
            | State::UnlockingOnError { .. }
            | State::UnlockingOnCancel { .. }
            | State::ClosingUnexpected { pending: None, second: None, .. } => {
                Turn::Fail(RefUpdateError::UnexpectedState(MSG))
            }
        }
    }

    fn resume(
        self,
        answer: FsAnswer<'io, 'a, '_>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        let Self { dir, bytes, state, plant } = self;
        match (state, answer) {
            (
                State::Locking { lock_path, ref_path, oid_buf },
                FsAnswer::Locked(Ok(LockOutcome::Acquired(lock))),
            ) => {
                let req = dir.open_write(OpenOpts {
                    path: lock_path.share(),
                    create: true,
                    truncate: true,
                });
                Turn::Ask {
                    request: FsRequest::OpenWrite(req),
                    next: Self {
                        dir,
                        bytes,
                        state: State::Opening { lock_path, ref_path, oid_buf, lock },
                        plant,
                    },
                }
            }
            (
                State::Locking { lock_path, oid_buf, .. },
                FsAnswer::Locked(Ok(LockOutcome::Contended)),
            ) => {
                oid_buf.release();
                Turn::Fail(RefUpdateError::Locked { lock_path })
            }
            (State::Locking { oid_buf, .. }, FsAnswer::Locked(Err(err))) => {
                oid_buf.release();
                Turn::Fail(RefUpdateError::Fs(err))
            }
            (
                State::Opening { lock_path, ref_path, oid_buf, lock },
                FsAnswer::OpenedWrite(Ok(file)),
            ) => {
                let req = file.write_from(WriteFromOpts { at: ByteOffset(0), buf: oid_buf });
                Turn::Ask {
                    request: FsRequest::WriteFrom(req),
                    next: Self {
                        dir,
                        bytes,
                        state: State::Writing { lock_path, ref_path, lock, file },
                        plant,
                    },
                }
            }
            (State::Opening { oid_buf, lock, .. }, FsAnswer::OpenedWrite(Err(err))) => {
                oid_buf.release();
                Self::unlock_or_fail_on_error(dir, bytes, plant, lock, err)
            }
            (
                State::Writing { lock_path, ref_path, lock, file },
                FsAnswer::Written(Ok(buf)),
            ) => {
                buf.release();
                if plant.has(RefUpdatePlant::SkipFlushBeforeRename) {
                    Turn::Ask {
                        request: FsRequest::Close(file.close()),
                        next: Self {
                            dir,
                            bytes,
                            state: State::ClosingBeforeRename {
                                ref_path,
                                lock,
                                from: RenameFrom::Unsynced(lock_path),
                            },
                            plant,
                        },
                    }
                } else {
                    Turn::Ask {
                        request: FsRequest::Flush(file.flush()),
                        next: Self {
                            dir,
                            bytes,
                            state: State::Flushing { ref_path, lock },
                            plant,
                        },
                    }
                }
            }
            (State::Writing { lock, file, .. }, FsAnswer::Written(Err(buf_err))) => {
                buf_err.buf.release();
                Turn::Ask {
                    request: FsRequest::Close(file.close()),
                    next: Self {
                        dir,
                        bytes,
                        state: State::ClosingFileOnError { lock, err: buf_err.error },
                        plant,
                    },
                }
            }
            (State::Flushing { ref_path, lock }, FsAnswer::Flushed(Ok((file, proof)))) => {
                Turn::Ask {
                    request: FsRequest::Close(file.close()),
                    next: Self {
                        dir,
                        bytes,
                        state: State::ClosingBeforeRename {
                            ref_path,
                            lock,
                            from: RenameFrom::Flushed(proof),
                        },
                        plant,
                    },
                }
            }
            (State::Flushing { lock, .. }, FsAnswer::Flushed(Err((file, err)))) => Turn::Ask {
                request: FsRequest::Close(file.close()),
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingFileOnError { lock, err },
                    plant,
                },
            },
            (
                State::ClosingBeforeRename { ref_path, lock, from },
                FsAnswer::Closed(Ok(())),
            ) => match from {
                RenameFrom::Flushed(flushed) => {
                    let req =
                        dir.rename_flushed(RenameFlushedOpts { flushed, to: ref_path.share() });
                    Turn::Ask {
                        request: FsRequest::RenameFlushed(req),
                        next: Self {
                            dir,
                            bytes,
                            state: State::Renaming { ref_path, lock, sync_dir: true },
                            plant,
                        },
                    }
                }
                RenameFrom::Unsynced(from) => {
                    let req =
                        dir.rename_unsynced(RenameUnsyncedOpts { from, to: ref_path.share() });
                    Turn::Ask {
                        request: FsRequest::RenameUnsynced(req),
                        next: Self {
                            dir,
                            bytes,
                            state: State::Renaming { ref_path, lock, sync_dir: false },
                            plant,
                        },
                    }
                }
            },
            // Each failure transfers a linear lock from a different state variant.
            (State::ClosingBeforeRename { lock, .. }, FsAnswer::Closed(Err(err))) => {
                Self::unlock_or_fail_on_error(dir, bytes, plant, lock, err)
            }
            (State::Renaming { lock, .. }, FsAnswer::Renamed(Err(err))) => {
                Self::unlock_or_fail_on_error(dir, bytes, plant, lock, err)
            }
            (State::SyncingDir { lock, .. }, FsAnswer::SyncedDir(Err(err))) => {
                Self::unlock_or_fail_on_error(dir, bytes, plant, lock, err)
            }
            (State::Renaming { ref_path, lock, sync_dir }, FsAnswer::Renamed(Ok(()))) => {
                if sync_dir {
                    Turn::Ask {
                        request: FsRequest::SyncDir(dir.sync_dir()),
                        next: Self {
                            dir,
                            bytes,
                            state: State::SyncingDir { ref_path, lock },
                            plant,
                        },
                    }
                } else {
                    Turn::Ask {
                        request: FsRequest::Unlock(lock.unlock()),
                        next: Self { dir, bytes, state: State::Unlocking { ref_path }, plant },
                    }
                }
            }
            (State::SyncingDir { ref_path, lock }, FsAnswer::SyncedDir(Ok(()))) => Turn::Ask {
                request: FsRequest::Unlock(lock.unlock()),
                next: Self { dir, bytes, state: State::Unlocking { ref_path }, plant },
            },
            (State::Unlocking { ref_path }, FsAnswer::Unlocked(Ok(()))) => {
                Turn::Done(RefUpdated { ref_path, bytes })
            }
            (State::Unlocking { .. }, FsAnswer::Unlocked(Err(err))) => {
                Turn::Fail(RefUpdateError::Fs(err))
            }
            (State::ClosingFileOnError { lock, err }, FsAnswer::Closed(_)) => {
                Self::unlock_or_fail_on_error(dir, bytes, plant, lock, err)
            }
            (State::UnlockingOnError { err }, FsAnswer::Unlocked(_)) => {
                Turn::Fail(RefUpdateError::Fs(err))
            }
            (State::ClosingFileOnCancel { lock, reason }, FsAnswer::Closed(_)) => Turn::Ask {
                request: FsRequest::Unlock(lock.unlock()),
                next: Self { dir, bytes, state: State::UnlockingOnCancel { reason }, plant },
            },
            (State::UnlockingOnCancel { reason }, FsAnswer::Unlocked(_)) => {
                Turn::Fail(RefUpdateError::Cancelled(reason))
            }
            (
                State::ClosingUnexpected { pending: Some(req), second, message },
                FsAnswer::Closed(_) | FsAnswer::Unlocked(_),
            ) => Turn::Ask {
                request: req,
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingUnexpected { pending: second, second: None, message },
                    plant,
                },
            },
            (
                State::ClosingUnexpected { pending: None, second: Some(req), message },
                FsAnswer::Closed(_) | FsAnswer::Unlocked(_),
            ) => Turn::Ask {
                request: req,
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingUnexpected { pending: None, second: None, message },
                    plant,
                },
            },
            (
                State::ClosingUnexpected { pending: None, second: None, message },
                FsAnswer::Closed(_) | FsAnswer::Unlocked(_),
            ) => Turn::Fail(RefUpdateError::UnexpectedState(message)),
            (state, answer) => {
                const MSG: &str = "FsAnswer did not match active waiting state";
                let (r1, r2) = match state {
                    State::Init { oid_buf, .. } | State::Locking { oid_buf, .. } => {
                        oid_buf.release();
                        (None, None)
                    }
                    State::Opening { oid_buf, lock, .. } => {
                        oid_buf.release();
                        (Some(FsRequest::Unlock(lock.unlock())), None)
                    }
                    State::Writing { lock, file, .. } => {
                        (Some(FsRequest::Close(file.close())), Some(FsRequest::Unlock(lock.unlock())))
                    }
                    State::Flushing { lock, .. }
                    | State::ClosingBeforeRename { lock, .. }
                    | State::Renaming { lock, .. }
                    | State::SyncingDir { lock, .. }
                    | State::ClosingFileOnError { lock, .. }
                    | State::ClosingFileOnCancel { lock, .. } => {
                        (Some(FsRequest::Unlock(lock.unlock())), None)
                    }
                    State::ClosingUnexpected { pending, second, .. } => (pending, second),
                    State::Unlocking { .. }
                    | State::UnlockingOnError { .. }
                    | State::UnlockingOnCancel { .. } => (None, None),
                };
                let r3 = cleanup_unexpected_answer(answer);
                // Pack up to 3 cleanup requests into `(first, pending, second)`.
                let (first, pending, second) = match (r1, r2, r3) {
                    (Some(a), b, c) => (Some(a), b, c),
                    (None, Some(b), c) => (Some(b), c, None),
                    (None, None, Some(c)) => (Some(c), None, None),
                    (None, None, None) => (None, None, None),
                };
                match (first, pending, second) {
                    (Some(req), pending, second) => Turn::Ask {
                        request: req,
                        next: Self {
                            dir,
                            bytes,
                            state: State::ClosingUnexpected { pending, second, message: MSG },
                            plant,
                        },
                    },
                    (None, Some(req), second) => Turn::Ask {
                        request: req,
                        next: Self {
                            dir,
                            bytes,
                            state: State::ClosingUnexpected { pending: None, second, message: MSG },
                            plant,
                        },
                    },
                    (None, None, Some(req)) => Turn::Ask {
                        request: req,
                        next: Self {
                            dir,
                            bytes,
                            state: State::ClosingUnexpected { pending: None, second: None, message: MSG },
                            plant,
                        },
                    },
                    (None, None, None) => Turn::Fail(RefUpdateError::UnexpectedState(MSG)),
                }
            }
        }
    }

    fn on_cancel(
        self,
        stopped: Stopped,
        _cx: &mut (),
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        let Self { dir, bytes, state, plant } = self;
        match state {
            State::Init { oid_buf, .. } | State::Locking { oid_buf, .. } => {
                oid_buf.release();
                CancelAction::Abandon
            }
            State::Opening { oid_buf, lock, .. } => {
                oid_buf.release();
                CancelAction::Cleanup(Turn::Ask {
                    request: FsRequest::Unlock(lock.unlock()),
                    next: Self {
                        dir,
                        bytes,
                        state: State::UnlockingOnCancel { reason: stopped.reason },
                        plant,
                    },
                })
            }
            State::Writing { lock, file, .. } => CancelAction::Cleanup(Turn::Ask {
                request: FsRequest::Close(file.close()),
                next: Self {
                    dir,
                    bytes,
                    state: State::ClosingFileOnCancel { lock, reason: stopped.reason },
                    plant,
                },
            }),
            State::Flushing { lock, .. }
            | State::ClosingBeforeRename { lock, .. }
            | State::Renaming { lock, .. }
            | State::SyncingDir { lock, .. }
            | State::ClosingFileOnError { lock, .. }
            | State::ClosingFileOnCancel { lock, .. } => CancelAction::Cleanup(Turn::Ask {
                request: FsRequest::Unlock(lock.unlock()),
                next: Self {
                    dir,
                    bytes,
                    state: State::UnlockingOnCancel { reason: stopped.reason },
                    plant,
                },
            }),
            State::ClosingUnexpected { pending: Some(req), second, message } => {
                CancelAction::Cleanup(Turn::Ask {
                    request: req,
                    next: Self {
                        dir,
                        bytes,
                        state: State::ClosingUnexpected { pending: second, second: None, message },
                        plant,
                    },
                })
            }
            State::ClosingUnexpected { pending: None, second: Some(req), message } => {
                CancelAction::Cleanup(Turn::Ask {
                    request: req,
                    next: Self {
                        dir,
                        bytes,
                        state: State::ClosingUnexpected { pending: None, second: None, message },
                        plant,
                    },
                })
            }
            State::Unlocking { .. }
            | State::UnlockingOnError { .. }
            | State::UnlockingOnCancel { .. }
            | State::ClosingUnexpected { pending: None, second: None, .. } => {
                CancelAction::Abandon
            }
        }
    }
}

/// Reflected state graph of [`AtomicRefUpdateMachine`], tracking BOTH linear handle slots
/// (`HandleSlot(0)` for `Lock<'io>`, `HandleSlot(1)` for `File<'io, _>`) and verified by
/// [`blaze_machine::verify_graph`].
pub fn atomic_ref_update_graph() -> MachineGraph<'static> {
    const INIT: StateId = StateId(0);
    const LOCKING: StateId = StateId(1);
    const OPENING: StateId = StateId(2);
    const WRITING: StateId = StateId(3);
    const FLUSHING: StateId = StateId(4);
    const CLOSING_BEFORE_RENAME: StateId = StateId(5);
    const RENAMING: StateId = StateId(6);
    const SYNCING_DIR: StateId = StateId(7);
    const UNLOCKING: StateId = StateId(8);
    const CLOSING_FILE_ON_ERROR: StateId = StateId(9);
    const UNLOCKING_ON_ERROR: StateId = StateId(10);
    const CLOSING_FILE_ON_CANCEL: StateId = StateId(11);
    const UNLOCKING_ON_CANCEL: StateId = StateId(12);

    const LOCK_HANDLE: HandleSlot = HandleSlot(0);
    const FILE_HANDLE: HandleSlot = HandleSlot(1);

    static STATES: [StateNode; 13] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: LOCKING, name: "Locking", loop_state: false, initial_handles: 0 },
        StateNode { id: OPENING, name: "Opening", loop_state: false, initial_handles: 0 },
        StateNode { id: WRITING, name: "Writing", loop_state: false, initial_handles: 0 },
        StateNode { id: FLUSHING, name: "Flushing", loop_state: false, initial_handles: 0 },
        StateNode {
            id: CLOSING_BEFORE_RENAME,
            name: "ClosingBeforeRename",
            loop_state: false,
            initial_handles: 0,
        },
        StateNode { id: RENAMING, name: "Renaming", loop_state: false, initial_handles: 0 },
        StateNode { id: SYNCING_DIR, name: "SyncingDir", loop_state: false, initial_handles: 0 },
        StateNode { id: UNLOCKING, name: "Unlocking", loop_state: false, initial_handles: 0 },
        StateNode {
            id: CLOSING_FILE_ON_ERROR,
            name: "ClosingFileOnError",
            loop_state: false,
            initial_handles: 0,
        },
        StateNode {
            id: UNLOCKING_ON_ERROR,
            name: "UnlockingOnError",
            loop_state: false,
            initial_handles: 0,
        },
        StateNode {
            id: CLOSING_FILE_ON_CANCEL,
            name: "ClosingFileOnCancel",
            loop_state: false,
            initial_handles: 0,
        },
        StateNode {
            id: UNLOCKING_ON_CANCEL,
            name: "UnlockingOnCancel",
            loop_state: false,
            initial_handles: 0,
        },
    ];

    static EDGES: [GraphEdge; 35] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "invalid_ref_update",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: LOCKING },
            handle_op: HandleOp::None,
            label: "acquire_lock",
        },
        GraphEdge {
            from: LOCKING,
            kind: EdgeKind::Ask { to: OPENING },
            handle_op: HandleOp::Open(LOCK_HANDLE),
            label: "lock_acquired_open_write",
        },
        GraphEdge {
            from: LOCKING,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "lock_contended_or_err",
        },
        GraphEdge {
            from: LOCKING,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "lock_cancel_abandon",
        },
        GraphEdge {
            from: OPENING,
            kind: EdgeKind::Ask { to: WRITING },
            handle_op: HandleOp::Open(FILE_HANDLE),
            label: "open_ok_write_oid",
        },
        GraphEdge {
            from: OPENING,
            kind: EdgeKind::Ask { to: UNLOCKING_ON_ERROR },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "open_err_unlock",
        },
        GraphEdge {
            from: OPENING,
            kind: EdgeKind::CancelCleanup { to: UNLOCKING_ON_CANCEL },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "open_cancel_unlock",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::Ask { to: FLUSHING },
            handle_op: HandleOp::None,
            label: "write_ok_flush",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::Ask { to: CLOSING_BEFORE_RENAME },
            handle_op: HandleOp::Close(FILE_HANDLE),
            label: "write_ok_planted_close",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::Ask { to: CLOSING_FILE_ON_ERROR },
            handle_op: HandleOp::Close(FILE_HANDLE),
            label: "write_err_close_file",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::CancelCleanup { to: CLOSING_FILE_ON_CANCEL },
            handle_op: HandleOp::Close(FILE_HANDLE),
            label: "write_cancel_close_file",
        },
        GraphEdge {
            from: FLUSHING,
            kind: EdgeKind::Ask { to: CLOSING_BEFORE_RENAME },
            handle_op: HandleOp::Close(FILE_HANDLE),
            label: "flush_ok_close_file",
        },
        GraphEdge {
            from: FLUSHING,
            kind: EdgeKind::Ask { to: CLOSING_FILE_ON_ERROR },
            handle_op: HandleOp::Close(FILE_HANDLE),
            label: "flush_err_close_file",
        },
        GraphEdge {
            from: FLUSHING,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "flush_cancel_abandon",
        },
        GraphEdge {
            from: CLOSING_BEFORE_RENAME,
            kind: EdgeKind::Ask { to: RENAMING },
            handle_op: HandleOp::None,
            label: "close_ok_rename",
        },
        GraphEdge {
            from: CLOSING_BEFORE_RENAME,
            kind: EdgeKind::Ask { to: UNLOCKING_ON_ERROR },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "close_err_unlock",
        },
        GraphEdge {
            from: CLOSING_BEFORE_RENAME,
            kind: EdgeKind::CancelCleanup { to: UNLOCKING_ON_CANCEL },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "close_cancel_unlock",
        },
        GraphEdge {
            from: RENAMING,
            kind: EdgeKind::Ask { to: SYNCING_DIR },
            handle_op: HandleOp::None,
            label: "rename_ok_sync_dir",
        },
        GraphEdge {
            from: RENAMING,
            kind: EdgeKind::Ask { to: UNLOCKING },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "rename_ok_planted_unlock",
        },
        GraphEdge {
            from: RENAMING,
            kind: EdgeKind::Ask { to: UNLOCKING_ON_ERROR },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "rename_err_unlock",
        },
        GraphEdge {
            from: RENAMING,
            kind: EdgeKind::CancelCleanup { to: UNLOCKING_ON_CANCEL },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "rename_cancel_unlock",
        },
        GraphEdge {
            from: SYNCING_DIR,
            kind: EdgeKind::Ask { to: UNLOCKING },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "sync_dir_ok_unlock",
        },
        GraphEdge {
            from: SYNCING_DIR,
            kind: EdgeKind::Ask { to: UNLOCKING_ON_ERROR },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "sync_dir_err_unlock",
        },
        GraphEdge {
            from: SYNCING_DIR,
            kind: EdgeKind::CancelCleanup { to: UNLOCKING_ON_CANCEL },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "sync_dir_cancel_unlock",
        },
        GraphEdge {
            from: UNLOCKING,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "unlock_ok_done",
        },
        GraphEdge {
            from: UNLOCKING,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "unlock_err_fail",
        },
        GraphEdge {
            from: UNLOCKING,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "unlock_cancel_abandon",
        },
        GraphEdge {
            from: CLOSING_FILE_ON_ERROR,
            kind: EdgeKind::Ask { to: UNLOCKING_ON_ERROR },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "error_close_then_unlock",
        },
        GraphEdge {
            from: CLOSING_FILE_ON_ERROR,
            kind: EdgeKind::CancelCleanup { to: UNLOCKING_ON_CANCEL },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "error_close_cancel_unlock",
        },
        GraphEdge {
            from: UNLOCKING_ON_ERROR,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "error_unlock_fail",
        },
        GraphEdge {
            from: UNLOCKING_ON_ERROR,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "error_unlock_abandon",
        },
        GraphEdge {
            from: CLOSING_FILE_ON_CANCEL,
            kind: EdgeKind::Ask { to: UNLOCKING_ON_CANCEL },
            handle_op: HandleOp::Close(LOCK_HANDLE),
            label: "cancel_close_then_unlock",
        },
        GraphEdge {
            from: CLOSING_FILE_ON_CANCEL,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "cancel_close_abandon",
        },
        GraphEdge {
            from: UNLOCKING_ON_CANCEL,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "cancel_unlock_done",
        },
    ];

    MachineGraph {
        name: "AtomicRefUpdate",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &EDGES,
    }
}

#[cfg(test)]
mod tests {
    use blaze_core::handle::{ExitKind, TaskId};
    use blaze_core::request::{DmaBuf, DriverHandlerError, FsError, SimHandler};
    use blaze_core::sim::{Faults, Sim};
    use blaze_core::{FileName, LockMode};
    use blaze_machine::{DriveError, DriveOpts, drive, emit_lean, verify_graph};
    use blaze_own::{Erased, FixedString, with_brand};

    use super::{
        AtomicRefUpdateMachine, RefUpdateError, RefUpdateOpts, RefUpdatePlant, RefUpdated,
        atomic_ref_update_graph,
    };

    static TEST_ALLOC: Erased<std::alloc::Global> = Erased::new(std::alloc::Global);
    const OID_LINE: &[u8] = b"0123456789abcdef0123456789abcdef01234567\n";

    #[test]
    fn invalid_updates_fail_before_opening_the_lock_or_ref() {
        let alloc = TEST_ALLOC.handle();
        let lock = FileName::new(".git/refs/heads/main.lock").unwrap();
        let target = FileName::new(".git/refs/heads/main").unwrap();
        for (path, line) in [
            (&target, OID_LINE),
            (&lock, &OID_LINE[..40]),
            (&lock, b"0123456789abcdef0123456789abcdef0123456g\n".as_slice()),
            (&lock, b"0000000000000000000000000000000000000000\n".as_slice()),
        ] {
            let mut sim = Sim::new(42, Faults::default());
            with_brand(|brand| {
                let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, alloc);
                let machine = AtomicRefUpdateMachine::new(RefUpdateOpts {
                    dir: handler.root(),
                    lock_path: (*path).clone(),
                    ref_path: target.clone(),
                    oid_buf: DmaBuf::from_slice_in(line, alloc),
                });
                let res = drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 16 });
                assert!(matches!(res, Err(DriveError::Machine(RefUpdateError::UnexpectedState(_)))));
                assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
            });
            assert!(!sim.exists(&lock));
            assert!(!sim.exists(&target));
        }
    }

    #[test]
    fn atomic_ref_update_graph_verifies_two_linear_handles_and_emits_lean() {
        let graph = atomic_ref_update_graph();
        assert_eq!(verify_graph(&graph), Ok(()));

        let mut lean = FixedString::<16384>::new();
        assert_eq!(emit_lean(&graph, &mut lean), Ok(()));
        let text = lean.text().expect("Lean output fits in 16384 bytes");
        assert!(text.contains("namespace AtomicRefUpdate"), "missing namespace:\n{text}");
        assert!(text.contains("inductive State where"), "missing State:\n{text}");
        // Verify both linear handle slots (`0` = Lock, `1` = File) appear in emitted transitions.
        assert!(text.contains("(1 <<< 0)"), "missing Lock HandleSlot(0) in Lean:\n{text}");
        assert!(text.contains("(1 <<< 1)"), "missing File HandleSlot(1) in Lean:\n{text}");
        assert!(
            text.contains("theorem verified_machine_no_leak"),
            "missing verified_machine_no_leak:\n{text}"
        );
        assert!(text.contains("end AtomicRefUpdate"), "missing end namespace:\n{text}");
    }

    #[test]
    fn atomic_ref_update_commits_durably_across_crash_over_sim_handler() {
        assert_eq!(OID_LINE.len(), 41);
        let alloc = TEST_ALLOC.handle();
        let lock_path = FileName::new(".git/refs/heads/main.lock").expect("valid lock path");
        let ref_path = FileName::new(".git/refs/heads/main").expect("valid ref path");

        // 1. Contended lock fails immediately without touching `ref_path` and leaks zero handles.
        let mut contended_sim = Sim::new(1, Faults::default());
        contended_sim.hold_lock(&lock_path, LockMode::Exclusive);
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut contended_sim, TaskId(1), brand, alloc);
            let root = handler.root();
            let oid_buf = DmaBuf::from_slice_in(OID_LINE, alloc);
            let machine = AtomicRefUpdateMachine::new(RefUpdateOpts {
                dir: root,
                lock_path: lock_path.clone(),
                ref_path: ref_path.clone(),
                oid_buf,
            });
            let res = drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 16 });
            assert_eq!(
                res,
                Err(DriveError::Machine(RefUpdateError::Locked { lock_path: lock_path.clone() }))
            );
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
        assert!(!contended_sim.exists(&ref_path), "contended update must not create ref_path");

        // 2. Durable happy path: commit via SimHandler, power-cut with `sim.crash()`, verify exact
        //    41-byte OID survives AND zero handles leaked.
        let mut sim = Sim::new(42, Faults::default());
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(2), brand, alloc);
            let root = handler.root();
            let oid_buf = DmaBuf::from_slice_in(OID_LINE, alloc);
            let machine = AtomicRefUpdateMachine::new(RefUpdateOpts {
                dir: root,
                lock_path: lock_path.clone(),
                ref_path: ref_path.clone(),
                oid_buf,
            });
            let outcome = drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 16 });
            assert_eq!(outcome, Ok(RefUpdated { ref_path: ref_path.clone(), bytes: 41 }));
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });

        sim.crash();
        assert!(sim.exists(&ref_path), "committed git ref missing after crash");
        assert_eq!(sim.contents(&ref_path), OID_LINE);
        assert!(!sim.exists(&lock_path), "lock file should be renamed away after commit");

        // 3. Planted-bug control: `SkipFlushBeforeRename` loses or tears durability on `Sim::crash`.
        let mut caught_durability_loss = false;
        for seed in 0u64..32 {
            let mut planted_sim = Sim::new(seed, Faults::default());
            with_brand(|brand| {
                let mut handler = SimHandler::new(&mut planted_sim, TaskId(3), brand, alloc);
                let root = handler.root();
                let oid_buf = DmaBuf::from_slice_in(OID_LINE, alloc);
                let machine = AtomicRefUpdateMachine::with_plant(
                    RefUpdateOpts {
                        dir: root,
                        lock_path: lock_path.clone(),
                        ref_path: ref_path.clone(),
                        oid_buf,
                    },
                    RefUpdatePlant::SkipFlushBeforeRename,
                );
                let outcome = drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 16 });
                assert_eq!(outcome, Ok(RefUpdated { ref_path: ref_path.clone(), bytes: 41 }));
                assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
            });
            planted_sim.crash();
            if !planted_sim.exists(&ref_path) || planted_sim.contents(&ref_path) != OID_LINE {
                caught_durability_loss = true;
                break;
            }
        }
        assert!(
            caught_durability_loss,
            "SkipFlushBeforeRename planted control must lose or tear ref on Sim::crash"
        );
    }

    #[test]
    fn atomic_ref_update_closes_and_unlocks_on_fault_with_planted_leak_control() {
        let alloc = TEST_ALLOC.handle();
        let dir_name = FileName::new(".git/refs/heads").expect("valid dir name");
        let lock_path = FileName::new(".git/refs/heads/feature.lock").expect("valid lock path");
        let ref_path = FileName::new(".git/refs/heads/feature").expect("valid ref path");

        // 1. Normal machine: `Sim::fill(dir, 0)` lets `Lock` and `OpenWrite` succeed and faults
        //    `WriteFrom` with `NoSpace`. The machine closes its `File` AND unlocks its `Lock`
        //    before failing, so `finish_task(ExitKind::Normal)` reports zero leaked handles.
        let mut sim = Sim::new(7, Faults::default());
        sim.fill(dir_name.clone(), 0);
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(10), brand, alloc);
            let root = handler.root();
            let oid_buf = DmaBuf::from_slice_in(OID_LINE, alloc);
            let machine = AtomicRefUpdateMachine::with_plant(
                RefUpdateOpts {
                    dir: root,
                    lock_path: lock_path.clone(),
                    ref_path: ref_path.clone(),
                    oid_buf,
                },
                RefUpdatePlant::None,
            );
            let res = drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 16 });
            assert!(
                matches!(
                    res,
                    Err(DriveError::Machine(RefUpdateError::Fs(FsError::NoSpace { .. })))
                ),
                "expected NoSpace fault on WriteFrom, got {res:?}"
            );
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
        assert!(!sim.exists(&ref_path), "failed ref update must not flip ref_path");

        // 2. Planted-bug control: `RefUpdatePlant::SkipUnlockOnError` closes the file but drops
        //    the linear `Lock<'io>` without issuing `Unlock`, so `finish_task(ExitKind::Normal)`
        //    catches the leaked handle!
        let mut planted_sim = Sim::new(7, Faults::default());
        planted_sim.fill(dir_name, 0);
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut planted_sim, TaskId(11), brand, alloc);
            let root = handler.root();
            let oid_buf = DmaBuf::from_slice_in(OID_LINE, alloc);
            let machine = AtomicRefUpdateMachine::with_plant(
                RefUpdateOpts {
                    dir: root,
                    lock_path: lock_path.clone(),
                    ref_path: ref_path.clone(),
                    oid_buf,
                },
                RefUpdatePlant::SkipUnlockOnError,
            );
            let res = drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 16 });
            assert!(
                matches!(
                    res,
                    Err(DriveError::Machine(RefUpdateError::Fs(FsError::NoSpace { .. })))
                ),
                "expected NoSpace fault on WriteFrom, got {res:?}"
            );
            let finish = handler.finish_task(ExitKind::Normal);
            assert!(
                matches!(
                    finish,
                    Err(DriverHandlerError::LeakedHandles(leaked))
                        if leaked.task == TaskId(11) && leaked.count == 1
                ),
                "expected DriverHandlerError::LeakedHandles for SkipUnlockOnError, got {finish:?}"
            );
        });
    }
}
