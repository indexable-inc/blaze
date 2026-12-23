//! Generic [`DriverHandler<'io, 'd, D>`] implementing `blaze_machine::Handler` over ANY
//! [`crate::Driver`] (`Native`, `Threads`, `Kqueue`, `Uring`, or `Sim`; rule 30 & rule 78).
//!
//! Manages generational [`HandleTable`]s for files, directories, stream connections, listeners,
//! datagram sockets, and advisory locks, buffers out-of-order/asynchronous completions (such as
//! `Done::Accepted` arriving during `Connect`), and sweeps ALL handle tables on task exit with
//! loud leak detection on [`ExitKind::Normal`] and clean driver teardown on
//! [`ExitKind::Cancelled`].

use core::fmt;

use blaze_machine::{Batch, BatchReady, Chain, Handler, Perform, Request};
use blaze_own::{Alloc, Brand, DropWith, FixedVec, LinearGuard, Share, cap::Vec, replace_linear};

use super::{DriverVec, FileOps, OpenFileEntry, fmt_into, resolve_path};
use crate::handle::{
    Conn as ConnHandle, ConnKind, Dir, DirKind, ExitKind, File, FileId, FileKind, Flushed, HandleError,
    HandleTable, HandleTableOpts, LeakedHandles, Listener, ListenerKind, Lock as LockHandle,
    LockKind, ReadOnly, ReadWrite, SocketKind, TaskId, Unflushed,
};
use crate::request::net::{
    Accept, CloseConn, Connect, Listen, NetError, RecvInto, SendFrom, Unlisten, share_address,
};
use crate::request::{
    BufError, ByteLen, ByteOffset, Close, CopyData, DmaBuf, FillRandom, FilledBuf, Flush,
    FlushedProof, FsAnswer, FsError, FsRequest, IoAnswer, IoRequest, LENT_READ_MAX, List, Lock,
    LockOutcome, MakeDir, OpenRead, OpenWrite, Read, ReadAll, ReadInto, Remove, RemoveDir,
    RenameFlushed, RenameUnsynced, Sleep, Stat, SyncDir, Truncate, Unlock, WriteDurable,
    WriteFrom,
};
use crate::sim::Sim;
use crate::wait::Deadline;
use crate::{
    Address, Completion, Conn as RawConn, Dgram, DirName, Done, Driver, Effect, FileName, Listing,
    Meta, RANDOM_MOST, RECV_MOST, Tag,
};

/// Upper bound on poll iterations waiting for one completion tag (rule 18 `bounded-progress`).
const MAX_POLL_ROUNDS: u32 = 1 << 16;

/// BatchReady carries a u16 index, while Batch accepts a usize number of requests.
/// Reject overflow before submitting any part of the batch on either backend.
pub(super) fn indexed_stats<'io, const CAP: usize>(
    batch: Batch<Stat<'io>, CAP>,
) -> Result<impl Iterator<Item = (u16, Stat<'io>)>, HandleError> {
    let items = batch.into_items();
    if items.len() > usize::from(u16::MAX) + 1 {
        for req in items {
            let _ = req.into_parts();
        }
        return Err(HandleError::TableFull { max_slots: u32::from(u16::MAX) + 1 });
    }
    Ok((0..=u16::MAX).zip(items))
}

pub(super) fn batch_full<T>(full: blaze_machine::Full<T>) -> HandleError {
    HandleError::TableFull { max_slots: u32::try_from(full.cap).unwrap_or(u32::MAX) }
}

/// Driver-level error from [`DriverHandler`] (e.g. a task exited normally with leaked handles,
/// a handle table hit its explicit bound, or a wait stalled with nothing in flight).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DriverHandlerError {
    LeakedHandles(LeakedHandles),
    TableFull(HandleError),
    Stalled { tag: Tag },
}

/// Alias preserving the Wave-1 `SimHandlerError` name for callers over `Sim`.
pub type SimHandlerError = DriverHandlerError;

impl fmt::Display for DriverHandlerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DriverHandlerError::LeakedHandles(l) => write!(f, "{l}"),
            DriverHandlerError::TableFull(e) => write!(f, "{e}"),
            DriverHandlerError::Stalled { tag } => {
                write!(f, "driver stalled waiting for completion of {tag:?}")
            }
        }
    }
}

struct OpenListenerEntry {
    tag: Tag,
    addr: Address,
}

struct OpenLockEntry {
    path: FileName,
    tag: Tag,
}

/// Generic `blaze_machine::Handler` driving typed [`FsRequest`] and [`IoRequest`] machines over
/// ANY [`crate::Driver`] (`Native`, `Threads`, `Kqueue`, `Uring`, `Sim`) with generational
/// branded handles, capped scratch buffers, explicit `NotFound`, completion demuxing, and loud
/// normal-exit leak detection across every handle table.
pub struct DriverHandler<'io, 'd, D: Driver> {
    driver: &'d mut D,
    task: TaskId,
    buffers: DriverBuffers<'io>,
    files: HandleTable<'io, FileKind, OpenFileEntry>,
    dirs: HandleTable<'io, DirKind, DirName>,
    conns: HandleTable<'io, ConnKind, RawConn>,
    listeners: HandleTable<'io, ListenerKind, OpenListenerEntry>,
    sockets: HandleTable<'io, SocketKind, Dgram>,
    locks: HandleTable<'io, LockKind, OpenLockEntry>,
    root_dir: Dir<'io, ReadWrite>,
    submit_buf: DriverVec<Effect>,
    poll_buf: DriverVec<Completion>,
    net_buf: DriverVec<u8>,
    next_tag: u64,
}

struct DriverBuffers<'io> {
    alloc: Alloc<'io>,
    scratch: Vec<u8>,
    inbox: Vec<Completion>,
}

impl DriverBuffers<'_> {
    fn enqueue(&mut self, completion: Completion) {
        with alloc = self.alloc { self.inbox.push(completion); }
    }
}

impl Drop for DriverBuffers<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.scratch, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.inbox, Vec::new()).drop_with(self.alloc);
    }
}

/// Deterministic handler specialized over [`Sim`] (zero duplication, rule 30 & rule 78).
pub type SimHandler<'io, 'sim> = DriverHandler<'io, 'sim, Sim>;

impl<'io, 'd, D: Driver> DriverHandler<'io, 'd, D> {
    /// Creates a `DriverHandler` bound to `driver`, branded with `brand`, and backed by `alloc`.
    pub fn new(
        driver: &'d mut D,
        task: TaskId,
        brand: Brand<'io>,
        alloc: Alloc<'io>,
    ) -> Self {
        let files = HandleTable::new(HandleTableOpts { brand, max_slots: 256, alloc });
        let (dirs, root_id) = HandleTable::with_initial(
            HandleTableOpts { brand, max_slots: 64, alloc },
            task,
            DirName::Root,
        );
        let conns = HandleTable::new(HandleTableOpts { brand, max_slots: 256, alloc });
        let listeners = HandleTable::new(HandleTableOpts { brand, max_slots: 64, alloc });
        let sockets = HandleTable::new(HandleTableOpts { brand, max_slots: 64, alloc });
        let locks = HandleTable::new(HandleTableOpts { brand, max_slots: 128, alloc });
        let root_dir = Dir::from_id(root_id);
        let scratch = with alloc = alloc {
            Vec::with_capacity(usize::try_from(LENT_READ_MAX.0).unwrap_or(usize::MAX))
        };
        Self {
            driver,
            task,
            buffers: DriverBuffers { alloc, scratch, inbox: Vec::new() },
            files,
            dirs,
            conns,
            listeners,
            sockets,
            locks,
            root_dir,
            submit_buf: DriverVec::default(),
            poll_buf: DriverVec::default(),
            net_buf: DriverVec::default(),
            next_tag: 1,
        }
    }

    #[inline]
    pub const fn root(&self) -> Dir<'io, ReadWrite> {
        self.root_dir
    }

    #[inline]
    pub fn driver(&self) -> &D {
        self.driver
    }

    #[inline]
    pub fn driver_mut(&mut self) -> &mut D {
        self.driver
    }

    /// Sweeps ALL handle tables (`files`, `conns`, `listeners`, `sockets`, `locks`) for this task.
    ///
    /// - Issues `Effect::Hangup` / `Effect::Unlisten` / `Effect::Unbind` / `Effect::Unlock` for
    ///   every reclaimed resource so the underlying driver never leaks OS/sim state.
    /// - On [`ExitKind::Normal`]: returns `Err(DriverHandlerError::LeakedHandles(..))` if ANY
    ///   handle across ANY table was left unclosed.
    /// - On [`ExitKind::Cancelled`]: returns `Ok(total_reclaimed)` only after confirmed
    ///   cleanup. Otherwise reports the number of resources whose cleanup failed.
    /// - A driver failure takes precedence, after every resource has been attempted.
    pub fn finish_task(&mut self, exit: ExitKind) -> Result<u32, DriverHandlerError> {
        let alloc = self.buffers.alloc;
        let mut leaked_conns = LinearGuard::new(Vec::<RawConn>::new(), |v| v.drop_with(alloc));
        let mut leaked_listeners = LinearGuard::new(Vec::<OpenListenerEntry>::new(), |v| v.drop_with(alloc));
        let mut leaked_sockets = LinearGuard::new(Vec::<Dgram>::new(), |v| v.drop_with(alloc));
        let mut leaked_locks = LinearGuard::new(Vec::<OpenLockEntry>::new(), |v| v.drop_with(alloc));

        let file_count = self.files.reclaim_cancelled(self.task, |_| {});
        let conn_count = self.conns.reclaim_cancelled(self.task, |c| with alloc = alloc { leaked_conns.push(c) });
        let listener_count =
            self.listeners.reclaim_cancelled(self.task, |l| with alloc = alloc { leaked_listeners.push(l) });
        let socket_count = self.sockets.reclaim_cancelled(self.task, |s| with alloc = alloc { leaked_sockets.push(s) });
        let lock_count = self.locks.reclaim_cancelled(self.task, |lk| with alloc = alloc { leaked_locks.push(lk) });

        let mut first_error = None;
        let mut unconfirmed = 0u32;
        let mut record = |result: Result<u32, DriverHandlerError>| match result {
            Ok(count) => unconfirmed = unconfirmed.saturating_add(count),
            Err(error) => {
                first_error.get_or_insert(error);
            }
        };
        for conn in leaked_conns.as_slice() {
            record(self.hangup(*conn).map(|result| u32::from(result.is_err())));
        }
        for entry in leaked_listeners.as_slice() {
            let result = self.unlisten_tag(entry.tag, Some(share_address(&entry.addr)));
            record(result.map(|result| match result {
                Ok(()) => 0,
                Err((_, count)) => count,
            }));
        }
        for sock in leaked_sockets.as_slice() {
            let tag = self.alloc_tag();
            let result = self.run_effect(Effect::Unbind { sock: *sock, tag });
            record(result.map(|done| u32::from(!matches!(done, Done::Unbound))));
        }
        for entry in leaked_locks.as_slice() {
            let tag = self.alloc_tag();
            let result = self.run_effect(Effect::Unlock { lock: entry.tag, tag });
            record(result.map(|done| u32::from(!matches!(done, Done::Unlocked))));
        }
        if let Some(error) = first_error {
            return Err(error);
        }

        let total = file_count
            .saturating_add(conn_count)
            .saturating_add(listener_count)
            .saturating_add(socket_count)
            .saturating_add(lock_count);
        let count = match exit {
            ExitKind::Cancelled => unconfirmed,
            ExitKind::Normal => total,
        };
        if count == 0 {
            Ok(total)
        } else {
            Err(DriverHandlerError::LeakedHandles(LeakedHandles { task: self.task, count }))
        }
    }

    fn alloc_tag(&mut self) -> Tag {
        let t = Tag(self.next_tag);
        self.next_tag += 1;
        t
    }

    fn submit_one(&mut self, effect: Effect) {
        self.submit_buf.clear();
        self.submit_buf.push(effect);
        self.driver.submit(&mut self.submit_buf);
    }

    fn drain_nonblocking(&mut self) {
        self.poll_buf.clear();
        self.driver.poll(&mut self.poll_buf, Deadline::PASSED);
        for comp in self.poll_buf.drain(..) {
            self.buffers.enqueue(comp);
        }
    }

    fn take_buffered(&mut self, target: Tag) -> Option<Done> {
        let idx = self.buffers.inbox.as_slice().iter().position(|c| c.tag == target)?;
        Some(self.buffers.inbox.remove_shift(idx).done)
    }

    fn wait_for_tag(&mut self, target: Tag) -> Result<Done, DriverHandlerError> {
        if let Some(done) = self.take_buffered(target) {
            return Ok(done);
        }
        for _ in 0..MAX_POLL_ROUNDS {
            self.poll_buf.clear();
            let n = self.driver.poll(&mut self.poll_buf, Deadline::NEVER);
            let mut found = None;
            for comp in self.poll_buf.drain(..) {
                if found.is_none() && comp.tag == target {
                    found = Some(comp.done);
                } else {
                    self.buffers.enqueue(comp);
                }
            }
            if let Some(done) = found {
                return Ok(done);
            }
            // A waker can end a poll without completing the outstanding effect.
            if n == 0 && self.driver.in_flight() == 0 {
                return Err(DriverHandlerError::Stalled { tag: target });
            }
        }
        Err(DriverHandlerError::Stalled { tag: target })
    }

    fn run_effect(&mut self, effect: Effect) -> Result<Done, DriverHandlerError> {
        let tag = effect.tag();
        self.submit_one(effect);
        self.wait_for_tag(tag)
    }

    fn unlisten_tag(
        &mut self,
        listen_tag: Tag,
        addr: Option<Address>,
    ) -> Result<Result<(), (NetError, u32)>, DriverHandlerError> {
        self.submit_one(Effect::Unlisten { tag: listen_tag });
        let mut driver_error = None;
        let mut closed = Ok(());
        let mut failed_peers = 0;
        for _ in 0..MAX_POLL_ROUNDS {
            let done = match self.wait_for_tag(listen_tag) {
                Ok(done) => done,
                Err(e) => return Err(driver_error.unwrap_or(e)),
            };
            let terminal = match done {
                Done::Unlistened => Ok(()),
                Done::Accepted { conn } => {
                    // Keep consuming accepts through the terminal completion even
                    // if closing one of these peers failed.
                    match self.hangup(conn) {
                        Ok(result) => {
                            failed_peers += u32::from(result.is_err());
                            closed = closed.and(result);
                        }
                        Err(e) => {
                            driver_error.get_or_insert(e);
                        }
                    }
                    continue;
                }
                Done::Failed(e) => Err(NetError::from_io(addr, e)),
                other => Err(NetError::Io {
                    addr,
                    message: fmt_into(format_args!("unexpected Unlisten completion: {other:?}")),
                }),
            };
            return match driver_error {
                Some(error) => Err(error),
                None => {
                    let count = failed_peers + u32::from(terminal.is_err());
                    Ok(closed.and(terminal).map_err(|error| (error, count)))
                }
            };
        }
        Err(driver_error.unwrap_or(DriverHandlerError::Stalled { tag: listen_tag }))
    }

    fn map_io_err(path: FileName, err: crate::IoError) -> FsError {
        let msg = err.0;
        // Some Sim errors have no separator after the path. Match complete
        // causes or OS error suffixes so words in a name cannot classify it.
        let cause = msg.rsplit(": ").next().unwrap_or(&msg);
        if matches!(cause, "No space left" | "No space left on device" | "ENOSPC" | "disk full")
            || cause == "No space left on device (os error 28)"
            || (cfg!(unix) && cause.ends_with("(os error 28)"))
            || (cfg!(windows)
                && (cause.ends_with("(os error 112)") || cause.ends_with("(os error 39)")))
        {
            FsError::NoSpace { path }
        } else if matches!(
            cause,
            "NotFound" | "not found" | "file not found" | "entity not found"
                | "No such file" | "No such file or directory"
                | "no such file" | "no such file or directory" | "no such directory"
        ) || cause.ends_with("(os error 2)")
            || (cfg!(windows) && cause.ends_with("(os error 3)"))
        {
            FsError::NotFound { path }
        } else {
            FsError::Io { path: Some(path), message: msg }
        }
    }

    fn map_dir_err(dir: DirName, err: crate::IoError) -> FsError {
        match dir {
            DirName::Named(path) => Self::map_io_err(path, err),
            DirName::Root => FsError::Io { path: None, message: err.0 },
        }
    }

    fn resolve_dir(base: &DirName, target: &DirName) -> DirName {
        match (base, target) {
            (DirName::Root, _) => target.share(),
            (DirName::Named(_), DirName::Root) => base.share(),
            (DirName::Named(_), DirName::Named(sub)) => {
                DirName::Named(resolve_path(base, sub))
            }
        }
    }

    // -----------------------------------------------------------------------
    // Direct non-closure-generic execution methods (one per concrete request;
    // eliminates monomorphization blowup across caller closures, rule 16 & 30)
    // -----------------------------------------------------------------------

    #[inline(never)]
    fn exec_open_write(
        &mut self,
        req: OpenWrite<'io>,
    ) -> Result<Result<File<'io, Unflushed>, FsError>, DriverHandlerError> {
        let OpenWrite { dir, path, create, truncate } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        self.files.check_capacity().map_err(DriverHandlerError::TableFull)?;
        if !create && !truncate {
            match self.exec_stat(dir.stat(path))? {
                Ok(Some(_)) => {}
                Ok(None) => return Ok(Err(FsError::NotFound { path: full_path })),
                Err(e) => return Ok(Err(e)),
            }
        }
        if truncate {
            let tag = self.alloc_tag();
            let effect = if create {
                Effect::Truncate { file: full_path.share(), len: 0, tag }
            } else {
                Effect::TruncateExisting { file: full_path.share(), len: 0, tag }
            };
            match self.run_effect(effect)? {
                Done::Truncated => {}
                Done::Failed(e) => return Ok(Err(Self::map_io_err(full_path, e))),
                other => {
                    return Ok(Err(FsError::Io {
                        path: Some(full_path),
                        message: fmt_into(format_args!("unexpected Truncate completion: {other:?}")),
                    }));
                }
            }
        } else if create {
            // An empty append creates without truncating even if another opener won.
            let tag = self.alloc_tag();
            match self.run_effect(Effect::Append {
                file: full_path.share(), bytes: DriverVec::default(), tag,
            })? {
                Done::Appended => {}
                Done::Failed(e) => return Ok(Err(Self::map_io_err(full_path, e))),
                other => return Ok(Err(FsError::Io {
                    path: Some(full_path),
                    message: fmt_into(format_args!("unexpected Append completion: {other:?}")),
                })),
            }
        }
        let id = self
            .files
            .insert(self.task, OpenFileEntry { path: full_path, writable: true })
            .map_err(DriverHandlerError::TableFull)?;
        Ok(Ok(File::from_id(id)))
    }

    #[inline(never)]
    fn exec_open_read(
        &mut self,
        req: OpenRead<'io>,
    ) -> Result<Result<File<'io, ReadOnly>, FsError>, DriverHandlerError> {
        let OpenRead { dir, path } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Stat { file: full_path.share(), tag })? {
            Done::Stat(Some(_)) => {}
            Done::Stat(None) => return Ok(Err(FsError::NotFound { path: full_path })),
            Done::Failed(e) => return Ok(Err(Self::map_io_err(full_path, e))),
            other => {
                return Ok(Err(FsError::Io {
                    path: Some(full_path),
                    message: fmt_into(format_args!("unexpected Stat completion: {other:?}")),
                }));
            }
        }
        let id = self
            .files
            .insert(self.task, OpenFileEntry { path: full_path, writable: false })
            .map_err(DriverHandlerError::TableFull)?;
        Ok(Ok(File::from_id(id)))
    }

    #[inline(never)]
    fn exec_read<'s>(
        &'s mut self,
        req: Read<'io>,
    ) -> Result<Result<&'s [u8], FsError>, DriverHandlerError> {
        let (file, at, len) = req.into_parts();
        if len.0 > LENT_READ_MAX.0 {
            return Ok(Err(FsError::LimitExceeded {
                requested: u64::from(len.0),
                max: u64::from(LENT_READ_MAX.0),
            }));
        }
        let path = match self.files.get(file) {
            Ok(entry) => entry.path.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let tag = self.alloc_tag();
        let want = usize::try_from(len.0).unwrap_or(usize::MAX);
        match self.run_effect(Effect::Read { file: path.share(), at: at.0, len: want, tag })? {
            Done::Read(bytes) if bytes.len() > want => Ok(Err(FsError::Io {
                path: Some(path),
                message: fmt_into(format_args!(
                    "Read returned {} bytes for {want} requested", bytes.len()
                )),
            })),
            Done::Read(bytes) => {
                self.buffers.scratch.clear();
                with alloc = self.buffers.alloc { self.buffers.scratch.extend_from_slice(&bytes); }
                Ok(Ok(self.buffers.scratch.as_slice()))
            }
            Done::Failed(e) => Ok(Err(Self::map_io_err(path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(path),
                message: fmt_into(format_args!("unexpected Read completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_read_into<'a>(
        &mut self,
        req: ReadInto<'io, 'a>,
    ) -> Result<Result<FilledBuf<'a>, BufError<'a, FsError>>, DriverHandlerError> {
        let ReadInto { file, at, mut buf } = req;
        let path = match self.files.get(file) {
            Ok(entry) => entry.path.share(),
            Err(e) => return Ok(Err(BufError { buf, error: FsError::StaleHandle(e) })),
        };
        let pre_sized = !buf.is_empty();
        let want = if pre_sized { buf.len() } else { buf.capacity() };
        let want = want.min(usize::try_from(u32::MAX).unwrap_or(usize::MAX));
        let tag = self.alloc_tag();
        let done = match self.run_effect(Effect::Read { file: path.share(), at: at.0, len: want, tag }) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match done {
            Done::Read(bytes) => {
                let n = bytes.len();
                let Some(filled) = buf.fill_from(&bytes, want) else {
                    return Ok(Err(BufError {
                        buf,
                        error: FsError::Io {
                            path: Some(path),
                            message: fmt_into(format_args!("Read returned {n} bytes for {want} requested")),
                        },
                    }));
                };
                Ok(Ok(FilledBuf { buf, filled }))
            }
            Done::Failed(e) => Ok(Err(BufError { buf, error: Self::map_io_err(path, e) })),
            other => Ok(Err(BufError {
                buf,
                error: FsError::Io {
                    path: Some(path),
                    message: fmt_into(format_args!("unexpected ReadInto completion: {other:?}")),
                },
            })),
        }
    }

    #[inline(never)]
    fn exec_read_all<'a>(
        &mut self,
        req: ReadAll<'io, 'a>,
    ) -> Result<Result<FilledBuf<'a>, BufError<'a, FsError>>, DriverHandlerError> {
        let ReadAll { dir, path, max, mut buf } = req;
        // FilledBuf must describe the entire file, even when MaxBytes is wider.
        let limit = max.0.min(u64::from(u32::MAX));
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(BufError { buf, error: FsError::StaleHandle(e) })),
        };
        let full_path = resolve_path(&base, &path);
        // Explicitly check existence so absent is NEVER misread as empty!
        let stat_tag = self.alloc_tag();
        let stat_done = match self.run_effect(Effect::Stat { file: full_path.share(), tag: stat_tag }) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match stat_done {
            Done::Stat(None) => {
                return Ok(Err(BufError { buf, error: FsError::NotFound { path: full_path } }));
            }
            Done::Stat(Some(meta)) if meta.len > limit => {
                return Ok(Err(BufError {
                    buf,
                    error: FsError::LimitExceeded { requested: meta.len, max: limit },
                }));
            }
            Done::Stat(Some(_)) => {}
            Done::Failed(e) => {
                return Ok(Err(BufError { buf, error: Self::map_io_err(full_path, e) }));
            }
            other => {
                return Ok(Err(BufError {
                    buf,
                    error: FsError::Io {
                        path: Some(full_path),
                        message: fmt_into(format_args!("unexpected Stat completion: {other:?}")),
                    },
                }));
            }
        }
        let tag = self.alloc_tag();
        let read_done = match self.run_effect(Effect::ReadAll { file: full_path.share(), tag }) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match read_done {
            Done::Read(bytes) => {
                let byte_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                let requested = usize::try_from(limit).unwrap_or(usize::MAX);
                let Some(filled) = ByteLen::completed(bytes.len(), requested) else {
                    return Ok(Err(BufError {
                        buf,
                        error: FsError::LimitExceeded { requested: byte_len, max: limit },
                    }));
                };
                buf.clear();
                buf.append(&bytes);
                Ok(Ok(FilledBuf { buf, filled }))
            }
            Done::Failed(e) => Ok(Err(BufError { buf, error: Self::map_io_err(full_path, e) })),
            other => Ok(Err(BufError {
                buf,
                error: FsError::Io {
                    path: Some(full_path),
                    message: fmt_into(format_args!("unexpected ReadAll completion: {other:?}")),
                },
            })),
        }
    }

    #[inline(never)]
    fn exec_rename_unsynced(
        &mut self,
        req: RenameUnsynced<'io>,
    ) -> Result<Result<(), FsError>, DriverHandlerError> {
        let RenameUnsynced { dir, from, to } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let from_full = resolve_path(&base, &from);
        let to_full = resolve_path(&base, &to);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::RenameUnsynced {
            from: from_full,
            to: to_full.share(),
            tag,
        })? {
            Done::Renamed => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_io_err(to_full, e))),
            other => Ok(Err(FsError::Io {
                path: Some(to_full),
                message: fmt_into(format_args!("unexpected RenameUnsynced completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_stat(
        &mut self,
        req: Stat<'io>,
    ) -> Result<Result<Option<Meta>, FsError>, DriverHandlerError> {
        let Stat { dir, path } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Stat { file: full_path.share(), tag })? {
            Done::Stat(meta) => Ok(Ok(meta)),
            Done::Failed(e) => Ok(Err(Self::map_io_err(full_path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(full_path),
                message: fmt_into(format_args!("unexpected Stat completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_list(&mut self, req: List<'io>) -> Result<Result<Listing, FsError>, DriverHandlerError> {
        let List { scope, dir } = req;
        let base = match self.dirs.get(scope.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let target = Self::resolve_dir(&base, &dir);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Entries { dir: target.share(), tag })? {
            Done::Entries(listing) => Ok(Ok(*listing)),
            Done::Failed(e) => Ok(Err(Self::map_dir_err(target, e))),
            other => Ok(Err(FsError::Io {
                path: target.name().map(Share::share),
                message: fmt_into(format_args!("unexpected Entries completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_remove(&mut self, req: Remove<'io>) -> Result<Result<(), FsError>, DriverHandlerError> {
        let Remove { dir, path } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Remove { file: full_path.share(), tag })? {
            Done::Removed => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_io_err(full_path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(full_path),
                message: fmt_into(format_args!("unexpected Remove completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_make_dir(
        &mut self,
        req: MakeDir<'io>,
    ) -> Result<Result<(), FsError>, DriverHandlerError> {
        let MakeDir { dir, path } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::MakeDir { dir: full_path.share(), tag })? {
            Done::MadeDir => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_io_err(full_path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(full_path),
                message: fmt_into(format_args!("unexpected MakeDir completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_remove_dir(
        &mut self,
        req: RemoveDir<'io>,
    ) -> Result<Result<(), FsError>, DriverHandlerError> {
        let RemoveDir { dir, path } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::RemoveDir { dir: full_path.share(), tag })? {
            Done::RemovedDir => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_io_err(full_path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(full_path),
                message: fmt_into(format_args!("unexpected RemoveDir completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_truncate(
        &mut self,
        req: Truncate<'io>,
    ) -> Result<Result<(), FsError>, DriverHandlerError> {
        let (file, len) = req.into_parts();
        let path = match self.files.get(file) {
            Ok(entry) if entry.writable => entry.path.share(),
            Ok(entry) => {
                return Ok(Err(FsError::Io {
                    path: Some(entry.path.share()),
                    message: "file handle is read-only".into(),
                }));
            }
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let tag = self.alloc_tag();
        match self.run_effect(Effect::TruncateExisting { file: path.share(), len: len.0, tag })? {
            Done::Truncated => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_io_err(path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(path),
                message: fmt_into(format_args!("unexpected TruncateExisting completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_lock(
        &mut self,
        req: Lock<'io>,
    ) -> Result<Result<LockOutcome<'io>, FsError>, DriverHandlerError> {
        let Lock { dir, path, mode } = req;
        self.locks.check_capacity().map_err(DriverHandlerError::TableFull)?;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let full_path = resolve_path(&base, &path);
        let lock_tag = self.alloc_tag();
        match self.run_effect(Effect::Lock { file: full_path.share(), mode, tag: lock_tag })? {
            Done::Locked => match self
                .locks
                .insert(self.task, OpenLockEntry { path: full_path, tag: lock_tag })
            {
                Ok(id) => Ok(Ok(LockOutcome::Acquired(LockHandle::from_id(id)))),
                Err(e) => {
                    // Release the acquired lock immediately so the driver never leaks.
                    let unlock_tag = self.alloc_tag();
                    let _ = self.run_effect(Effect::Unlock { lock: lock_tag, tag: unlock_tag });
                    Err(DriverHandlerError::TableFull(e))
                }
            },
            Done::Contended => Ok(Ok(LockOutcome::Contended)),
            Done::Failed(e) => Ok(Err(Self::map_io_err(full_path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(full_path),
                message: fmt_into(format_args!("unexpected Lock completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_unlock(&mut self, req: Unlock<'io>) -> Result<Result<(), FsError>, DriverHandlerError> {
        let lock = req.into_lock();
        let entry = match self.locks.remove(lock, self.task) {
            Ok(e) => e,
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Unlock { lock: entry.tag, tag })? {
            Done::Unlocked => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_io_err(entry.path, e))),
            other => Ok(Err(FsError::Io {
                path: Some(entry.path),
                message: fmt_into(format_args!("unexpected Unlock completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_copy_data(
        &mut self,
        req: CopyData<'io>,
    ) -> Result<Result<ByteOffset, FsError>, DriverHandlerError> {
        let CopyData { dir, from, to } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let from_full = resolve_path(&base, &from);
        let to_full = resolve_path(&base, &to);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::CopyData { from: from_full, to: to_full.share(), tag })? {
            Done::Copied { bytes } => Ok(Ok(ByteOffset(bytes))),
            Done::Failed(e) => Ok(Err(Self::map_io_err(to_full, e))),
            other => Ok(Err(FsError::Io {
                path: Some(to_full),
                message: fmt_into(format_args!("unexpected CopyData completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_write_durable<'a>(
        &mut self,
        req: WriteDurable<'io, 'a>,
    ) -> Result<Result<DmaBuf<'a>, BufError<'a, FsError>>, DriverHandlerError> {
        let WriteDurable { dir, path, buf } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(BufError { buf, error: FsError::StaleHandle(e) })),
        };
        let full_path = resolve_path(&base, &path);
        let tag = self.alloc_tag();
        let mut payload = DriverVec::default();
        payload.extend_from_slice(buf.as_slice());
        let done = match self.run_effect(Effect::Write { file: full_path.share(), bytes: payload, tag }) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match done {
            Done::Written => Ok(Ok(buf)),
            Done::Failed(e) => Ok(Err(BufError { buf, error: Self::map_io_err(full_path, e) })),
            other => Ok(Err(BufError {
                buf,
                error: FsError::Io {
                    path: Some(full_path),
                    message: fmt_into(format_args!("unexpected Write completion: {other:?}")),
                },
            })),
        }
    }

    #[inline(never)]
    fn exec_listen(
        &mut self,
        req: Listen<'io>,
    ) -> Result<Result<Listener<'io>, NetError>, DriverHandlerError> {
        let Listen { addr, _brand: _ } = req;
        self.listeners.check_capacity().map_err(DriverHandlerError::TableFull)?;
        let listen_tag = self.alloc_tag();
        self.submit_one(Effect::Listen {
            at: share_address(&addr),
            options: crate::sockopt::Tcp::DEFAULT,
            tag: listen_tag,
        });
        // Check for an immediate bind error without blocking (a healthy listen emits
        // no completion until a peer connects).
        self.drain_nonblocking();
        // Leave immediate accepts in FIFO order, including before a terminal failure.
        let first = self.buffers.inbox.as_slice().iter().find(|c| c.tag == listen_tag);
        if matches!(first.map(|c| &c.done), Some(Done::Failed(_))) {
            if let Some(Done::Failed(e)) = self.take_buffered(listen_tag) {
                return Ok(Err(NetError::from_io(Some(addr), e)));
            }
        }
        let id = match self
            .listeners
            .insert(self.task, OpenListenerEntry { tag: listen_tag, addr: share_address(&addr) })
        {
            Ok(id) => id,
            Err(e) => {
                let _ = self.unlisten_tag(listen_tag, Some(addr));
                return Err(DriverHandlerError::TableFull(e));
            }
        };
        Ok(Ok(Listener::from_id(id)))
    }

    #[inline(never)]
    fn exec_accept(
        &mut self,
        req: Accept<'io>,
    ) -> Result<Result<ConnHandle<'io>, NetError>, DriverHandlerError> {
        let listener = req.into_listener();
        let (listen_tag, addr) = match self.listeners.get(listener) {
            Ok(entry) => (entry.tag, share_address(&entry.addr)),
            Err(e) => return Ok(Err(NetError::StaleHandle(e))),
        };
        self.conns.check_capacity().map_err(DriverHandlerError::TableFull)?;
        match self.wait_for_tag(listen_tag)? {
            Done::Accepted { conn } => {
                let id = match self.conns.insert(self.task, conn) {
                    Ok(id) => id,
                    Err(e) => {
                        let hangup_tag = self.alloc_tag();
                        let _ = self.run_effect(Effect::Hangup { conn, tag: hangup_tag });
                        return Err(DriverHandlerError::TableFull(e));
                    }
                };
                Ok(Ok(ConnHandle::from_id(id)))
            }
            Done::Unlistened => {
                let _ = self.listeners.remove(listener, self.task);
                Ok(Err(NetError::Closed))
            }
            Done::Failed(e) => {
                let _ = self.listeners.remove(listener, self.task);
                Ok(Err(NetError::from_io(Some(addr), e)))
            }
            other => Ok(Err(NetError::Io {
                addr: Some(addr),
                message: fmt_into(format_args!("unexpected Accept completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_connect(
        &mut self,
        req: Connect<'io>,
    ) -> Result<Result<ConnHandle<'io>, NetError>, DriverHandlerError> {
        let Connect { addr, _brand: _ } = req;
        self.conns.check_capacity().map_err(DriverHandlerError::TableFull)?;
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Connect {
            at: share_address(&addr),
            options: crate::sockopt::Tcp::DEFAULT,
            tag,
        })? {
            Done::Connected { conn } => {
                let id = match self.conns.insert(self.task, conn) {
                    Ok(id) => id,
                    Err(e) => {
                        let hangup_tag = self.alloc_tag();
                        let _ = self.run_effect(Effect::Hangup { conn, tag: hangup_tag });
                        return Err(DriverHandlerError::TableFull(e));
                    }
                };
                Ok(Ok(ConnHandle::from_id(id)))
            }
            Done::Failed(e) => Ok(Err(NetError::from_io(Some(addr), e))),
            other => Ok(Err(NetError::Io {
                addr: Some(addr),
                message: fmt_into(format_args!("unexpected Connect completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_send_from<'a>(
        &mut self,
        req: SendFrom<'io, 'a>,
    ) -> Result<Result<DmaBuf<'a>, BufError<'a, NetError>>, DriverHandlerError> {
        let SendFrom { conn, buf } = req;
        let raw_conn = match self.conns.get(conn) {
            Ok(c) => *c,
            Err(e) => return Ok(Err(BufError { buf, error: NetError::StaleHandle(e) })),
        };
        let tag = self.alloc_tag();
        let mut payload = core::mem::take(&mut self.net_buf);
        payload.clear();
        payload.extend_from_slice(buf.as_slice());
        let done = match self.run_effect(Effect::Send { conn: raw_conn, bytes: payload, tag }) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match done {
            Done::Sent(returned) => {
                self.net_buf = returned;
                Ok(Ok(buf))
            }
            Done::Broken { buffer, error } => {
                self.net_buf = buffer;
                Ok(Err(BufError { buf, error: NetError::from_io(None, error) }))
            }
            Done::Failed(e) => Ok(Err(BufError { buf, error: NetError::from_io(None, e) })),
            other => Ok(Err(BufError {
                buf,
                error: NetError::Io {
                    addr: None,
                    message: fmt_into(format_args!("unexpected Send completion: {other:?}")),
                },
            })),
        }
    }

    #[inline(never)]
    fn exec_recv_into<'a>(
        &mut self,
        req: RecvInto<'io, 'a>,
    ) -> Result<Result<FilledBuf<'a>, BufError<'a, NetError>>, DriverHandlerError> {
        let RecvInto { conn, mut buf } = req;
        let raw_conn = match self.conns.get(conn) {
            Ok(c) => *c,
            Err(e) => return Ok(Err(BufError { buf, error: NetError::StaleHandle(e) })),
        };
        let pre_sized = !buf.is_empty();
        let want = if pre_sized { buf.len() } else { buf.capacity() };
        let most = want.min(RECV_MOST);
        if most == 0 {
            return Ok(Ok(FilledBuf { buf, filled: ByteLen(0) }));
        }
        let tag = self.alloc_tag();
        let mut into = core::mem::take(&mut self.net_buf);
        into.clear();
        let done = match self.run_effect(Effect::Recv { conn: raw_conn, most, into, tag }) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match done {
            Done::Read(bytes) => {
                let n = bytes.len();
                let Some(filled) = buf.fill_from(&bytes, most) else {
                    self.net_buf = bytes;
                    return Ok(Err(BufError {
                        buf,
                        error: NetError::Io {
                            addr: None,
                            message: fmt_into(format_args!("Recv returned {n} bytes for {most} requested")),
                        },
                    }));
                };
                self.net_buf = bytes;
                Ok(Ok(FilledBuf { buf, filled }))
            }
            Done::Broken { buffer, error } => {
                self.net_buf = buffer;
                Ok(Err(BufError { buf, error: NetError::from_io(None, error) }))
            }
            Done::Failed(e) => Ok(Err(BufError { buf, error: NetError::from_io(None, e) })),
            other => Ok(Err(BufError {
                buf,
                error: NetError::Io {
                    addr: None,
                    message: fmt_into(format_args!("unexpected Recv completion: {other:?}")),
                },
            })),
        }
    }

    #[inline(never)]
    fn exec_close_conn(
        &mut self,
        req: CloseConn<'io>,
    ) -> Result<Result<(), NetError>, DriverHandlerError> {
        let conn = req.into_conn();
        let raw_conn = match self.conns.remove(conn, self.task) {
            Ok(c) => c,
            Err(e) => return Ok(Err(NetError::StaleHandle(e))),
        };
        self.hangup(raw_conn)
    }

    fn hangup(&mut self, conn: RawConn) -> Result<Result<(), NetError>, DriverHandlerError> {
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Hangup { conn, tag })? {
            Done::HungUp => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(NetError::from_io(None, e))),
            other => Ok(Err(NetError::Io {
                addr: None,
                message: fmt_into(format_args!("unexpected Hangup completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_unlisten(
        &mut self,
        req: Unlisten<'io>,
    ) -> Result<Result<(), NetError>, DriverHandlerError> {
        let listener = req.into_listener();
        let entry = match self.listeners.remove(listener, self.task) {
            Ok(e) => e,
            Err(e) => return Ok(Err(NetError::StaleHandle(e))),
        };
        self.unlisten_tag(entry.tag, Some(entry.addr))
            .map(|result| result.map_err(|(error, _)| error))
    }

    #[inline(never)]
    fn exec_sleep(&mut self, req: Sleep) -> Result<(), DriverHandlerError> {
        let after = req.into_after();
        let tag = self.alloc_tag();
        if matches!(self.run_effect(Effect::Timer { after, tag })?, Done::Fired) {
            Ok(())
        } else {
            Err(DriverHandlerError::Stalled { tag })
        }
    }

    #[inline(never)]
    fn exec_fill_random<'a>(
        &mut self,
        req: FillRandom<'a>,
    ) -> Result<Result<DmaBuf<'a>, BufError<'a, FsError>>, DriverHandlerError> {
        let FillRandom { mut buf } = req;
        let pre_sized = !buf.is_empty();
        let want = if pre_sized { buf.len() } else { buf.capacity() };
        if want > RANDOM_MOST {
            return Ok(Err(BufError {
                buf,
                error: FsError::LimitExceeded {
                    requested: u64::try_from(want).unwrap_or(u64::MAX),
                    max: u64::try_from(RANDOM_MOST).unwrap_or(u64::MAX),
                },
            }));
        }
        let tag = self.alloc_tag();
        let done = match self.run_effect(Effect::Random { len: want, tag }) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match done {
            Done::Random(bytes) => {
                if bytes.len() != want {
                    return Ok(Err(BufError {
                        buf,
                        error: FsError::Io {
                            path: None,
                            message: fmt_into(format_args!(
                                "Random returned {} bytes for {want} requested", bytes.len()
                            )),
                        },
                    }));
                }
                if pre_sized {
                    buf.as_mut_slice().copy_from_slice(&bytes);
                } else {
                    buf.append(&bytes);
                }
                Ok(Ok(buf))
            }
            Done::Failed(e) => Ok(Err(BufError {
                buf,
                error: FsError::Io { path: None, message: e.0 },
            })),
            other => Ok(Err(BufError {
                buf,
                error: FsError::Io {
                    path: None,
                    message: fmt_into(format_args!("unexpected Random completion: {other:?}")),
                },
            })),
        }
    }

    #[inline(never)]
    fn exec_batch_stat<const CAP: usize>(
        &mut self,
        batch: Batch<Stat<'io>, CAP>,
    ) -> Result<
        blaze_machine::FixedVec<BatchReady<Result<Option<Meta>, FsError>>, CAP>,
        DriverHandlerError,
    > {
        let mut ready: blaze_machine::FixedVec<BatchReady<Result<Option<Meta>, FsError>>, CAP> =
            blaze_machine::FixedVec::new();
        let mut pending: FixedVec<(Tag, u16, FileName), CAP> = FixedVec::new();
        self.submit_buf.clear();

        let items = indexed_stats(batch).map_err(DriverHandlerError::TableFull)?;
        for (index, Stat { dir, path }) in items {
            let base = match self.dirs.get(dir.id()) {
                Ok(d) => d.share(),
                Err(e) => {
                    ready.push(BatchReady { index, answer: Err(FsError::StaleHandle(e)) })
                        .map_err(batch_full).map_err(DriverHandlerError::TableFull)?;
                    continue;
                }
            };
            let full_path = resolve_path(&base, &path);
            let tag = self.alloc_tag();
            self.submit_buf.push(Effect::Stat { file: full_path.share(), tag });
            pending.push((tag, index, full_path))
                .map_err(batch_full).map_err(DriverHandlerError::TableFull)?;
        }

        if pending.is_empty() {
            return Ok(ready);
        }

        // True batched fan-out: submit all valid `Stat` effects in a single driver call.
        self.driver.submit(&mut self.submit_buf);

        for _ in 0..MAX_POLL_ROUNDS {
            self.poll_buf.clear();
            let n = self.driver.poll(&mut self.poll_buf, Deadline::NEVER);
            for comp in self.poll_buf.drain(..) {
                if let Some(pos) = pending.as_slice().iter().position(|(t, _, _)| *t == comp.tag) {
                    let (_, index, full_path) = pending.remove_swap(pos);
                    let answer = match comp.done {
                        Done::Stat(meta) => Ok(meta),
                        Done::Failed(e) => Err(Self::map_io_err(full_path, e)),
                        other => Err(FsError::Io {
                            path: Some(full_path),
                            message: fmt_into(format_args!(
                                "unexpected Stat completion in batch: {other:?}"
                            )),
                        }),
                    };
                    ready.push(BatchReady { index, answer })
                        .map_err(batch_full).map_err(DriverHandlerError::TableFull)?;
                } else {
                    self.buffers.enqueue(comp);
                }
            }
            if pending.is_empty() {
                return Ok(ready);
            }
            if n == 0 && self.driver.in_flight() == 0 {
                let tag = pending.as_slice().first().map_or(Tag(0), |(t, _, _)| *t);
                return Err(DriverHandlerError::Stalled { tag });
            }
        }

        let tag = pending.as_slice().first().map_or(Tag(0), |(t, _, _)| *t);
        Err(DriverHandlerError::Stalled { tag })
    }

    #[inline(never)]
    fn exec_fs<'s, 'a>(
        &'s mut self,
        request: FsRequest<'io, 'a>,
    ) -> Result<FsAnswer<'io, 'a, 's>, DriverHandlerError> {
        let ans = match request {
            FsRequest::OpenWrite(r) => FsAnswer::OpenedWrite(self.exec_open_write(r)?),
            FsRequest::OpenRead(r) => FsAnswer::OpenedRead(self.exec_open_read(r)?),
            FsRequest::Close(r) => FsAnswer::Closed(self.exec_close(r)?),
            FsRequest::Read(r) => FsAnswer::Read(self.exec_read(r)?),
            FsRequest::ReadInto(r) => FsAnswer::ReadInto(self.exec_read_into(r)?),
            FsRequest::WriteFrom(r) => FsAnswer::Written(self.exec_write_from(r)?),
            FsRequest::Flush(r) => FsAnswer::Flushed(self.exec_flush(r)?),
            FsRequest::ReadAll(r) => FsAnswer::ReadAll(self.exec_read_all(r)?),
            FsRequest::RenameFlushed(r) => FsAnswer::Renamed(self.exec_rename_flushed(r)?),
            FsRequest::RenameUnsynced(r) => FsAnswer::Renamed(self.exec_rename_unsynced(r)?),
            FsRequest::SyncDir(r) => FsAnswer::SyncedDir(self.exec_sync_dir(r)?),
            FsRequest::Stat(r) => FsAnswer::Stat(self.exec_stat(r)?),
            FsRequest::List(r) => FsAnswer::Listed(self.exec_list(r)?),
            FsRequest::Remove(r) => FsAnswer::Removed(self.exec_remove(r)?),
            FsRequest::MakeDir(r) => FsAnswer::MadeDir(self.exec_make_dir(r)?),
            FsRequest::RemoveDir(r) => FsAnswer::RemovedDir(self.exec_remove_dir(r)?),
            FsRequest::Truncate(r) => FsAnswer::Truncated(self.exec_truncate(r)?),
            FsRequest::Lock(r) => FsAnswer::Locked(self.exec_lock(r)?),
            FsRequest::Unlock(r) => FsAnswer::Unlocked(self.exec_unlock(r)?),
            FsRequest::CopyData(r) => FsAnswer::CopiedData(self.exec_copy_data(r)?),
            FsRequest::WriteDurable(r) => FsAnswer::WrittenDurable(self.exec_write_durable(r)?),
        };
        Ok(ans)
    }

    #[inline(never)]
    fn exec_io<'s, 'a>(
        &'s mut self,
        request: IoRequest<'io, 'a>,
    ) -> Result<IoAnswer<'io, 'a, 's>, DriverHandlerError> {
        let ans = match request {
            IoRequest::OpenWrite(r) => IoAnswer::OpenedWrite(self.exec_open_write(r)?),
            IoRequest::OpenRead(r) => IoAnswer::OpenedRead(self.exec_open_read(r)?),
            IoRequest::Close(r) => IoAnswer::Closed(self.exec_close(r)?),
            IoRequest::Read(r) => IoAnswer::Read(self.exec_read(r)?),
            IoRequest::ReadInto(r) => IoAnswer::ReadInto(self.exec_read_into(r)?),
            IoRequest::WriteFrom(r) => IoAnswer::Written(self.exec_write_from(r)?),
            IoRequest::Flush(r) => IoAnswer::Flushed(self.exec_flush(r)?),
            IoRequest::ReadAll(r) => IoAnswer::ReadAll(self.exec_read_all(r)?),
            IoRequest::RenameFlushed(r) => IoAnswer::Renamed(self.exec_rename_flushed(r)?),
            IoRequest::RenameUnsynced(r) => IoAnswer::Renamed(self.exec_rename_unsynced(r)?),
            IoRequest::SyncDir(r) => IoAnswer::SyncedDir(self.exec_sync_dir(r)?),
            IoRequest::Stat(r) => IoAnswer::Stat(self.exec_stat(r)?),
            IoRequest::List(r) => IoAnswer::Listed(self.exec_list(r)?),
            IoRequest::Remove(r) => IoAnswer::Removed(self.exec_remove(r)?),
            IoRequest::MakeDir(r) => IoAnswer::MadeDir(self.exec_make_dir(r)?),
            IoRequest::RemoveDir(r) => IoAnswer::RemovedDir(self.exec_remove_dir(r)?),
            IoRequest::Truncate(r) => IoAnswer::Truncated(self.exec_truncate(r)?),
            IoRequest::Lock(r) => IoAnswer::Locked(self.exec_lock(r)?),
            IoRequest::Unlock(r) => IoAnswer::Unlocked(self.exec_unlock(r)?),
            IoRequest::CopyData(r) => IoAnswer::CopiedData(self.exec_copy_data(r)?),
            IoRequest::WriteDurable(r) => IoAnswer::WrittenDurable(self.exec_write_durable(r)?),
            IoRequest::Listen(r) => IoAnswer::Listened(self.exec_listen(r)?),
            IoRequest::Accept(r) => IoAnswer::Accepted(self.exec_accept(r)?),
            IoRequest::Connect(r) => IoAnswer::Connected(self.exec_connect(r)?),
            IoRequest::SendFrom(r) => IoAnswer::Sent(self.exec_send_from(r)?),
            IoRequest::RecvInto(r) => IoAnswer::Recved(self.exec_recv_into(r)?),
            IoRequest::CloseConn(r) => IoAnswer::ClosedConn(self.exec_close_conn(r)?),
            IoRequest::Unlisten(r) => IoAnswer::Unlistened(self.exec_unlisten(r)?),
            IoRequest::Sleep(r) => {
                self.exec_sleep(r)?;
                IoAnswer::Slept
            }
            IoRequest::FillRandom(r) => IoAnswer::FilledRandom(self.exec_fill_random(r)?),
        };
        Ok(ans)
    }
}

impl<'io, 'sim> DriverHandler<'io, 'sim, Sim> {
    #[inline]
    pub fn sim_mut(&mut self) -> &mut Sim {
        self.driver
    }
}

impl<'io, 'd, D: Driver> FileOps<'io> for DriverHandler<'io, 'd, D> {
    type Failure = DriverHandlerError;

    fn remove_file(&mut self, file: FileId<'io>) -> Result<(), HandleError> {
        self.files.remove(file, self.task).map(|_| ())
    }

    #[inline(never)]
    fn exec_write_from<'a>(
        &mut self,
        req: WriteFrom<'io, 'a>,
    ) -> Result<Result<DmaBuf<'a>, BufError<'a, FsError>>, DriverHandlerError> {
        let WriteFrom { file, at, buf } = req;
        let path = match self.files.get(file) {
            Ok(entry) if entry.writable => entry.path.share(),
            Ok(entry) => {
                return Ok(Err(BufError {
                    buf,
                    error: FsError::Io {
                        path: Some(entry.path.share()),
                        message: "file handle is read-only".into(),
                    },
                }));
            }
            Err(e) => return Ok(Err(BufError { buf, error: FsError::StaleHandle(e) })),
        };
        let tag = self.alloc_tag();
        let mut payload = DriverVec::default();
        payload.extend_from_slice(buf.as_slice());
        let effect = Effect::WriteAt { file: path.share(), at: at.0, bytes: payload, tag };
        let done = match self.run_effect(effect) {
            Ok(done) => done,
            Err(e) => {
                buf.release();
                return Err(e);
            }
        };
        match done {
            Done::Written => Ok(Ok(buf)),
            Done::Failed(e) => Ok(Err(BufError { buf, error: Self::map_io_err(path, e) })),
            other => Ok(Err(BufError {
                buf,
                error: FsError::Io {
                    path: Some(path),
                    message: fmt_into(format_args!("unexpected WriteFrom completion: {other:?}")),
                },
            })),
        }
    }

    #[inline(never)]
    fn exec_flush(
        &mut self,
        req: Flush<'io>,
    ) -> Result<
        Result<(File<'io, Flushed>, FlushedProof), (File<'io, Unflushed>, FsError)>,
        DriverHandlerError,
    > {
        let Flush { file } = req;
        let path = match self.files.get(file.id()) {
            Ok(entry) => entry.path.share(),
            Err(e) => return Ok(Err((file, FsError::StaleHandle(e)))),
        };
        let tag = self.alloc_tag();
        let done = match self.run_effect(Effect::SyncExisting { file: path.share(), tag }) {
            Ok(done) => done,
            Err(e) => {
                let _ = self.files.remove(file.into_id(), self.task);
                return Err(e);
            }
        };
        match done {
            Done::Synced => {
                let id = file.into_id();
                let flushed = File::<Flushed>::from_id(id);
                let proof = FlushedProof { path };
                Ok(Ok((flushed, proof)))
            }
            Done::Failed(e) => Ok(Err((file, Self::map_io_err(path, e)))),
            other => Ok(Err((
                file,
                FsError::Io {
                    path: Some(path),
                    message: fmt_into(format_args!("unexpected SyncExisting completion: {other:?}")),
                },
            ))),
        }
    }

    #[inline(never)]
    fn exec_rename_flushed(
        &mut self,
        req: RenameFlushed<'io>,
    ) -> Result<Result<(), FsError>, DriverHandlerError> {
        let RenameFlushed { dir, flushed, to } = req;
        let base = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let to_full = resolve_path(&base, &to);
        let tag = self.alloc_tag();
        match self.run_effect(Effect::Rename { from: flushed.path, to: to_full.share(), tag })? {
            Done::Renamed => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_io_err(to_full, e))),
            other => Ok(Err(FsError::Io {
                path: Some(to_full),
                message: fmt_into(format_args!("unexpected Rename completion: {other:?}")),
            })),
        }
    }

    #[inline(never)]
    fn exec_sync_dir(
        &mut self,
        req: SyncDir<'io>,
    ) -> Result<Result<(), FsError>, DriverHandlerError> {
        let dir = req.into_dir();
        let dir_name = match self.dirs.get(dir.id()) {
            Ok(d) => d.share(),
            Err(e) => return Ok(Err(FsError::StaleHandle(e))),
        };
        let tag = self.alloc_tag();
        match self.run_effect(Effect::SyncDir { dir: dir_name.share(), tag })? {
            Done::Synced => Ok(Ok(())),
            Done::Failed(e) => Ok(Err(Self::map_dir_err(dir_name, e))),
            other => Ok(Err(FsError::Io {
                path: dir_name.name().map(Share::share),
                message: fmt_into(format_args!("unexpected SyncDir completion: {other:?}")),
            })),
        }
    }
}

impl<'io, 'd, D: Driver> Handler<OpenWrite<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: OpenWrite<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<OpenWrite<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_open_write(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<OpenRead<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: OpenRead<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<OpenRead<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_open_read(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Close<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Close<'io>) -> Result<(), Self::Error> {
        self.remove_file(req.into_file()).map_err(Self::Error::TableFull)
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Close<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Close<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_close(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<ReadInto<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: ReadInto<'io, 'a>) -> Result<(), Self::Error> {
        req.into_parts().2.release();
        Ok(())
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: ReadInto<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<ReadInto<'io, 'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_read_into(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<WriteFrom<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: WriteFrom<'io, 'a>) -> Result<(), Self::Error> {
        let WriteFrom { file: _, at: _, buf } = req;
        buf.release();
        Ok(())
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: WriteFrom<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<WriteFrom<'io, 'a> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_write_from(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Flush<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Flush<'io>) -> Result<(), Self::Error> {
        let Flush { file } = req;
        self.discard(file.close())
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Flush<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Flush<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_flush(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<RenameFlushed<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: RenameFlushed<'io>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<RenameFlushed<'io> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_rename_flushed(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<SyncDir<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: SyncDir<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<SyncDir<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_sync_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Stat<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Stat<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Stat<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_stat(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<Chain<WriteFrom<'io, 'a>, Flush<'io>>>
    for DriverHandler<'io, 'd, D>
{
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Chain<WriteFrom<'io, 'a>, Flush<'io>>) -> Result<(), Self::Error> {
        let (WriteFrom { file: _, at: _, buf }, flush) = req.split();
        buf.release();
        self.discard(flush)
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Chain<WriteFrom<'io, 'a>, Flush<'io>>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Chain<WriteFrom<'io, 'a>, Flush<'io>> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_chain_write_flush(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Chain<Flush<'io>, SyncDir<'io>>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] req: Chain<Flush<'io>, SyncDir<'io>>) -> Result<(), Self::Error> {
        let (flush, sync) = req.split();
        let _ = sync.into_dir();
        self.discard(flush)
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Chain<Flush<'io>, SyncDir<'io>>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Chain<Flush<'io>, SyncDir<'io>> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_chain_flush_sync_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Chain<RenameFlushed<'io>, SyncDir<'io>>>
    for DriverHandler<'io, 'd, D>
{
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Chain<RenameFlushed<'io>, SyncDir<'io>>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Chain<RenameFlushed<'io>, SyncDir<'io>> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_chain_rename_sync_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver, const CAP: usize> Handler<Batch<Stat<'io>, CAP>>
    for DriverHandler<'io, 'd, D>
{
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Batch<Stat<'io>, CAP>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<Batch<Stat<'io>, CAP> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_batch_stat(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Listen<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Listen<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Listen<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_listen(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Accept<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Accept<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Accept<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_accept(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Connect<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Connect<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Connect<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_connect(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<SendFrom<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: SendFrom<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<SendFrom<'io, 'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_send_from(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<RecvInto<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: RecvInto<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<RecvInto<'io, 'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_recv_into(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<CloseConn<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: CloseConn<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<CloseConn<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_close_conn(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Unlisten<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Unlisten<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Unlisten<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_unlisten(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Read<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Read<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Read<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_read(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<ReadAll<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: ReadAll<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<ReadAll<'io, 'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_read_all(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<RenameUnsynced<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: RenameUnsynced<'io>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<RenameUnsynced<'io> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_rename_unsynced(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<List<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: List<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<List<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_list(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Remove<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Remove<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Remove<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_remove(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<MakeDir<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: MakeDir<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<MakeDir<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_make_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<RemoveDir<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: RemoveDir<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<RemoveDir<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_remove_dir(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Truncate<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Truncate<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Truncate<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_truncate(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Lock<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Lock<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Lock<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_lock(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Unlock<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Unlock<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Unlock<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_unlock(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<CopyData<'io>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: CopyData<'io>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<CopyData<'io> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_copy_data(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<WriteDurable<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: WriteDurable<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<WriteDurable<'io, 'a> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_write_durable(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'io, 'd, D: Driver> Handler<Sleep> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: Sleep,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<Sleep as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_sleep(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<FillRandom<'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: FillRandom<'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<<FillRandom<'a> as Request>::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_fill_random(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<FsRequest<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] request: FsRequest<'io, 'a>) -> Result<(), Self::Error> {
        match request {
            FsRequest::OpenWrite(r) => self.discard(r),
            FsRequest::OpenRead(r) => self.discard(r),
            FsRequest::Close(r) => self.discard(r),
            FsRequest::Read(r) => self.discard(r),
            FsRequest::ReadInto(r) => self.discard(r),
            FsRequest::WriteFrom(r) => self.discard(r),
            FsRequest::Flush(r) => self.discard(r),
            FsRequest::ReadAll(r) => self.discard(r),
            FsRequest::RenameFlushed(r) => self.discard(r),
            FsRequest::RenameUnsynced(r) => self.discard(r),
            FsRequest::SyncDir(r) => self.discard(r),
            FsRequest::Stat(r) => self.discard(r),
            FsRequest::List(r) => self.discard(r),
            FsRequest::Remove(r) => self.discard(r),
            FsRequest::MakeDir(r) => self.discard(r),
            FsRequest::RemoveDir(r) => self.discard(r),
            FsRequest::Truncate(r) => self.discard(r),
            FsRequest::Lock(r) => self.discard(r),
            FsRequest::Unlock(r) => self.discard(r),
            FsRequest::CopyData(r) => self.discard(r),
            FsRequest::WriteDurable(r) => self.discard(r),
        }
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: FsRequest<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<FsRequest<'io, 'a> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_fs(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

impl<'a, 'io, 'd, D: Driver> Handler<IoRequest<'io, 'a>> for DriverHandler<'io, 'd, D> {
    type Error = DriverHandlerError;

    fn discard(&mut self, #[blaze::consumes] request: IoRequest<'io, 'a>) -> Result<(), Self::Error> {
        match request {
            IoRequest::OpenWrite(r) => self.discard(r),
            IoRequest::OpenRead(r) => self.discard(r),
            IoRequest::Close(r) => self.discard(r),
            IoRequest::Read(r) => self.discard(r),
            IoRequest::ReadInto(r) => self.discard(r),
            IoRequest::WriteFrom(r) => self.discard(r),
            IoRequest::Flush(r) => self.discard(r),
            IoRequest::ReadAll(r) => self.discard(r),
            IoRequest::RenameFlushed(r) => self.discard(r),
            IoRequest::RenameUnsynced(r) => self.discard(r),
            IoRequest::SyncDir(r) => self.discard(r),
            IoRequest::Stat(r) => self.discard(r),
            IoRequest::List(r) => self.discard(r),
            IoRequest::Remove(r) => self.discard(r),
            IoRequest::MakeDir(r) => self.discard(r),
            IoRequest::RemoveDir(r) => self.discard(r),
            IoRequest::Truncate(r) => self.discard(r),
            IoRequest::Lock(r) => self.discard(r),
            IoRequest::Unlock(r) => self.discard(r),
            IoRequest::CopyData(r) => self.discard(r),
            IoRequest::WriteDurable(r) => self.discard(r),
            IoRequest::Listen(r) => self.discard(r),
            IoRequest::Accept(r) => self.discard(r),
            IoRequest::Connect(r) => self.discard(r),
            IoRequest::SendFrom(r) => self.discard(r),
            IoRequest::RecvInto(r) => self.discard(r),
            IoRequest::CloseConn(r) => self.discard(r),
            IoRequest::Unlisten(r) => self.discard(r),
            IoRequest::Sleep(r) => self.discard(r),
            IoRequest::FillRandom(r) => self.discard(r),
        }
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: IoRequest<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(
            Perform<<IoRequest<'io, 'a> as Request>::Answer<'_>>,
        ) -> Out,
    ) -> Result<Out, Self::Error> {
        let answer = self.exec_io(request)?;
        Ok(deliver(Perform::Answered(answer)))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Address, ByteLen, ByteOffset, Completion, DmaBuf, Done, Driver, DriverHandlerError,
        DriverVec, ExitKind, FileName, FsError, FsRequest, Handler, IoRequest, LeakedHandles,
        Listen, NetError, RawConn, RecvInto, Share, Sim, SimHandler, Sleep, Tag, TaskId,
        share_address,
    };
    use crate::{ok, some};
    use crate::request::{ListenOpts, OpenOpts, ReadOpts, SleepOpts, TruncateOpts, WriteFromOpts};
    use crate::sim::Faults;
    use blaze_own::{testing::heap, with_brand};
    use core::time::Duration;

    #[test]
    fn discarded_request_enums_release_owned_file_slots() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, h.alloc());
            let root = handler.root();
            let path = some(FileName::new("discard.txt"));
            let open = root.open_write(OpenOpts { path: path.share(), create: true, truncate: true });
            let file = ok(ok(handler.exec_open_write(open)));
            ok(handler.discard(FsRequest::Flush(file.flush())));

            let open = root.narrow_read_only().open_read(path);
            let file = ok(ok(handler.exec_open_read(open)));
            ok(handler.discard(IoRequest::Close(file.close())));
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
    }

    #[test]
    fn directory_name_cannot_classify_an_open_error() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        let path = some(FileName::new("not found"));
        sim.mkdir(&path);
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, h.alloc());
            let req = handler.root().open_write(OpenOpts { path, create: true, truncate: true });
            assert!(matches!(handler.exec_open_write(req), Ok(Err(FsError::Io { .. }))));
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
    }

    #[test]
    fn removed_full_name_stays_missing_after_truncate_and_flush() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, h.alloc());
            let root = handler.root();
            let path = some(FileName::new("full_name.txt"));
            let req = root.open_write(OpenOpts { path: path.share(), create: true, truncate: true });
            let file = ok(ok(handler.exec_open_write(req)));
            ok(ok(handler.exec_remove(root.remove(path.share()))));
            let truncate = file.truncate(TruncateOpts { len: ByteOffset(1) });
            assert_eq!(
                ok(handler.exec_truncate(truncate)),
                Err(FsError::NotFound { path: path.share() }),
            );
            let (file, error) = match ok(handler.exec_flush(file.flush())) {
                Err(failure) => failure,
                Ok(_) => panic!("flush recreated a removed file"),
            };
            assert_eq!(error, FsError::NotFound { path: path.share() });
            ok(ok(handler.exec_close(file.close())));
            assert!(ok(ok(handler.exec_stat(root.stat(path)))).is_none());
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
    }

    #[test]
    fn positional_zero_overwrites_and_nontruncating_create_preserves_the_tail() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, h.alloc());
            let root = handler.root();
            let path = some(FileName::new("positional"));
            for truncate in [false, true] {
                let req = root.open_write(OpenOpts { path: path.share(), create: false, truncate });
                assert!(matches!(handler.exec_open_write(req), Ok(Err(FsError::NotFound { .. }))));
            }
            for payload in [&b"abcd"[..], &b"xy"[..]] {
                let req = root.open_write(OpenOpts { path: path.share(), create: true, truncate: false });
                let file = ok(ok(handler.exec_open_write(req)));
                let buf = DmaBuf::from_slice_in(payload, h.alloc());
                let write = file.write_from(WriteFromOpts { at: ByteOffset(0), buf });
                ok(ok(handler.exec_write_from(write))).release();
                ok(ok(handler.exec_close(file.close())));
            }
            let req = root.open_write(OpenOpts { path, create: false, truncate: false });
            let file = ok(ok(handler.exec_open_write(req)));
            let read = file.read(ReadOpts { at: ByteOffset(0), len: ByteLen(8) });
            assert_eq!(ok(ok(handler.exec_read(read))), b"xycd");
            ok(ok(handler.exec_close(file.close())));
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
    }

    #[test]
    fn wake_without_completion_preserves_the_pending_timer() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        sim.give_wakers();
        some(sim.waker()).wake();
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, h.alloc());
            let after = Duration::from_millis(25);
            let start = handler.driver().now();
            ok(handler.exec_sleep(Sleep::new(SleepOpts { after })));
            assert!(handler.driver().now().saturating_sub(start) >= after);
            assert_eq!(handler.driver().in_flight(), 0);
        });
    }

    #[test]
    fn empty_receive_validates_the_handle_without_submitting_and_oversize_returns_the_buffer() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        with_brand(|brand| {
            let task = TaskId(1);
            let mut handler = SimHandler::new(&mut sim, task, brand, h.alloc());
            let conn = ok(handler.conns.insert(task, RawConn(7)));
            let next = handler.next_tag;
            let buf = DmaBuf::with_capacity_in(ByteLen(0), h.alloc());
            let empty = ok(ok(handler.exec_recv_into(RecvInto { conn, buf })));
            assert_eq!(empty.filled, ByteLen(0));
            empty.buf.release();
            assert_eq!(handler.next_tag, next);

            // Inject a completion that would otherwise silently lose one byte.
            let mut bytes = DriverVec::default();
            bytes.extend_from_slice(b"ab");
            handler.buffers.enqueue(Completion { tag: Tag(next), done: Done::Read(bytes) });
            let buf = DmaBuf::from_slice_in(b"x", h.alloc());
            let failure = ok(handler.exec_recv_into(RecvInto { conn, buf })).unwrap_err();
            assert!(matches!(failure.error, NetError::Io { .. }));
            assert_eq!(failure.buf.as_slice(), b"x");
            failure.buf.release();
            // Drain Sim's own response for the synthetic connection.
            assert!(matches!(handler.wait_for_tag(Tag(next)), Ok(Done::Broken { .. })));
            let _ = ok(handler.conns.remove(conn, task));

            let buf = DmaBuf::with_capacity_in(ByteLen(0), h.alloc());
            let stale = ok(handler.exec_recv_into(RecvInto { conn, buf })).unwrap_err();
            assert!(matches!(stale.error, NetError::StaleHandle(_)));
            stale.buf.release();
        });
    }

    #[test]
    fn cancelled_cleanup_reports_failed_closes_and_drains_remaining_accepts() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        with_brand(|brand| {
            let task = TaskId(1);
            let mut handler = SimHandler::new(&mut sim, task, brand, h.alloc());
            let addr = Address::Unix(some(FileName::new("cleanup.sock")));
            let listen = Listen::new(ListenOpts { addr: share_address(&addr) });
            let listener = ok(ok(handler.exec_listen(listen)));
            let id = listener.into_id();
            let tag = ok(handler.listeners.get(id)).tag;
            // Sim rejects three unknown connections. Count both failed accepts separately.
            let _ = ok(handler.conns.insert(task, RawConn(7)));
            for conn in [RawConn(8), RawConn(9)] {
                handler.buffers.enqueue(Completion { tag, done: Done::Accepted { conn } });
            }
            let peer = ok(handler.sim_mut().dial(&addr));
            assert_eq!(
                handler.finish_task(ExitKind::Cancelled),
                Err(DriverHandlerError::LeakedHandles(LeakedHandles { task, count: 3 }))
            );
            assert!(handler.driver().peer_hung_up_on(peer));
            assert!(handler.buffers.inbox.is_empty());
            assert_eq!(handler.driver().in_flight(), 0);
        });
    }

    #[test]
    fn listen_preserves_immediate_accept_order() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        with_brand(|brand| {
            let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, h.alloc());
            let tag = Tag(handler.next_tag);
            for conn in [RawConn(7), RawConn(8)] {
                handler.buffers.enqueue(Completion { tag, done: Done::Accepted { conn } });
            }
            let addr = Address::Unix(some(FileName::new("fifo.sock")));
            let listener = ok(ok(handler.exec_listen(Listen::new(ListenOpts { addr }))));
            for conn in [RawConn(7), RawConn(8)] {
                assert_eq!(handler.take_buffered(tag), Some(Done::Accepted { conn }));
            }
            ok(ok(handler.exec_unlisten(listener.unlisten())));
            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
    }
}
