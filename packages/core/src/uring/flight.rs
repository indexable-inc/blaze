//! The requests of a [`Uring`] through the ring, over the columns of [`super::ops`]: each
//! request asked of the kernel as one SQE or a linked chain ([`Uring::sqes`]), its completions
//! stepped in place by its handle ([`Uring::completed`]), and what it held let go as it ends
//! ([`Uring::end`]). Nothing is moved out of a slot while its completion is stepped: a step
//! reads the 32-byte hot record, and the buffer or the cold record only where its kind needs
//! them. A request's [`Hot::links`] has a bit for each link asked whose last completion is not
//! in, which is what the kernel still owes it. Requests on paths are `super::files`'.

use std::{
    alloc::Global,
    collections::VecDeque,
    io,
    mem::{self, ManuallyDrop},
    os::fd::{AsRawFd as _, FromRawFd as _, OwnedFd, RawFd},
    sync::Arc,
};

use blaze_mem::Handle;
use blaze_own::LenIdx as _;
use blaze_radix as radix;
use blaze_sys::{
    Errno, Fd,
    linux::{MsgFlags, OpenFlags, PollEvents},
};

use super::{
    ACCEPT_MULTISHOT, ASYNC_CANCEL_ALL, ASYNC_CANCEL_ANY, Batch, CQE_BUFFER_SHIFT, CQE_F_BUFFER,
    CQE_F_MORE, CQE_F_NOTIF, Connection, FILE_INDEX_ALLOC, Fixed, Grown, INBOX, IORING_FSYNC_DATASYNC,
    LETTING_GO, NOBODY, NOBODYS, OP_ACCEPT, OP_ASYNC_CANCEL, OP_CONNECT, OP_FSYNC, OP_POLL_ADD,
    OP_READ, OP_RECV, OP_SEND, OP_SEND_ZC, OP_SHUTDOWN, OP_WRITE, RECV_BUFFER, RECV_BUFFERS,
    RECV_GROUP, RECV_MULTISHOT, SPARES, SQE_BUFFER_SELECT, STARTS, Spawning, Sqe, Starting, Step,
    Uring, Walker, Walking, Watching, conn_of, data, files, flushed, gone, kernel_addr, kill, link_of,
    of_data,
    ops::{
        self, ABANDONED, Cold, DIRECT, FINISHED, Hot, Id, Kind, LINKS, PART, STDERR, STOPPING,
        UNIX_PEER, ZERO_COPY,
    },
    told, unflushed, unkeep,
};
use crate::{
    Command, Completion, Conn, Done, FileName, IoError, PSI_TRIGGER, RECV_MOST, Tag,
    wait::{Clock as _, Deadline, Monotonic},
};

/// After an interrupted connect, wait for writability instead of connecting twice.
const CONNECT_POLL: u8 = 1;

/// Validate the entire transfer before opening a file or queuing its first SQE.
/// Only append may use the current-position sentinel.
pub(super) fn positional(at: u64, len: usize) -> io::Result<()> {
    if crate::valid_positional_span(at, len) {
        Ok(())
    } else {
        Err(io::Error::new(io::ErrorKind::InvalidInput, "positional I/O exceeds i64::MAX"))
    }
}

/// Why a request failed, as its completion says it: called only for one that did.
pub(super) fn error(res: i32) -> String {
    // alloc: an error path.
    io::Error::from_raw_os_error(res.saturating_neg()).to_string()
}

pub(super) fn failed(res: i32) -> Option<Done> {
    Some(Done::Failed(IoError(error(res))))
}

fn invalid_request() -> Step {
    Step::Ends(Some(Done::Failed(IoError("invalid io_uring request state".to_owned()))))
}

/// The descriptor of `fd`, or -1 for none.
pub(super) fn raw(fd: &Option<OwnedFd>) -> RawFd {
    fd.as_ref().map_or(-1, |it| it.as_raw_fd())
}

/// Where a read into `bytes` puts what it reads, and how much it may: the spare capacity after
/// its length, which is never zeroed first (the kernel's copy is the one pass over the bytes).
pub(super) fn spare_of(bytes: &mut Vec<u8>) -> (u64, u32) {
    let spare = bytes.spare_capacity_mut();
    (kernel_addr(spare.as_mut_ptr()), u32::try_from(spare.len()).unwrap_or(u32::MAX))
}

/// `res` bytes the kernel read into `bytes`' spare capacity ([`spare_of`]) counted in its
/// length; whether there is room for more.
pub(super) fn filled(bytes: &mut Vec<u8>, res: i32) -> Result<bool, &'static str> {
    let spare = bytes.capacity() - bytes.len();
    let got = usize::try_from(res).map_err(|_| "negative read count")?;
    if got > spare {
        return Err("read exceeds spare capacity");
    }
    // SAFETY: the read was given the `spare` bytes after `bytes.len()` (`spare_of`) and its
    // completion says the kernel wrote the first `res` of them; `got` is at most that and at
    // most `spare`, so every byte now in the length is initialized and inside the allocation.
    unsafe { bytes.set_len(bytes.len() + got) };
    Ok(bytes.len() < bytes.capacity())
}

/// The asker's memory a [`Kind::ReadInto`] or [`Kind::WriteFrom`] reads into or writes from:
/// its address and length, kept in its cold record's `names` (it has none).
pub(super) fn memory_of(cold: &Cold) -> (u64, u32) {
    let [low, high, len, ..] = cold.names;
    (u64::from(low) | u64::from(high) << 32, len)
}

/// A read's `ioprio` at `IOPRIO_CLASS_IDLE` (`linux/ioprio.h`: the class in the bits from 13).
const IOPRIO_IDLE: u16 = 3 << 13;

/// The completions the kernel still owes the request `hot`: one per link asked whose last
/// completion is not in (so an open ahead of a chain is one more), and for a zero-copy send
/// one per notification owed and one for its send in flight.
fn owed(hot: &Hot) -> usize {
    hot.links.count_ones().to_usize() + usize::from(hot.notifs)
}

/// Retire a link even during teardown. A zero-copy result exchanges its send link for
/// a notification when MORE is set. A previous notification cannot retire a later send.
fn retire(hot: &mut Hot, link: usize, flags: u32) -> bool {
    if link >= LINKS {
        return false;
    }
    if hot.kind == Kind::Send && hot.flags & ZERO_COPY != 0 {
        if flags & CQE_F_NOTIF != 0 {
            let Some(count) = hot.notifs.checked_sub(1) else { return false };
            hot.notifs = count;
            return true;
        }
        if flags & CQE_F_MORE != 0 {
            let Some(count) = hot.notifs.checked_add(1) else { return false };
            hot.notifs = count;
        }
    } else if flags & CQE_F_MORE != 0 {
        return true;
    }
    hot.links &= !(1 << link);
    true
}

/// Only these operations create process descriptors. In later phases even a successful
/// result of zero can be a byte count or a status, never a descriptor to close.
fn returns_fd(hot: &Hot) -> bool {
    (hot.kind == Kind::Accept && hot.flags & UNIX_PEER != 0)
        || (hot.phase == files::OPENING
            && matches!(hot.kind, Kind::Open | Kind::Load | Kind::Clone | Kind::Map))
}

/// Whether the request of `kind` is one on a path, or a close of a slot (`super::files`).
fn on_path(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::WriteAt
            | Kind::Write
            | Kind::Rename
            | Kind::Open
            | Kind::Close
            | Kind::Remove
            | Kind::Link
            | Kind::Clone
            | Kind::Map
            | Kind::Stat
            | Kind::Load
    )
}

/// Reissue only the interrupted link and its cancelled suffix. A completed
/// prefix can include a rename. Link numbers may skip entries.
fn remaining_chain(sqes: &mut [Sqe], results: &[i32; LINKS]) -> usize {
    let n = sqes.len();
    if n <= 1 {
        return n;
    }
    let Some(start) = sqes.iter().position(|sqe| {
        results.get(link_of(sqe.user_data)) == Some(&-i32::from(Errno::Intr.raw()))
    }) else {
        return n;
    };
    sqes.copy_within(start.., 0);
    n - start
}

impl Uring {
    /// Where the listen `listen` listens, while it does: the port a TCP listen of port 0 was
    /// given. `None` for a Unix socket's.
    pub fn local_addr(&self, listen: Tag) -> Option<core::net::SocketAddr> {
        let id = self.listens.get(&listen)?;
        self.listeners.get(Handle::from_bits(self.ops.get(*id)?.of))?.local_addr()
    }

    /// The request `hot`, lending the kernel `buf` and holding `cold`, asked of the kernel, or
    /// kept until there is room.
    pub(super) fn start(&mut self, hot: Hot, buf: Vec<u8>, cold: Cold) -> Id {
        let id = self.ops.insert(hot, buf, cold);
        self.queue(id);
        id
    }

    /// Stops the request `target`; the cancel's own completion is nobody's.
    fn cancel(&mut self, target: Id) {
        self.start(Hot::new(NOBODYS, Kind::Cancel, data(target, 0)), ops::NO_BYTES, Cold::EMPTY);
    }

    /// Writes the request `id` as it now stands to the ring, or keeps it for when there is
    /// room (or for its kept file's open, or the slots its opens fill).
    pub(super) fn queue(&mut self, id: Id) {
        if !self.admitted(id) || !self.prepared(id) || !self.slotted(id) {
            return;
        }
        let mut sqes = [Sqe::default(); LINKS];
        let chain = match self.sqes(id, &mut sqes) {
            Ok(chain) => chain,
            Err(error) => {
                self.fail_unsubmitted(&error);
                return;
            }
        };
        if !self.waiting.is_empty() || !self.ring.push(chain) {
            self.waiting.push_back(id);
            return;
        }
        self.asked(id, chain);
    }

    /// The links of `sqes`, written to the ring for the request `id`, owed by the kernel.
    fn asked(&mut self, id: Id, sqes: &[Sqe]) {
        let links = sqes.iter().fold(0u8, |links, it| links | 1 << link_of(it.user_data));
        if let Some(hot) = self.ops.get_mut(id) {
            hot.links |= links;
        } else {
            self.fail_unsubmitted(&io::Error::other("missing submitted io_uring request"));
        }
    }

    /// The request `id` taken out of its slot, and what it held let go: the file it used, its
    /// names, its buffer kept for the next, a spawn's part ended, a connection's use.
    pub(super) fn end(&mut self, id: Id) {
        let Some((hot, buf, cold)) = self.ops.remove(id) else { return };
        match hot.kind {
            Kind::Read | Kind::Append | Kind::Sync | Kind::ReadInto | Kind::WriteFrom => {
                unkeep(&mut self.kept, Handle::from_bits(hot.of));
            }
            Kind::Close => {}
            Kind::Load
            | Kind::WriteAt
            | Kind::Write
            | Kind::Rename
            | Kind::Open
            | Kind::Remove
            | Kind::Link
            | Kind::Clone
            | Kind::Map
            | Kind::Stat => {
                self.path_end(&hot, cold);
            }
            Kind::Watch => {
                let Some(Watching { tree, buffer, mut flushes, .. }) =
                    self.watchings.remove(Handle::from_bits(hot.of))
                else {
                    return;
                };
                self.give_back(buffer);
                let spare = tree.end();
                if self.trees.len() < SPARES {
                    flushes.clear();
                    self.trees.push((spare, flushes));
                }
            }
            Kind::Exit => self.part_ended(Handle::from_bits(hot.of)),
            Kind::Output => {
                // Closes the pipe before the process is reaped.
                drop(cold);
                self.give_back(buf);
                self.part_ended(Handle::from_bits(hot.of));
            }
            Kind::Input => {
                drop(cold);
                self.part_ended(Handle::from_bits(hot.of));
            }
            Kind::Recv => {
                self.release(Conn(hot.of));
                self.deliver(Conn(hot.of));
            }
            Kind::Send | Kind::Shutdown => self.release(Conn(hot.of)),
            Kind::Accept => _ = self.listeners.remove(Handle::from_bits(hot.of)),
            Kind::Connect => _ = self.connectings.remove(Handle::from_bits(hot.of)),
            Kind::Cancel | Kind::Pressure | Kind::Wake => {}
        }
    }

    /// The SQEs the request `id` is, as it now stands, into `sqes`: one, or each link of a
    /// chain. Returns only the populated entries.
    fn sqes<'a>(&mut self, id: Id, sqes: &'a mut [Sqe; LINKS]) -> io::Result<&'a [Sqe]> {
        let invalid = || io::Error::other("invalid io_uring submission state");
        let hot = self.ops.get(id).ok_or_else(invalid)?;
        if on_path(hot.kind) {
            let n = self.path_sqes(id, sqes).ok_or_else(invalid)?;
            let chain = sqes.get_mut(..n).ok_or_else(invalid)?;
            let count = remaining_chain(chain, &self.ops.cold(id).ok_or_else(invalid)?.results);
            return chain.get(..count).ok_or_else(invalid);
        }
        let (cold, buf) =
            (self.ops.cold(id).ok_or_else(invalid)?, self.ops.buf(id).ok_or_else(invalid)?);
        let user_data = data(id, 0);
        // Previous zero-copy sends may still read the same allocation.
        let rest = || -> io::Result<(u64, u32)> {
            let bytes = buf
                .get(usize::try_from(hot.done).map_err(io::Error::other)?..)
                .ok_or_else(invalid)?;
            Ok((kernel_addr(bytes.as_ptr()), u32::try_from(bytes.len()).unwrap_or(u32::MAX)))
        };
        let kept = || self.kept.get(Handle::from_bits(hot.of)).map(|it| it.fixed.target());
        let socket = || self.conns.get(conn_of(Conn(hot.of))).map(|it| it.socket.target());
        let [fd, _] = &cold.fds;
        let first = sqes.first_mut().ok_or_else(invalid)?;
        // Every buffer and address below stays where it is until the request's last
        // completion: the columns and the slabs are reserved memory that never moves, and
        // what a request holds in them stays until it ends (`Uring::end`).
        *first = match hot.kind {
            Kind::Read => {
                let (fd, flags) = kept().ok_or_else(invalid)?;
                let off = cold.at.checked_add(crate::wide_len(buf.len())).ok_or_else(invalid)?;
                let (addr, len) = spare_of(self.ops.buf_mut(id).ok_or_else(invalid)?);
                Sqe { opcode: OP_READ, flags, fd, off, addr, len, user_data, ..Sqe::default() }
            }
            Kind::Append => {
                let ((fd, flags), (addr, len)) = (kept().ok_or_else(invalid)?, rest()?);
                // The file's position, which is its end: it is open for appending.
                Sqe {
                    opcode: OP_WRITE,
                    flags,
                    fd,
                    off: u64::MAX,
                    addr,
                    len,
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Sync => {
                let (fd, flags) = kept().ok_or_else(invalid)?;
                // `fsync_flags`: the data and the length alone for a barrier, which is all
                // an ordering needs; everything of the inode for a sync.
                let op_flags = if hot.flags & ops::DATA != 0 { IORING_FSYNC_DATASYNC } else { 0 };
                Sqe { opcode: OP_FSYNC, flags, fd, op_flags, user_data, ..Sqe::default() }
            }
            // The asker's memory, which stays where it is until the request's last completion
            // (`Effect::ReadInto`'s and `Effect::WriteFrom`'s contract, `Spans::register`'s).
            Kind::ReadInto | Kind::WriteFrom => {
                let (fd, flags) = kept().ok_or_else(invalid)?;
                let (addr, len) = memory_of(cold);
                let opcode = if hot.kind == Kind::ReadInto { OP_READ } else { OP_WRITE };
                let ioprio = if hot.kind == Kind::ReadInto && hot.flags & ops::IDLE != 0 {
                    IOPRIO_IDLE
                } else {
                    0
                };
                Sqe {
                    opcode,
                    flags,
                    ioprio,
                    fd,
                    off: cold.at.checked_add(hot.done).ok_or_else(invalid)?,
                    addr: addr.checked_add(hot.done).ok_or_else(invalid)?,
                    len: len
                        .checked_sub(u32::try_from(hot.done).map_err(io::Error::other)?)
                        .ok_or_else(invalid)?,
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Watch => {
                let watching =
                    self.watchings.get_mut(Handle::from_bits(hot.of)).ok_or_else(invalid)?;
                Sqe {
                    opcode: OP_READ,
                    fd: watching.tree.raw(),
                    off: u64::MAX,
                    addr: kernel_addr(watching.buffer.as_mut_ptr()),
                    len: u32::try_from(watching.buffer.len()).map_err(io::Error::other)?,
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Cancel => {
                Sqe { opcode: OP_ASYNC_CANCEL, fd: -1, addr: hot.of, user_data, ..Sqe::default() }
            }
            Kind::Exit => {
                let spawn = self.spawns.get(Handle::from_bits(hot.of)).ok_or_else(invalid)?;
                Sqe {
                    opcode: OP_POLL_ADD,
                    fd: spawn.pidfd.as_raw_fd(),
                    op_flags: u32::try_from(PollEvents::IN.bits()).map_err(io::Error::other)?,
                    user_data,
                    ..Sqe::default()
                }
            }
            // One-shot, asked again after each event (`Step::Goes`): the trigger's own poll
            // clears its event as it reports it, so each completion is one event.
            Kind::Pressure => Sqe {
                opcode: OP_POLL_ADD,
                fd: raw(fd),
                op_flags: u32::try_from(PollEvents::PRI.bits()).map_err(io::Error::other)?,
                user_data,
                ..Sqe::default()
            },
            // A pipe has no position.
            Kind::Output => {
                let fd = raw(fd);
                let output = self.ops.buf_mut(id).ok_or_else(invalid)?;
                Sqe {
                    opcode: OP_READ,
                    fd,
                    off: u64::MAX,
                    addr: kernel_addr(output.as_mut_ptr()),
                    len: u32::try_from(output.len()).map_err(io::Error::other)?,
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Input => {
                let (addr, len) = rest()?;
                Sqe {
                    opcode: OP_WRITE,
                    fd: raw(fd),
                    off: u64::MAX,
                    addr,
                    len,
                    user_data,
                    ..Sqe::default()
                }
            }
            // A Unix listen's accept: into a descriptor of the process's table, close-on-exec,
            // so its peer's uid is read before it is put in a slot ([`UNIX_PEER`], `admitted`).
            Kind::Accept if hot.flags & UNIX_PEER != 0 => Sqe {
                opcode: OP_ACCEPT,
                // One shot: a failed table install can end this listener immediately
                // without leaving the kernel accepting process descriptors for a stale id.
                fd: self.listeners.get(Handle::from_bits(hot.of)).ok_or_else(invalid)?.fd(),
                op_flags: u32::try_from(blaze_sys::posix::net::SOCK_CLOEXEC)
                    .map_err(io::Error::other)?,
                // No file slot: the completion's result is the new descriptor.
                splice_fd_in: 0,
                user_data,
                ..Sqe::default()
            },
            Kind::Accept => Sqe {
                opcode: OP_ACCEPT,
                ioprio: ACCEPT_MULTISHOT,
                fd: self.listeners.get(Handle::from_bits(hot.of)).ok_or_else(invalid)?.fd(),
                // No SOCK_CLOEXEC: a direct (fixed-slot) descriptor has no entry in the fd table to
                // close on exec, and the kernel refuses the flag with a file slot (EINVAL,
                // io_accept_prep), so the daemon could not listen on Linux at all.
                op_flags: 0,
                // Into a slot of the kernel's half of the table, which the completion names.
                splice_fd_in: i32::from_ne_bytes(FILE_INDEX_ALLOC.to_ne_bytes()),
                user_data,
                ..Sqe::default()
            },
            Kind::Connect => {
                let connecting =
                    self.connectings.get(Handle::from_bits(hot.of)).ok_or_else(invalid)?;
                let (fd, flags) = connecting.socket.as_ref().ok_or_else(invalid)?.target();
                if hot.phase == CONNECT_POLL {
                    *first = Sqe {
                        opcode: OP_POLL_ADD,
                        flags,
                        fd,
                        op_flags: u32::try_from(PollEvents::OUT.bits())
                            .map_err(io::Error::other)?,
                        user_data,
                        ..Sqe::default()
                    };
                    return Ok(core::slice::from_ref(first));
                }
                Sqe {
                    opcode: OP_CONNECT,
                    flags,
                    fd,
                    addr: kernel_addr(&raw const connecting.at.storage),
                    // The address's length.
                    off: u64::from(connecting.at.len),
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Recv => {
                let (fd, flags) = socket().ok_or_else(invalid)?;
                Sqe {
                    opcode: OP_RECV,
                    flags: flags | SQE_BUFFER_SELECT,
                    ioprio: RECV_MULTISHOT,
                    fd,
                    buf_index: RECV_GROUP,
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Send => {
                let ((fd, flags), (addr, len)) = (socket().ok_or_else(invalid)?, rest()?);
                let opcode = if hot.flags & ZERO_COPY != 0 { OP_SEND_ZC } else { OP_SEND };
                Sqe {
                    opcode,
                    flags,
                    fd,
                    addr,
                    len,
                    op_flags: MsgFlags::NO_SIGNAL.bits(),
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Shutdown => {
                let (fd, flags) = socket().ok_or_else(invalid)?;
                Sqe {
                    opcode: OP_SHUTDOWN,
                    flags,
                    fd,
                    len: u32::try_from(blaze_sys::posix::net::SHUT_RDWR)
                        .map_err(io::Error::other)?,
                    user_data,
                    ..Sqe::default()
                }
            }
            Kind::Wake => Sqe {
                opcode: OP_READ,
                fd: self.offload.wake.fd.as_raw_fd(),
                off: u64::MAX,
                addr: kernel_addr(self.wake_count.get()),
                len: 8,
                user_data,
                ..Sqe::default()
            },
            Kind::WriteAt
            | Kind::Write
            | Kind::Rename
            | Kind::Open
            | Kind::Close
            | Kind::Remove
            | Kind::Link
            | Kind::Clone
            | Kind::Map
            | Kind::Stat
            | Kind::Load => return Err(invalid()),
        };
        Ok(core::slice::from_ref(first))
    }

    /// Work for the effect `tag` was handed off the ring: the ring reads its wake until every
    /// such work's completion is in.
    pub(super) fn offloaded(&mut self, tag: Tag) {
        self.offload.out += 1;
        if self.offload.reading.is_none() {
            let id = self.start(Hot::new(tag, Kind::Wake, 0), ops::NO_BYTES, Cold::EMPTY);
            self.offload.reading = Some(id);
        }
    }

    /// The slots let go emptied, then the requests kept for room written to the ring, in order.
    pub(super) fn flush_waiting(&mut self) {
        self.drain_closing();
        let mut sqes = [Sqe::default(); LINKS];
        while let Some(&id) = self.waiting.front() {
            if !self.ops.contains(id) {
                self.waiting.pop_front();
                continue;
            }
            let chain = match self.sqes(id, &mut sqes) {
                Ok(chain) => chain,
                Err(error) => {
                    self.fail_unsubmitted(&error);
                    return;
                }
            };
            if !self.ring.push(chain) {
                break;
            }
            self.waiting.pop_front();
            self.asked(id, chain);
        }
    }

    /// Shows the kernel what was written to the ring, waking its thread where it sleeps.
    pub(super) fn submit_ring(&mut self) {
        if self.ring.unsubmitted > 0 {
            if let Err(error) = self.ring.enter(None, &Monotonic::since(self.start)) {
                self.fail_unsubmitted(&error);
            }
        }
    }

    /// Every completion posted, stepped in one pass over the ring, then the buffers given back
    /// and the requests written meanwhile shown to the kernel.
    pub(super) fn reap(&mut self) {
        self.take_offloaded();
        let (first, tail) = self.ring.completions();
        let mut head = first;
        while head != tail {
            let (user_data, res, flags) = self.ring.cqe(head);
            head = head.wrapping_add(1);
            self.completed(user_data, res, flags);
        }
        if head != first {
            self.ring.consume(head);
        }
        self.provided.publish();
        self.flush_waiting();
        self.submit_ring();
    }

    /// The ring takes no more requests: every effect in flight fails. What the kernel may
    /// still hold of them stays in its slot, abandoned, never freed, and so do the watches,
    /// spawns' pipes and connections their buffers and files are.
    pub(super) fn fail_unsubmitted(&mut self, error: &io::Error) {
        // alloc: clone: the error path, once, when the ring dies.
        let why = format!("the ring failed: {error}");
        // clone: the error path, once per effect in flight.
        let failed = |tag| Completion { tag, done: Done::Failed(IoError(why.clone())) };
        let Uring { ops, watchings, ready, .. } = self;
        for (_, hot) in ops.iter_mut().filter(|(_, it)| it.flags & ABANDONED == 0) {
            hot.flags |= ABANDONED;
            match hot.kind {
                Kind::Watch => {
                    if let Some(watching) = watchings.get_mut(Handle::from_bits(hot.of)) {
                        watching.stopping = true;
                        watching.queued = false;
                        ready.extend(watching.flushes.drain(..).map(failed));
                    }
                    ready.push(failed(hot.tag));
                }
                // A spawn fails once, below; work off the ring still completes through its
                // thread; a receive's effects fail with their connection's, below; a kept
                // file's open, and a close, are no effect's, and the requests waiting for an
                // open fail here as their own.
                Kind::Cancel
                | Kind::Exit
                | Kind::Output
                | Kind::Input
                | Kind::Recv
                | Kind::Wake
                | Kind::Open
                | Kind::Close => {}
                // A part of a batched read fails with its batch, below.
                Kind::ReadInto if hot.flags & PART != 0 => {}
                // The kernel may still read or write the asker's memory: the failure says so, and
                // the span is never to be used again (`crate::ABANDONED_SPAN`).
                Kind::ReadInto | Kind::WriteFrom => {
                    // alloc: the error path, once per effect in flight.
                    let why = IoError(format!("{why}: {}", crate::ABANDONED_SPAN));
                    ready.push(Completion { tag: hot.tag, done: Done::Failed(why) });
                }
                // The kernel may still read its bytes: they stay in the slot, abandoned, and an
                // empty buffer comes back in their place.
                Kind::Send => {
                    let done = Done::unsent(Vec::new(), &why); // alloc: none, an empty `Vec`.
                    ready.push(Completion { tag: hot.tag, done });
                }
                Kind::Read
                | Kind::Load
                | Kind::Append
                | Kind::WriteAt
                | Kind::Sync
                | Kind::Write
                | Kind::Rename
                | Kind::Remove
                | Kind::Link
                | Kind::Clone
                | Kind::Map
                | Kind::Stat
                | Kind::Pressure
                | Kind::Accept
                | Kind::Connect
                | Kind::Shutdown => ready.push(failed(hot.tag)),
            }
        }
        // Each batched read in flight is told once: a part already in keeps how it went, and
        // every other fails, its span the kernel's still (`crate::ABANDONED_SPAN`).
        // alloc: the error path, once: the batches in tag order, so they are told the same way
        // every run.
        let mut batches: Vec<(Tag, Batch)> = self.batches.drain().collect();
        batches.sort_unstable_by_key(|it| it.0.0);
        for (tag, mut batch) in batches {
            for part in batch.parts.iter_mut().filter(|it| it.got == crate::Got::Asked) {
                // alloc: the error path, once per part in flight.
                part.got = crate::Got::Failed(IoError(format!(
                    "{} at {} ({} bytes): {why}: {}",
                    part.file,
                    part.at,
                    part.into.len,
                    crate::ABANDONED_SPAN
                )));
            }
            self.ready.push(Completion { tag, done: Done::ReadMany(batch.parts) });
        }
        // Timers need no ring, but end with it as everything in flight does.
        self.timers.drain(|_, tag| self.ready.push(failed(tag)));
        // A newer spawn can own the same tag. Fail every live child, including
        // those no longer reachable through the kill-by-tag index.
        self.spawning.clear();
        // alloc: the error path, once.
        let mut spawns: Vec<(u64, Handle<Spawning>)> =
            self.spawns.iter().map(|(id, child)| (child.tag.0, id)).collect();
        radix::sort_copy_by_key(&mut spawns, |it| it.0);
        for (_, spawn) in spawns {
            let Some(mut spawn) = self.spawns.remove(spawn) else { continue };
            if !spawn.exited {
                _ = kill(spawn.pidfd.as_raw_fd());
            }
            spawn.failed = Some(why.clone()); // clone: the error path.
            let tag = spawn.tag;
            self.ready.push(Completion { tag, done: spawn.end() });
        }
        for (_, conn) in self.conns.iter_mut() {
            for (tag, _, into) in conn.recvs.drain(..) {
                self.ready.push(Completion { tag, done: Done::unread(into, &why) });
            }
            conn.receiving = None;
        }
        self.watches.clear();
        self.ungrown.clear();
        self.listens.clear();
        self.offload.reading = None;
        self.waiting.clear();
        self.on_open.clear();
        self.slot_waiting.clear();
        self.load_waiting.clear();
        self.ring.unsubmitted = 0;
    }

    /// Reclaim resources delivered after cancellation or ring failure without stepping
    /// an effect that has already ended.
    fn discard_result(&mut self, hot: Hot, res: i32, flags: u32) {
        if res >= 0 && returns_fd(&hot) {
            // SAFETY: this CQE alone owns the successful NO_SLOT open or Unix accept,
            // and the normal completion path never sees a discarded CQE.
            drop(unsafe { OwnedFd::from_raw_fd(res) });
        } else if res >= 0 && hot.kind == Kind::Accept {
            drop(self.table.accepted(res.unsigned_abs()));
        } else if hot.kind == Kind::Recv && flags & CQE_F_BUFFER != 0 {
            let bid = u16::try_from(flags >> CQE_BUFFER_SHIFT).unwrap_or(u16::MAX);
            if bid < RECV_BUFFERS {
                self.provided.give(bid);
            }
        }
    }

    /// Takes the completion whose `user_data` is `user_data`: its effect's completion, or the
    /// rest of it asked for. With [`CQE_F_MORE`] in `flags` the kernel still holds the request
    /// (a multishot one), so it is kept and not asked again.
    ///
    /// A completion whose handle is stale (its request ended, its slot empty or another's since:
    /// a read cancelled after it completed, a request let go when the ring failed) is dropped,
    /// as is one of a request abandoned in place.
    pub(super) fn completed(&mut self, user_data: u64, res: i32, flags: u32) {
        let (id, link) = of_data(user_data);
        let Some(hot) = self.ops.get_mut(id) else { return };
        if !retire(hot, link, flags) {
            self.fail_unsubmitted(&io::Error::other("invalid io_uring link or notification count"));
            return;
        }
        if hot.flags & ABANDONED != 0 {
            let abandoned = *hot;
            self.discard_result(abandoned, res, flags);
            return;
        }
        let (tag, kind) = (hot.tag, hot.kind);
        let is_part = kind == Kind::ReadInto && hot.flags & PART != 0;
        if kind == Kind::Recv {
            let selected = flags & CQE_F_BUFFER != 0;
            if (selected && flags >> CQE_BUFFER_SHIFT >= u32::from(RECV_BUFFERS))
                || (res > 0 && (!selected || res.unsigned_abs().to_usize() > RECV_BUFFER))
            {
                // A multishot receive can still be live. Abandon its storage along with
                // the ring instead of recycling an unknown buffer or ending it early.
                self.fail_unsubmitted(&io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid io_uring receive buffer or byte count",
                ));
                return;
            }
        }
        // A part of a batched read ends into its batch, told once the batch's last part is in.
        let part = if is_part {
            let Some(cold) = self.ops.cold(id) else {
                self.fail_unsubmitted(&io::Error::other("missing batched read record"));
                return;
            };
            let [_, _, _, part, _] = cold.names;
            Some(part)
        } else {
            None
        };
        // A zero-copy send's result carries `CQE_F_MORE` for the notification that follows: it
        // is not a multishot request, and its step says when it is asked again.
        let more = flags & CQE_F_MORE != 0 && kind != Kind::Send;
        match self.step(id, link, res, flags) {
            Step::Again => {
                if !more {
                    self.queue(id);
                }
            }
            Step::Goes(done) => {
                self.ready.push(Completion { tag, done });
                if !more {
                    self.queue(id);
                }
            }
            Step::Held => {}
            Step::Ends(done) => {
                match (done, part) {
                    (Some(done), Some(index)) => self.read_part_ended(tag, index, done),
                    (Some(done), None) => self.ready.push(Completion { tag, done }),
                    (None, None | Some(_)) => {}
                }
                self.end(id);
            }
        }
    }

    /// `res` more bytes of the request `id` done; how many are, in all.
    pub(super) fn progress(&mut self, id: Id, res: i32, len: usize) -> Result<usize, &'static str> {
        let hot = self.ops.get_mut(id).ok_or("missing request")?;
        let count = u64::try_from(res).map_err(|_| "negative byte count")?;
        let next = hot.done.checked_add(count).ok_or("byte count overflow")?;
        let done = usize::try_from(next).map_err(|_| "byte count out of range")?;
        if done > len {
            return Err("completion exceeds request");
        }
        hot.done = next;
        Ok(done)
    }

    /// What the result `res` of link `link` of the request `id` means for it.
    fn step(&mut self, id: Id, link: usize, res: i32, flags: u32) -> Step {
        let Some(&hot) = self.ops.get(id) else { return invalid_request() };
        // These one-shot requests made no progress on EINTR. Linked operations,
        // cancellation and requests with outstanding notifications step separately.
        if res == -i32::from(Errno::Intr.raw())
            && matches!(
                hot.kind,
                Kind::Read
                    | Kind::Append
                    | Kind::ReadInto
                    | Kind::WriteFrom
                    | Kind::Sync
                    | Kind::Exit
                    | Kind::Input
                    | Kind::Output
                    | Kind::Wake
            )
        {
            return Step::Again;
        }
        match hot.kind {
            Kind::Cancel => Step::Ends(None),
            Kind::Read => {
                if res < 0 {
                    return Step::Ends(failed(res));
                }
                let Some(bytes) = self.ops.buf_mut(id) else { return invalid_request() };
                let Ok(more) = filled(bytes, res) else { return invalid_request() };
                if res > 0 && more {
                    return Step::Again;
                }
                Step::Ends(Some(Done::Read(mem::take(bytes))))
            }
            Kind::Append => {
                if res < 0 {
                    return Step::Ends(failed(res));
                }
                let Some(bytes) = self.ops.buf(id) else { return invalid_request() };
                let len = bytes.len();
                let Ok(put) = self.progress(id, res, len) else { return invalid_request() };
                match (put < len, res) {
                    (false, _) => Step::Ends(Some(Done::Appended)),
                    (true, 0) => Step::Ends(failed(-i32::from(Errno::Io.raw()))),
                    (true, _) => Step::Again,
                }
            }
            Kind::ReadInto => {
                if res < 0 {
                    return Step::Ends(failed(res));
                }
                let Some(cold) = self.ops.cold(id) else { return invalid_request() };
                let (_, len) = memory_of(cold);
                let Ok(done) = self.progress(id, res, len.to_usize()) else { return invalid_request() };
                let Ok(read) = u32::try_from(done) else { return invalid_request() };
                // The end of the file: nothing more, or, around the page cache, a read that
                // ended short of a whole block (the next, at an unaligned offset, is refused).
                let ended = res == 0
                    || (hot.flags & DIRECT != 0 && u64::from(read) % crate::DIRECT_ALIGN != 0);
                if read < len && !ended {
                    Step::Again
                } else {
                    Step::Ends(Some(Done::ReadInto { len: read }))
                }
            }
            Kind::WriteFrom => {
                if res < 0 {
                    return Step::Ends(failed(res));
                }
                let Some(cold) = self.ops.cold(id) else { return invalid_request() };
                let (_, len) = memory_of(cold);
                let len = len.to_usize();
                let Ok(put) = self.progress(id, res, len) else { return invalid_request() };
                match (put < len, res) {
                    (false, _) => Step::Ends(Some(Done::Written)),
                    (true, 0) => Step::Ends(failed(-i32::from(Errno::Io.raw()))),
                    (true, _) => Step::Again,
                }
            }
            Kind::Sync if res < 0 => Step::Ends(failed(res)),
            Kind::Sync => {
                let mut done = self.synced(Handle::from_bits(hot.of));
                if hot.flags & ops::DATA != 0 && matches!(done, Done::Synced) {
                    done = Done::Ordered;
                }
                Step::Ends(Some(done))
            }
            Kind::WriteAt
            | Kind::Write
            | Kind::Rename
            | Kind::Open
            | Kind::Close
            | Kind::Remove
            | Kind::Link
            | Kind::Clone
            | Kind::Map
            | Kind::Stat
            | Kind::Load => match self.path_step(id, link, res) {
                Ok(step) => step,
                // alloc: only malformed completion state needs a diagnostic.
                Err(field) => Step::Ends(Some(Done::Failed(IoError(format!(
                    "invalid io_uring path request: {field}"
                ))))),
            },
            Kind::Watch => self.watched(hot, res),
            Kind::Pressure => self.pressed(id, hot, res),
            Kind::Exit => {
                let spawn = Handle::from_bits(hot.of);
                if res < 0 {
                    self.spoil(spawn, format!("waiting for its exit: {}", error(res))); // alloc: an error.
                } else if let Some(spawn) = self.spawns.get_mut(spawn) {
                    spawn.exited = true;
                }
                Step::Ends(None)
            }
            Kind::Output => {
                let spawn = Handle::from_bits(hot.of);
                let stderr = hot.flags & STDERR != 0;
                if res > 0 {
                    let Some(bytes) =
                        self.ops.buf(id).and_then(|buf| buf.get(..res.unsigned_abs().to_usize()))
                    else {
                        self.spoil(spawn, "pipe read exceeds its io_uring buffer".to_owned());
                        return Step::Ends(None);
                    };
                    if let Some(it) = self.spawns.get_mut(spawn) {
                        let to = if stderr { &mut it.stderr } else { &mut it.stdout };
                        // alloc: the spawn's own output, grown as it comes.
                        to.extend_from_slice(bytes);
                    }
                    return Step::Again;
                }
                if res < 0 {
                    let pipe = if stderr { "stderr" } else { "stdout" };
                    self.spoil(spawn, format!("reading its {pipe}: {}", error(res))); // alloc: an error.
                }
                Step::Ends(None)
            }
            Kind::Input => {
                let spawn = Handle::from_bits(hot.of);
                // It ended, or closed its input, before reading all of it.
                if res == -i32::from(Errno::Pipe.raw()) {
                    return Step::Ends(None);
                }
                let Some(bytes) = self.ops.buf(id) else { return invalid_request() };
                let len = bytes.len();
                if res < 0 || (res == 0 && hot.done < crate::wide_len(len)) {
                    let why = if res < 0 { error(res) } else { error(-i32::from(Errno::Io.raw())) };
                    self.spoil(spawn, format!("writing its input: {why}")); // alloc: an error.
                    return Step::Ends(None);
                }
                let Ok(put) = self.progress(id, res, len) else {
                    self.spoil(spawn, "input completion exceeds request".to_owned());
                    return Step::Ends(None);
                };
                match put < len {
                    true => Step::Again,
                    false => Step::Ends(None),
                }
            }
            Kind::Accept => self.accepted(hot, res, flags & CQE_F_MORE != 0),
            Kind::Connect => {
                if res == -i32::from(Errno::Intr.raw())
                    || (hot.phase != CONNECT_POLL && res == -i32::from(Errno::InProgress.raw()))
                {
                    let Some(live) = self.ops.get_mut(id) else { return invalid_request() };
                    live.phase = CONNECT_POLL;
                    return Step::Again;
                }
                if res < 0 {
                    return Step::Ends(failed(res));
                }
                let Some(connecting) = self.connectings.get_mut(Handle::from_bits(hot.of)) else {
                    return invalid_request();
                };
                let Some(socket) = connecting.socket.take() else { return invalid_request() };
                if hot.phase == CONNECT_POLL {
                    if let Err(errno) = crate::net::connect_result(Fd::new(socket.fd())) {
                        return Step::Ends(failed(-i32::from(errno.raw())));
                    }
                }
                let tcp = connecting.tcp;
                let conn = self.add(socket, tcp);
                Step::Ends(Some(Done::Connected { conn }))
            }
            Kind::Recv => self.received(hot, res, flags),
            Kind::Wake => {
                self.take_offloaded();
                if res >= 0 && self.offload.out > 0 {
                    return Step::Again;
                }
                // Nothing more is off the ring, or the read failed: what is still out is taken
                // in at the polls that follow, and the next work off the ring reads again.
                self.offload.reading = None;
                Step::Ends(None)
            }
            Kind::Send => self.sent(id, hot, res, flags),
            Kind::Shutdown if res < 0 && res != -i32::from(Errno::NotConn.raw()) => {
                Step::Ends(failed(res))
            }
            Kind::Shutdown => Step::Ends(Some(Done::HungUp)),
        }
    }

    /// The read of the watch `hot` completed with `res`.
    fn watched(&mut self, hot: Hot, res: i32) -> Step {
        let step = self.watched_read(hot, res);
        // Directories the read (or a flush's drain) heard made are walked off the loop.
        if matches!(step, Step::Again) {
            self.grow(hot.tag, Handle::from_bits(hot.of));
        }
        step
    }

    fn watched_read(&mut self, hot: Hot, res: i32) -> Step {
        let tag = hot.tag;
        let Uring { watchings, ready, watches, .. } = self;
        let Some(Watching { tree, buffer, stopping, flushes, journal, .. }) =
            watchings.get_mut(Handle::from_bits(hot.of))
        else {
            watches.remove(&tag);
            return invalid_request();
        };
        match res {
            // Interrupted or cancelled for a flush. Drain any pending flush before rearming.
            _ if !*stopping
                && (res == -i32::from(Errno::Canceled.raw())
                    || res == -i32::from(Errno::Intr.raw())) =>
            {
                flushed(ready, tag, tree, buffer, flushes, journal.as_ref());
                Step::Again
            }
            _ if res == -i32::from(Errno::Canceled.raw()) || (res < 0 && *stopping) => {
                watches.remove(&tag);
                unflushed(ready, flushes);
                Step::Ends(Some(Done::Unwatched))
            }
            1.. => {
                let Some(bytes) = buffer.get(..res.unsigned_abs().to_usize()) else {
                    watches.remove(&tag);
                    unflushed(ready, flushes);
                    return invalid_request();
                };
                let done = told(journal.as_ref(), tree.take(bytes));
                ready.push(Completion { tag, done });
                if !*stopping {
                    flushed(ready, tag, tree, buffer, flushes, journal.as_ref());
                    return Step::Again;
                }
                // The read was done before the cancel reached it: this change, then the end.
                watches.remove(&tag);
                unflushed(ready, flushes);
                Step::Ends(Some(Done::Unwatched))
            }
            _ => {
                watches.remove(&tag);
                unflushed(ready, flushes);
                Step::Ends(failed(if res < 0 { res } else { -i32::from(Errno::Io.raw()) }))
            }
        }
    }

    /// The accept of the listen `hot` completed with `res`; `more` where the kernel goes on
    /// accepting with it.
    fn accepted(&mut self, hot: Hot, res: i32, more: bool) -> Step {
        let tag = hot.tag;
        let stopping = hot.flags & STOPPING != 0;
        if res >= 0 {
            let tcp = self.listeners.get(Handle::from_bits(hot.of)).is_some_and(|it| !it.is_unix());
            let socket = match self.admit_accepted(hot, res) {
                Ok(Some(socket)) => socket,
                // Refused and closed unread: as a connection that went before it was taken
                // (below), the listen goes on.
                Ok(None) if more => return Step::Held,
                Ok(None) if stopping => {
                    self.listens.remove(&tag);
                    return Step::Ends(Some(Done::Unlistened));
                }
                Ok(None) => return Step::Again,
                Err(error) => {
                    self.listens.remove(&tag);
                    // alloc: an error.
                    let why = format!(
                        "putting an accepted connection in the ring's table of files: {error}"
                    );
                    return Step::Ends(Some(Done::Failed(IoError(why))));
                }
            };
            let conn = self.add(socket, tcp);
            let done = Done::Accepted { conn };
            // Stopping, it ends only at the completion that says the kernel let go of it: until
            // then it may accept more.
            if !stopping || more {
                return Step::Goes(done);
            }
            self.listens.remove(&tag);
            self.ready.push(Completion { tag, done });
            return Step::Ends(Some(Done::Unlistened));
        }
        if more {
            // The kernel goes on accepting with it: it has not ended.
            return Step::Held;
        }
        if res == -i32::from(Errno::Canceled.raw()) || stopping {
            self.listens.remove(&tag);
            return Step::Ends(Some(Done::Unlistened));
        }
        if res == -i32::from(Errno::NFile.raw()) {
            self.listens.remove(&tag);
            // alloc: an error.
            let why = format!(
                "{}: every one of the {} slots the ring's table of files keeps for accepted \
                 connections is in use",
                error(res),
                self.table.ours
            );
            return Step::Ends(Some(Done::Failed(IoError(why))));
        }
        // A connection that went before it was taken, or the network's errors that accept(2)
        // says to take as "try again".
        let again = [
            Errno::ConnAborted,
            Errno::Intr,
            Errno::Proto,
            Errno::NetDown,
            Errno::NoProtoOpt,
            Errno::HostDown,
            Errno::NoNet,
            Errno::HostUnreach,
            Errno::OpNotSupp,
            Errno::NetUnreach,
        ];
        if again.iter().any(|e| i32::from(e.raw()) == -res) {
            return Step::Again;
        }
        self.listens.remove(&tag);
        Step::Ends(failed(res))
    }

    /// The connection an accept of the listen `hot` made, `res` (not negative) its completion's
    /// result. A TCP listen's: the slot of the kernel's half it was put in. A Unix listen's
    /// ([`UNIX_PEER`]): a descriptor, whose peer is checked by the decision every driver's
    /// accept takes (`crate::net::Listener::admit`, net.rs `peer_is`) BEFORE it is put in the
    /// driver's half of the table and handed to anyone; refused (another user, or a uid that
    /// cannot be read), it is closed here unread: `Ok(None)`, as the other drivers skip a
    /// `ConnectionAborted` accept. `Err`: the table could not take it (`Table::install`).
    fn admit_accepted(&mut self, hot: Hot, res: i32) -> io::Result<Option<Fixed>> {
        if hot.flags & UNIX_PEER == 0 {
            let slot = u32::try_from(res).map_err(io::Error::other)?;
            return Ok(Some(self.table.accepted(slot)));
        }
        // SAFETY: a Unix listen's accept asks for no file slot (`sqes`, `splice_fd_in` 0), so its
        // result is a descriptor the kernel just made in this process's table, which nothing
        // else names: owning it here closes it exactly once.
        let fd = unsafe { OwnedFd::from_raw_fd(res) };
        let listener = self
            .listeners
            .get(Handle::from_bits(hot.of))
            .ok_or_else(|| io::Error::other("missing io_uring listener"))?;
        let refused = listener.admit(blaze_sys::Fd::new(fd.as_raw_fd())).is_err();
        // The planted bug of `a_foreign_peer_is_closed_unread_on_the_ring`: the check left out.
        #[cfg(test)]
        let refused = refused && !self.peers_unchecked;
        if refused {
            drop(fd);
            return Ok(None);
        }
        self.table.install(fd).map(Some)
    }

    /// The multishot receive `hot` completed with `res`, its bytes in the provided buffer its
    /// `flags` name.
    fn received(&mut self, hot: Hot, res: i32, flags: u32) -> Step {
        let conn = Conn(hot.of);
        let more = flags & CQE_F_MORE != 0;
        if flags & CQE_F_BUFFER != 0 {
            let bid = u16::try_from(flags >> CQE_BUFFER_SHIFT).unwrap_or(u16::MAX);
            let Uring { provided, conns, ready, .. } = self;
            if res > 0 {
                if let Some(connection) = conns.get_mut(conn_of(conn)).filter(|c| !c.hung) {
                    take_in(connection, provided.bytes(bid, res.unsigned_abs().to_usize()), ready);
                }
            }
            provided.give(bid);
        }
        let Some(connection) = self.conns.get_mut(conn_of(conn)) else {
            return if more { Step::Held } else { Step::Ends(None) };
        };
        if !more {
            connection.receiving = None;
            connection.pausing = false;
            match res {
                // The peer hung up, or reset it: as good as hung up, for a reader.
                0 => connection.ended = Some(Ok(())),
                _ if res == -i32::from(Errno::ConnReset.raw()) => connection.ended = Some(Ok(())),
                // Interrupted, out of buffers, or paused: armed again once it is wanted.
                _ if res == -i32::from(Errno::Intr.raw())
                    || res == -i32::from(Errno::NoBufs.raw())
                    || res == -i32::from(Errno::Canceled.raw())
                    || res > 0 => {}
                _ => connection.ended = Some(Err(error(res))),
            }
            return Step::Ends(None);
        }
        if connection.inbox.len() >= INBOX && !connection.pausing {
            let Some(id) = connection.receiving else {
                self.fail_unsubmitted(&io::Error::other("missing armed io_uring receive"));
                return Step::Held;
            };
            connection.pausing = true;
            self.cancel(id);
        }
        self.deliver(conn);
        Step::Held
    }

    /// The send `id` completed with `res`. A zero-copy one ends once its last send's result and
    /// every notification are in, the kernel then done with the asker's pages.
    fn sent(&mut self, id: Id, hot: Hot, res: i32, flags: u32) -> Step {
        let Some(bytes) = self.ops.buf(id) else { return invalid_request() };
        let len = bytes.len();
        if hot.flags & ZERO_COPY == 0 {
            if res < 0 {
                if res == -i32::from(Errno::Intr.raw()) || res == -i32::from(Errno::Again.raw()) {
                    return Step::Again;
                }
                return self.unsent(id, res.saturating_neg());
            }
            let Ok(put) = self.progress(id, res, len) else {
                return self.unsent(id, i32::from(Errno::Io.raw()));
            };
            return match (put < len, res) {
                (false, _) => {
                    // Its bytes are the asker's again: the kernel reads them no more.
                    let Some(mut bytes) = self.ops.buf_mut(id).map(mem::take) else {
                        return invalid_request();
                    };
                    bytes.clear();
                    Step::Ends(Some(Done::Sent(bytes)))
                }
                (true, 0) => self.unsent(id, i32::from(Errno::Io.raw())),
                (true, _) => Step::Again,
            };
        }
        // An invalid count fails the send, but outstanding notifications still own the pages.
        let oversized = flags & CQE_F_NOTIF == 0 && res > 0 && self.progress(id, res, len).is_err();
        let len = crate::wide_len(len);
        let Some(hot) = self.ops.get_mut(id) else { return invalid_request() };
        let mut errno = 0;
        if flags & CQE_F_NOTIF != 0 {
            // Only the first notification after hitting the limit resumes a short send.
            if hot.flags & FINISHED == 0 && hot.notifs == u16::MAX - 1 {
                return Step::Again;
            }
        } else {
            errno = match res {
                // No bytes sent. Keep any outstanding notification obligations below.
                _ if res == -i32::from(Errno::Intr.raw()) => 0,
                _ if res < 0 => res.saturating_neg(),
                _ if oversized => i32::from(Errno::Io.raw()),
                0 if hot.done < len => i32::from(Errno::Io.raw()),
                _ => 0,
            };
            if errno == 0 && hot.done < len {
                // Reserve room for the next notification before lending the pages again.
                return if hot.notifs == u16::MAX { Step::Held } else { Step::Again };
            }
            hot.flags |= FINISHED;
        }
        let (finished, notifs) = (hot.flags & FINISHED != 0, hot.notifs);
        if errno != 0 {
            let Some(cold) = self.ops.cold_mut(id) else { return invalid_request() };
            let [result, ..] = &mut cold.results;
            *result = errno;
        }
        if !finished || notifs != 0 {
            return Step::Held;
        }
        self.zero_copy_sends = self.zero_copy_sends.saturating_add(1);
        let Some(cold) = self.ops.cold(id) else { return invalid_request() };
        let [result, ..] = cold.results;
        match result {
            0 => {
                let Some(mut bytes) = self.ops.buf_mut(id).map(mem::take) else {
                    return invalid_request();
                };
                bytes.clear();
                Step::Ends(Some(Done::Sent(bytes)))
            }
            errno => self.unsent(id, errno),
        }
    }

    /// The send `id` ends failed with `errno`, its buffer handed back cleared.
    fn unsent(&mut self, id: Id, errno: i32) -> Step {
        let Some(bytes) = self.ops.buf_mut(id).map(mem::take) else { return invalid_request() };
        Step::Ends(Some(Done::unsent(bytes, io::Error::from_raw_os_error(errno))))
    }

    /// Stops the watch, listen or watch of memory pressure whose request is `id`: through the
    /// ring, or here if the request has not reached the kernel yet.
    pub(super) fn stop(&mut self, id: Id) {
        let Some(hot) = self.ops.get_mut(id) else { return };
        let (tag, kind, of) = (hot.tag, hot.kind, hot.of);
        if kind == Kind::Watch {
            let Some(watching) = self.watchings.get_mut(Handle::from_bits(of)) else {
                self.fail_unsubmitted(&io::Error::other("missing watch during stop"));
                return;
            };
            if mem::replace(&mut watching.stopping, true) {
                return;
            }
        } else if matches!(kind, Kind::Accept | Kind::Pressure) {
            if hot.flags & STOPPING != 0 {
                return;
            }
            hot.flags |= STOPPING;
        } else {
            self.fail_unsubmitted(&io::Error::other("invalid io_uring request to stop"));
            return;
        }
        let Some(at) = self.waiting.iter().position(|&it| it == id) else {
            self.cancel(id);
            return;
        };
        self.waiting.remove(at);
        let done = if kind == Kind::Watch {
            self.watches.remove(&tag);
            let Some(watching) = self.watchings.get_mut(Handle::from_bits(of)) else {
                self.fail_unsubmitted(&io::Error::other("missing watch during stop"));
                return;
            };
            unflushed(&mut self.ready, &mut watching.flushes);
            Done::Unwatched
        } else if kind == Kind::Pressure {
            self.watches.remove(&tag);
            Done::Unwatched
        } else {
            self.listens.remove(&tag);
            Done::Unlistened
        };
        self.ready.push(Completion { tag, done });
        self.end(id);
    }

    /// Asks the watch `watch` for the flush `tag`. Its read, run by the ring's kernel thread,
    /// would race a read of the descriptor here, so a read in the kernel is cancelled and the
    /// flush answered once its completion is in ([`flushed`]); a read still waiting for room
    /// in the ring reads nothing, so the descriptor is drained now.
    pub(super) fn flush(&mut self, watch: Tag, tag: Tag) -> io::Result<()> {
        let Some(&id) = self.watches.get(&watch) else {
            // alloc: an error path.
            return Err(io::Error::other(format!("nothing is watched as {watch:?}")));
        };
        let waiting = self.waiting.contains(&id);
        let hot =
            self.ops.get(id).ok_or_else(|| io::Error::other("missing watch read during flush"))?;
        if hot.kind != Kind::Watch {
            // alloc: an error path.
            return Err(io::Error::other(format!(
                "{watch:?} watches memory pressure, not a directory: there is nothing to flush"
            )));
        }
        let Watching { tree, buffer, stopping, flushes, journal, .. } = self
            .watchings
            .get_mut(Handle::from_bits(hot.of))
            .ok_or_else(|| io::Error::other("missing watch during flush"))?;
        if *stopping {
            return Err(io::Error::other("the watch ended before the flush"));
        }
        flushes.push(tag);
        let handle = Handle::from_bits(hot.of);
        if waiting {
            flushed(&mut self.ready, watch, tree, buffer, flushes, journal.as_ref());
            self.grow(watch, handle);
            return Ok(());
        }
        // While a grow is pending the flush waits for its merge, which cancels the read then
        // ([`Uring::answer_flushes`]).
        if flushes.len() == 1 && !tree.pending() {
            self.cancel(id);
        }
        Ok(())
    }

    /// Hands the [`Walker`] the directories the watch `tag` heard made
    /// ([`crate::watch::Tree::grow`]), where it has any and none of its grows is out. With no
    /// room on the walker the watch waits in [`Uring::ungrown`] until a walk ends. A grow that
    /// cannot be made or handed over is merged at once as failed, which tells the watch's
    /// changes lost (whoever watches looks again) and lets its flushes go.
    pub(super) fn grow(&mut self, tag: Tag, handle: Handle<Watching>) {
        let bits = handle.to_bits();
        let Some(watching) = self.watchings.get_mut(handle) else { return };
        if watching.stopping || watching.queued || !watching.tree.pending() {
            return;
        }
        if self.starting.len() + self.grows_out >= STARTS {
            watching.queued = true;
            self.ungrown.push_back((tag, handle));
            return;
        }
        let grow = match watching.tree.grow() {
            Ok(Some(grow)) => grow,
            Ok(None) => return,
            Err(_) => {
                let done = told(watching.journal.as_ref(), crate::watch::lost());
                self.ready.push(Completion { tag, done });
                self.answer_flushes(tag, handle);
                return;
            }
        };
        let sent = match self.walker() {
            Ok(walker) => match walker.inbox.try_send(Walking::Grow(tag, bits, grow)) {
                Ok(()) => Ok(()),
                Err(refused) => match refused.into_inner() {
                    Walking::Grow(_, _, grow) => Err((
                        grow,
                        io::Error::other("the thread that walks inotify's watches has ended"),
                    )),
                    Walking::Start(_, _) => {
                        self.fail_unsubmitted(&io::Error::other("wrong refused inotify request"));
                        return;
                    }
                },
            },
            Err(why) => Err((grow, why)),
        };
        match sent {
            Ok(()) => {
                self.grows_out += 1;
                self.offloaded(tag);
            }
            Err((grow, why)) => {
                // A refused grow never took a slot. The current drain can keep going.
                self.apply_grown(Grown { tag, watching: bits, grown: grow.refused(why) });
            }
        }
    }

    /// Give the released slot to the oldest waiting watch before this one can grow again.
    pub(super) fn merge(&mut self, result: Grown) {
        self.grows_out -= 1;
        self.drain_ungrown();
        self.apply_grown(result);
    }

    /// Startup and growth share one bound. A removed watch leaves a stale handle here,
    /// even if its tag and slot have both been reused. A stopping watch is skipped by `grow`.
    pub(super) fn drain_ungrown(&mut self) {
        while self.starting.len() + self.grows_out < STARTS {
            let Some((tag, handle)) = self.ungrown.pop_front() else { break };
            if let Some(watching) = self.watchings.get_mut(handle) {
                watching.queued = false;
                self.grow(tag, handle);
            }
        }
    }

    /// A grow merged into its watch: what it found told, the
    /// watch's next grow handed over (directories heard made meanwhile), and its flushes
    /// answered once nothing is pending. A grow of a watch that ended is dropped (its watches
    /// went with the instance).
    fn apply_grown(&mut self, Grown { tag, watching, grown }: Grown) {
        let handle = Handle::from_bits(watching);
        if let Some(it) = self.watchings.get_mut(handle) {
            if it.stopping {
                return;
            }
            let done = it.tree.grown(grown);
            if !matches!(&done, Done::Changed { files, lost: false } if files.is_empty()) {
                let done = told(it.journal.as_ref(), done);
                self.ready.push(Completion { tag, done });
            }
            self.grow(tag, handle);
            self.answer_flushes(tag, handle);
        }
    }

    /// The flushes of the watch `tag` that waited for its grows, answered once none is
    /// pending: drained here where its read still waits for room in the ring, else its read
    /// cancelled and the flushes answered as the cancel completes ([`flushed`]).
    pub(super) fn answer_flushes(&mut self, tag: Tag, handle: Handle<Watching>) {
        let Some(&id) = self.watches.get(&tag) else { return };
        if self
            .ops
            .get(id)
            .map_or(true, |hot| hot.kind != Kind::Watch || hot.of != handle.to_bits())
        {
            return;
        }
        let waiting = self.waiting.contains(&id);
        let Some(watching) = self.watchings.get_mut(handle) else { return };
        if watching.flushes.is_empty() || watching.stopping || watching.tree.pending() {
            return;
        }
        if waiting {
            let Watching { tree, buffer, flushes, journal, .. } = watching;
            flushed(&mut self.ready, tag, tree, buffer, flushes, journal.as_ref());
            self.grow(tag, handle);
        } else {
            self.cancel(id);
        }
    }

    /// The [`Walker`], made for the first walk with the test's gate where it has one.
    fn walker(&mut self) -> io::Result<&Walker> {
        if self.walker.is_none() {
            #[cfg(test)]
            let gate = self.walk_gate.take();
            #[cfg(not(test))]
            let gate = ();
            let walker = Walker::new(Arc::clone(&self.root), Arc::clone(&self.offload.wake), gate)?;
            self.walker = Some(walker);
        }
        self.walker.as_ref().ok_or_else(|| io::Error::other("missing inotify walker"))
    }

    pub(super) fn spawn(&mut self, tag: Tag, command: Box<Command>) -> io::Result<()> {
        let crate::process::Started { pid, pidfd, stdin, stdout, stderr, mut finish } =
            crate::process::start(&self.spawn_dirs, command, self.confine.as_ref())?;
        // Reaped only as this driver's loop polls its exit: a stall report names the tag.
        finish.waited_by(tag);
        let input = mem::take(&mut finish.command.stdin);
        let parts = 3 + usize::from(stdin.is_some());
        let mut pending = ManuallyDrop::new(Spawning {
            tag,
            pid,
            pidfd,
            finish,
            stdout: Vec::new(), // alloc: empty until the process writes; the spawn's own output.
            stderr: Vec::new(), // alloc: empty until the process writes; the spawn's own output.
            parts,
            exited: false,
            failed: None,
        });
        // Slab allocation can fail after the child starts. Keep ownership until
        // try_insert_with has a slot, so even that path kills and reaps it.
        let spawn = match self.spawns.try_insert_with(|_| {
            // SAFETY: the slab calls its FnOnce only on success, after reserving the
            // slot. On error it never called it, so only that arm still owns pending.
            unsafe { ManuallyDrop::take(&mut pending) }
        }) {
            Ok(spawn) => spawn,
            Err(error) => {
                let child = ManuallyDrop::into_inner(pending);
                drop((stdin, stdout, stderr));
                let killed = kill(child.pidfd.as_raw_fd());
                let reaped = child.finish.exited(child.pid, child.stdout, child.stderr).map(|_| ());
                // alloc: the error of recording the child and both cleanup outcomes.
                return Err(io::Error::other(format!(
                    "tracking spawned child: {error}, kill: {killed:?}, reap: {reaped:?}"
                )));
            }
        };
        self.spawning.insert(tag, spawn);
        let of = spawn.to_bits();
        self.start(Hot::new(tag, Kind::Exit, of), ops::NO_BYTES, Cold::EMPTY);
        let buffer = self.buffer();
        self.start(
            Hot::new(tag, Kind::Output, of),
            buffer,
            Cold { fds: [Some(stdout), None], ..Cold::EMPTY },
        );
        let buffer = self.buffer();
        let mut hot = Hot::new(tag, Kind::Output, of);
        hot.flags |= STDERR;
        self.start(hot, buffer, Cold { fds: [Some(stderr), None], ..Cold::EMPTY });
        if let Some(fd) = stdin {
            self.start(
                Hot::new(tag, Kind::Input, of),
                input,
                Cold { fds: [Some(fd), None], ..Cold::EMPTY },
            );
        }
        Ok(())
    }

    fn add(&mut self, socket: Fixed, tcp: bool) -> Conn {
        let conn = self.conns.insert(Connection {
            socket,
            users: 0,
            hung: false,
            tcp,
            inbox: VecDeque::new(), // alloc: empty until it receives; grown once and reused.
            recvs: VecDeque::new(), // alloc: empty until it is asked; grown once and reused.
            receiving: None,
            pausing: false,
            ended: None,
        });
        Conn(conn.to_bits())
    }

    /// Hands `conn`'s waiting `Recv`s what its inbox holds, or its end, and arms its receive
    /// where one waits for bytes not yet taken.
    pub(super) fn deliver(&mut self, conn: Conn) {
        let Some(connection) = self.conns.get_mut(conn_of(conn)) else { return };
        while let Some((tag, most, into)) = connection.recvs.front_mut() {
            let (tag, most) = (*tag, *most);
            let done = match &connection.ended {
                _ if most == 0 => Done::Read(mem::take(into)),
                _ if !connection.inbox.is_empty() => {
                    let n = most.min(RECV_MOST).min(connection.inbox.len());
                    let (front, back) = connection.inbox.as_slices();
                    let split = front.len().min(n);
                    // alloc: none once the asker's buffer has room for `n` more.
                    into.extend_from_slice(front.split_at(split).0);
                    into.extend_from_slice(back.split_at(n - split).0);
                    connection.inbox.drain(..n);
                    Done::Read(mem::take(into))
                }
                Some(Ok(())) => Done::Read(mem::take(into)),
                Some(Err(why)) => Done::unread(mem::take(into), why),
                None => break,
            };
            connection.recvs.pop_front();
            self.ready.push(Completion { tag, done });
        }
        let arm = connection.receiving.is_none()
            && connection.ended.is_none()
            && !connection.hung
            && !connection.recvs.is_empty()
            && connection.inbox.len() < INBOX;
        if !arm {
            return;
        }
        connection.users += 1;
        let id = self.start(Hot::new(NOBODYS, Kind::Recv, conn.0), ops::NO_BYTES, Cold::EMPTY);
        if let Some(connection) = self.conns.get_mut(conn_of(conn)) {
            connection.receiving = Some(id);
        }
    }

    /// Shuts `conn` both ways through the ring, its waiting receives answered empty, and lets
    /// it go once nothing in flight uses it.
    pub(super) fn hang_up(&mut self, conn: Conn, tag: Tag) -> io::Result<()> {
        let connection =
            self.conns.get_mut(conn_of(conn)).filter(|it| !it.hung).ok_or_else(|| gone(conn))?;
        connection.hung = true;
        connection.inbox.clear();
        connection.users += 1;
        let receiving = connection.receiving;
        for (tag, _, into) in connection.recvs.drain(..) {
            self.ready.push(Completion { tag, done: Done::Read(into) });
        }
        if let Some(id) = receiving {
            self.cancel(id);
        }
        self.start(Hot::new(tag, Kind::Shutdown, conn.0), ops::NO_BYTES, Cold::EMPTY);
        Ok(())
    }

    /// Unwatch addresses both directory and pressure watches by tag alone. Keep the tag
    /// reserved through startup and cancellation until the original watch actually ends.
    fn require_free_watch_tag(&self, tag: Tag) -> io::Result<()> {
        if self.starting.contains_key(&tag) || self.watches.contains_key(&tag) {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!("a watch already owns {tag:?}"),
            ));
        }
        Ok(())
    }

    /// Starts the watch `tag` of `dir`, into the tables of one that ended where there is one;
    /// an [`crate::Effect::Journal`]'s with its `first` batch. fanotify's start is a constant number
    /// of system calls, made here; inotify's is a walk of the tree, handed to the [`Walker`],
    /// so this returns at once whatever the tree's size, and the watch is in place once the
    /// walk is done ([`Uring::put_in_place`]): until then a look under it waits
    /// ([`Uring::holds`]).
    pub(super) fn watch(&mut self, tag: Tag, dir: FileName, first: Option<Done>) -> io::Result<()> {
        self.require_free_watch_tag(tag)?;
        let (spare, flushes) = match self.trees.pop() {
            Some((spare, flushes)) => (Some(spare), flushes),
            None => (None, Vec::new_in(Global)),
        };
        let walk = match crate::watch::Tree::begin(spare, &self.root, &dir, true)? {
            crate::watch::Begun::Watching(tree) => {
                self.in_place(tag, tree, Starting { dir, first, flushes, stop: false });
                return Ok(());
            }
            #[cfg(test)]
            crate::watch::Begun::Walk(walk) if self.walks_here => {
                let tree = walk.run(&self.root)?;
                self.in_place(tag, tree, Starting { dir, first, flushes, stop: false });
                return Ok(());
            }
            crate::watch::Begun::Walk(walk) => walk,
        };
        if self.starting.len() + self.grows_out >= STARTS {
            return Err(io::Error::other(format!(
                "watching {dir}: {STARTS} walks of inotify are out already (watches starting, \
                 each a walk of its tree, and new directories being watched), the most at once"
            )));
        }
        // Bounded by `STARTS`, as the walks out are: never full here.
        if self.walker()?.inbox.try_send(Walking::Start(tag, walk)).is_err() {
            return Err(io::Error::other(format!(
                "watching {dir}: the thread that walks inotify starts has ended"
            )));
        }
        self.starting.insert(tag, Starting { dir, first, flushes, stop: false });
        self.offloaded(tag);
        Ok(())
    }

    /// The watch `tag` in place, `tree` its start: its read in flight, and a journal's first
    /// batch told.
    pub(super) fn in_place(&mut self, tag: Tag, tree: crate::watch::Tree, start: Starting) {
        let Starting { dir, first, flushes, .. } = start;
        let buffer = self.buffer();
        let journal = first.is_some().then_some(dir);
        let watch = self.watchings.insert(Watching {
            tree,
            buffer,
            stopping: false,
            queued: false,
            flushes,
            journal,
        });
        let id =
            self.start(Hot::new(tag, Kind::Watch, watch.to_bits()), ops::NO_BYTES, Cold::EMPTY);
        self.watches.insert(tag, id);
        if let Some(first) = first {
            self.ready.push(Completion { tag, done: first });
        }
    }

    /// Watches memory pressure as `tag` ([`crate::Effect::Pressure`]): a PSI trigger ([`PSI_TRIGGER`])
    /// armed on [`crate::cgroup::pressure_file`], opened read-write and non-blocking as the
    /// kernel asks of a trigger, and polled for `POLLPRI` through the ring. A kernel without PSI
    /// (no file), or one before 6.5 that lets only `CAP_SYS_RESOURCE` arm a trigger (`EPERM`),
    /// fails it here, naming the file: the asker runs without a pressure source.
    pub(super) fn pressure(&mut self, tag: Tag) -> io::Result<()> {
        use std::{io::Write as _, os::unix::fs::OpenOptionsExt as _};
        self.require_free_watch_tag(tag)?;
        let path = crate::cgroup::pressure_file()?;
        let named = |error: io::Error, doing: &str| {
            // alloc: an error path.
            io::Error::new(error.kind(), format!("{doing} {}: {error}", path.display()))
        };
        let mut file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .custom_flags(
                i32::try_from((OpenFlags::NONBLOCK | OpenFlags::CLOSE_ON_EXEC).bits())
                    .map_err(io::Error::other)?,
            )
            .open(&path)
            .map_err(|error| named(error, "opening the memory pressure file"))?;
        file.write_all(PSI_TRIGGER).map_err(|error| {
            named(
                error,
                &format!(
                    "arming the PSI trigger {:?} on",
                    String::from_utf8_lossy(PSI_TRIGGER.strip_suffix(b"\0").unwrap_or(PSI_TRIGGER))
                ),
            )
        })?;
        // The path rides in the request's buffer, which a poll does not use, for the error
        // that names it.
        // alloc: once per watch of memory pressure, one per daemon.
        let path = path.into_os_string().into_encoded_bytes();
        let id = self.start(
            Hot::new(tag, Kind::Pressure, 0),
            path,
            Cold { fds: [Some(OwnedFd::from(file)), None], ..Cold::EMPTY },
        );
        self.watches.insert(tag, id);
        Ok(())
    }

    /// The poll of the watch of memory pressure `hot` (request `id`) completed with `res`.
    /// Stopping, it ends; an event is a [`Done::Pressed`] and the poll is asked again; an error,
    /// or a trigger the kernel tore down (its cgroup removed: `POLLERR`), ends it, naming the
    /// file.
    fn pressed(&mut self, id: Id, hot: Hot, res: i32) -> Step {
        if hot.flags & STOPPING != 0 || res == -i32::from(Errno::Canceled.raw()) {
            self.watches.remove(&hot.tag);
            return Step::Ends(Some(Done::Unwatched));
        }
        if res == -i32::from(Errno::Intr.raw()) {
            return Step::Again;
        }
        let gone = i32::from((PollEvents::ERR | PollEvents::HUP | PollEvents::NVAL).bits());
        if res < 0 || res & gone != 0 {
            self.watches.remove(&hot.tag);
            let why = if res < 0 { error(res) } else { format!("poll said {res:#x}") }; // alloc: an error path.
            let Some(bytes) = self.ops.buf(id) else { return invalid_request() };
            let path = String::from_utf8_lossy(bytes);
            // alloc: an error path.
            let why = format!("watching memory pressure through the PSI trigger on {path}: {why}");
            return Step::Ends(Some(Done::Failed(IoError(why))));
        }
        if res & i32::from(PollEvents::PRI.bits()) != 0 {
            // PSI says nothing of how bad: no trigger here is the critical one.
            return Step::Goes(Done::Pressed { critical: false });
        }
        Step::Again
    }

    /// Sends that went from the asker's pages and ended, since the driver was made.
    pub fn zero_copy_sends(&self) -> u64 {
        self.zero_copy_sends
    }
}

/// `bytes` received on `connection`: straight into the buffers of the receives waiting, in
/// order, while nothing received before waits in its inbox, so most bytes are copied once
/// (from the provided buffer to the asker's); the rest into its inbox, for receives to come.
fn take_in(connection: &mut Connection, mut bytes: &[u8], ready: &mut Vec<Completion>) {
    while connection.inbox.is_empty() && !bytes.is_empty() {
        let Some((tag, most, into)) = connection.recvs.front_mut() else { break };
        if *most == 0 {
            break;
        }
        let n = (*most).min(RECV_MOST).min(bytes.len());
        // alloc: none once the asker's buffer has room for `n` more.
        let (taken, rest) = bytes.split_at(n);
        into.extend_from_slice(taken);
        bytes = rest;
        let (tag, into) = (*tag, mem::take(into));
        connection.recvs.pop_front();
        ready.push(Completion { tag, done: Done::Read(into) });
    }
    // alloc: none once the inbox has grown to what is received ahead of its asking.
    connection.inbox.extend(bytes);
}

impl Drop for Uring {
    /// Kills the processes of spawns in flight and takes back from the kernel every buffer
    /// it was lent (every request cancelled, its completions waited for), so none is freed
    /// while the kernel may still read or write it. What it does not give back in time is
    /// leaked, with the provided buffers its receives write into.
    fn drop(&mut self) {
        for (_, spawn) in self.spawns.iter() {
            if !spawn.exited {
                _ = kill(spawn.pidfd.as_raw_fd());
            }
        }
        self.waiting.clear();
        self.on_open.clear();
        self.slot_waiting.clear();
        self.load_waiting.clear();
        // Those the kernel holds nothing of: never handed to it, or every completion in.
        // alloc: drop, once.
        let idle: Vec<Id> =
            self.ops.iter().filter_map(|(id, hot)| (owed(hot) == 0).then_some(id)).collect();
        for id in idle {
            self.ops.remove(id);
        }
        let clock = Monotonic::since(self.start);
        let deadline = Deadline::after(clock.now(), LETTING_GO);
        let mut posted = Vec::new(); // alloc: the driver's drop, once.
        let cancel = Sqe {
            opcode: OP_ASYNC_CANCEL,
            fd: -1,
            op_flags: ASYNC_CANCEL_ALL | ASYNC_CANCEL_ANY,
            user_data: NOBODY,
            ..Sqe::default()
        };
        let mut alive = true;
        while alive && !self.ops.is_empty() && !self.ring.push(&[cancel]) {
            alive = !deadline.passed(clock.now()) && self.ring.enter(None, &clock).is_ok();
            self.ring.reap(|user_data, res, flags| posted.push((user_data, res, flags)));
        }
        // Even a failed enter can leave posted descriptors to reclaim.
        loop {
            for (user_data, res, flags) in posted.drain(..) {
                let (id, link) = of_data(user_data);
                if let Some(hot) = self.ops.get_mut(id) {
                    let valid = retire(hot, link, flags);
                    let retired = *hot;
                    self.discard_result(retired, res, flags);
                    if valid && owed(&retired) == 0 {
                        self.ops.remove(id);
                    }
                }
            }
            self.provided.publish();
            let lent = self.ops.iter().any(|(_, it)| it.kind != Kind::Cancel);
            if !alive || !lent || deadline.passed(clock.now()) {
                break;
            }
            alive = self.ring.enter(Some(deadline), &clock).is_ok();
            self.ring.reap(|user_data, res, flags| posted.push((user_data, res, flags)));
        }
        self.spawning.clear();
        // alloc: the driver's drop, once.
        let spawns: Vec<Handle<Spawning>> = self.spawns.iter().map(|(it, _)| it).collect();
        for spawn in spawns {
            if let Some(child) = self.spawns.remove(spawn) {
                _ = child.end();
            }
        }
        if self.ops.iter().any(|(_, it)| it.kind != Kind::Cancel) {
            return;
        }
        // SAFETY: dropped once, here; no request the kernel holds writes into a provided buffer
        // any more (the check above). Where one does, it is leaked with what it uses.
        unsafe { ManuallyDrop::drop(&mut self.provided) };
        // SAFETY: as above: no request the kernel holds reads or writes a buffer, address or
        // cold record in the columns.
        unsafe { ManuallyDrop::drop(&mut self.ops) };
        // SAFETY: as above: no rename the kernel holds reads a name.
        unsafe { ManuallyDrop::drop(&mut self.paths) };
        // SAFETY: as above: no watch's read the kernel holds writes into a watching's buffer.
        unsafe { ManuallyDrop::drop(&mut self.watchings) };
        // SAFETY: as above: no connect the kernel holds reads an address.
        unsafe { ManuallyDrop::drop(&mut self.connectings) };
        // SAFETY: as above: no read of the wake the kernel holds writes into the count.
        unsafe { ManuallyDrop::drop(&mut self.wake_count) };
    }
}

#[cfg(test)]
mod completion_tests {
    use std::{io::Read as _, os::fd::IntoRawFd as _, os::unix::net::UnixStream};

    use super::{
        ABANDONED, CQE_F_MORE, CQE_F_NOTIF, Cold, Errno, Hot, Kind, LINKS, Sqe, Step, Tag, UNIX_PEER,
        Uring, ZERO_COPY, data, filled, ops, owed, remaining_chain, retire, returns_fd, spare_of,
    };
    use crate::{ok, some};

    #[test]
    fn an_interrupted_directory_sync_never_replays_the_rename() {
        // A rename within a directory skips the second open (link 1).
        let chain = [0, 2, 3].map(|user_data| Sqe { user_data, ..Sqe::default() });
        for first in 0..chain.len() {
            let mut results = [0; LINKS];
            results[ok(usize::try_from(chain[first].user_data))] = -i32::from(Errno::Intr.raw());
            for sqe in &chain[first + 1..] {
                results[ok(usize::try_from(sqe.user_data))] = -i32::from(Errno::Canceled.raw());
            }
            let mut retry = chain;
            let n = remaining_chain(&mut retry, &results);
            assert_eq!(n, chain.len() - first);
            for (actual, expected) in retry[..n].iter().zip(&chain[first..]) {
                assert_eq!(actual.user_data, expected.user_data);
            }
        }
    }

    #[test]
    fn reads_write_only_the_remaining_spare_capacity() {
        // alloc: the synthetic read's destination.
        let mut bytes = Vec::with_capacity(3);
        for byte in [1u8, 2, 3] {
            let remaining = bytes.capacity() - bytes.len();
            let (addr, len) = spare_of(&mut bytes);
            assert_eq!(ok(usize::try_from(len)), remaining);
            assert!(len > 0);
            // SAFETY: simulate the kernel initializing the first byte of the spare
            // region just lent, with no intervening access or reallocation.
            unsafe { (addr as *mut u8).write(byte) };
            assert_eq!(filled(&mut bytes, 1), Ok(remaining > 1));
        }
        assert_eq!(bytes, [1, 2, 3]);
    }

    #[test]
    fn abandoned_opens_and_unix_accepts_close_only_process_descriptors() {
        let mut ring = ok(Uring::new("."));
        for kind in [Kind::Load, Kind::Open, Kind::Map, Kind::Clone, Kind::Accept] {
            let mut hot = Hot::new(Tag(1), kind, 0);
            hot.flags = ABANDONED;
            if kind == Kind::Accept {
                assert!(!returns_fd(&hot), "TCP accepts a fixed slot");
                hot.flags |= UNIX_PEER;
            }
            hot.links = 1;
            let id = ring.ops.insert(hot, ops::NO_BYTES, Cold::EMPTY);
            let (fd, mut peer) = ok(UnixStream::pair());
            ok(peer.set_nonblocking(true));
            ring.completed(data(id, 0), fd.into_raw_fd(), 0);
            assert_eq!(ok(peer.read(&mut [0])), 0, "{kind:?}");
        }
        for kind in [Kind::Write, Kind::WriteAt, Kind::Rename] {
            assert!(!returns_fd(&Hot::new(Tag(1), kind, 0)));
        }
    }

    #[test]
    fn a_clone_owns_the_first_descriptor_before_the_second_completes() {
        let mut ring = ok(Uring::new("."));
        let mut hot = Hot::new(Tag(1), Kind::Clone, 0);
        hot.links = 3;
        let id = ring.ops.insert(hot, ops::NO_BYTES, Cold::EMPTY);
        let (fd, mut peer) = ok(UnixStream::pair());
        ok(peer.set_nonblocking(true));
        ring.completed(data(id, 0), fd.into_raw_fd(), 0);
        assert!(ring.ops.cold(id).is_some_and(|cold| cold.fds[0].is_some()));
        drop(ring.ops.remove(id));
        assert_eq!(ok(peer.read(&mut [0])), 0);
    }

    #[test]
    fn short_zero_copy_sends_wait_for_notification_room() {
        let mut ring = ok(Uring::new("."));
        let mut hot = Hot::new(Tag(1), Kind::Send, 0);
        hot.flags = ZERO_COPY;
        hot.links = 1;
        hot.notifs = u16::MAX - 1;
        // alloc: the synthetic send's two bytes.
        let id = ring.ops.insert(hot, vec![1, 2], Cold::EMPTY);
        let mut complete = |flags, res| {
            let hot = some(ring.ops.get_mut(id));
            retire(hot, 0, flags);
            let retired = *hot;
            (owed(&retired), ring.sent(id, retired, res, flags))
        };
        let limit = usize::from(u16::MAX);
        assert!(matches!(complete(CQE_F_MORE, 1), (n, Step::Held) if n == limit));
        assert!(matches!(complete(CQE_F_NOTIF, 0), (n, Step::Again) if n == limit - 1));
        assert!(matches!(complete(CQE_F_NOTIF, 0), (n, Step::Held) if n == limit - 2));
        // A notification from an earlier send cannot retire the resumed send's link.
        let hot = some(ring.ops.get_mut(id));
        hot.links = 1;
        hot.notifs = 1;
        retire(hot, 0, CQE_F_NOTIF);
        assert_eq!(owed(hot), 1);
        retire(hot, 0, 0);
        assert_eq!(owed(hot), 0);
    }
}
