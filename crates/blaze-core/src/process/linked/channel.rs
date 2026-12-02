//! A connected channel between a parent and the child it starts linked: a Unix stream socket
//! pair ([`pair`]), the child's end given as its descriptor [`CHILD_FD`] (through
//! [`super::RunLink::inherit`]) and the parent's end read and written by deadline. Messages
//! are length-prefixed: four bytes of the body's length, big-endian, then the body (the
//! launcher's run wire, `blaze_launch::wire::split`, frames the same way).
//!
//! - [`Channel::recv_message`] reads until the caller's inbox starts with one whole message,
//!   or the deadline passes (the partial bytes stay in the inbox for the next call), or the
//!   child's end is closed: at a message boundary that is [`Message::Closed`]; inside a message
//!   it is [`ChannelError::Torn`] (a child that died mid-message), never a short message.
//! - [`Channel::send`] writes bytes that are whole messages, all of them, by the deadline;
//!   bytes that do not split into whole messages are refused before any is written
//!   ([`ChannelError::NotWhole`]), and a peer gone is [`ChannelError::Hangup`], never a
//!   `SIGPIPE`: Linux sends with `MSG_NOSIGNAL`, macOS sets `SO_NOSIGPIPE` on the parent's end.
//! - [`DeadlineFd`] is the same read by deadline for a pipe ([`super::Output::Pipe`]).
//!
//! Waits go through [`crate::wait::readable`] (`poll`) with the deadline asked, named.

use std::{
    alloc::Allocator,
    io,
    os::fd::{AsFd, AsRawFd as _, BorrowedFd, FromRawFd as _, OwnedFd},
};

use blaze_sys::{
    Errno, Fd,
    posix::{
        io::{PollEvents, PollFd},
        net::{AF_UNIX, MsgFlags, SO_RCVBUF, SO_SNDBUF, SOCK_STREAM, SOL_SOCKET, setsockopt_int},
    },
};
use core::ffi::c_int;
use core::sync::atomic::{AtomicBool, Ordering};

use crate::wait::{Clock, Deadline, Waited};

/// The descriptor the child's end is given as.
pub const CHILD_FD: u32 = 3;

/// The length prefix of a message: its body's length, big-endian.
pub const PREFIX: usize = 4;

/// The most bytes one read asks for.
const READ_MOST: usize = 64 << 10;

/// The kernel send/receive buffer size asked for each end of the Unix stream socket pair
/// (256 KiB): past macOS's tiny 8 KiB default `AF_UNIX` buffer while bounded. Asked once; a
/// refusal is [`ChannelOp::Buffers`]'s error, never a smaller size tried in its place. (Linux
/// takes it clamped to `net.core.wmem_max`/`rmem_max` without refusing; macOS refuses only
/// past `kern.ipc.maxsockbuf`, 8 MiB by default.)
const SOCKET_BUF: c_int = 256 << 10;

/// What a channel step was, for its error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ChannelOp {
    /// `socketpair`.
    Pair,
    /// Setting close-on-exec, non-blocking or `SO_NOSIGPIPE` on an end.
    Flags,
    /// Setting an end's `SO_SNDBUF` or `SO_RCVBUF` to [`SOCKET_BUF`].
    Buffers,
    /// Waiting for an end to be readable or writable (`poll`).
    Wait,
    Read,
    Write,
}

/// Why a channel step failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ChannelError {
    /// The system refused `op` with this error number.
    Os { op: ChannelOp, os: i32 },
    /// The peer closed its end inside a message: `have` of its `want` bytes came.
    Torn { have: usize, want: usize },
    /// A message's length is past the `most` its reader takes.
    TooLong { len: u32, most: u32 },
    /// The peer's end is closed: what was being written cannot arrive.
    Hangup,
    /// The deadline passed with `sent` of `of` bytes written: the peer reads a torn stream from
    /// here on, so the caller ends the child.
    WriteDeadline { sent: usize, of: usize },
    /// Bytes given to [`Channel::send`] that are not whole messages: `at` is where the last
    /// whole one ends.
    NotWhole { at: usize, of: usize },
}

impl core::fmt::Display for ChannelError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            ChannelError::Os { op, os } => write!(f, "the channel's {op:?}: {}", io::Error::from_raw_os_error(os)),
            ChannelError::Torn { have, want } => {
                write!(f, "the child closed its channel inside a message ({have} of {want} bytes)")
            }
            ChannelError::TooLong { len, most } => {
                write!(f, "a channel message of {len} bytes, past the {most} its reader takes")
            }
            ChannelError::Hangup => f.write_str("the child's end of the channel is closed"),
            ChannelError::WriteDeadline { sent, of } => {
                write!(f, "the deadline passed with {sent} of {of} bytes written to the child's channel")
            }
            ChannelError::NotWhole { at, of } => {
                write!(f, "{of} bytes to send are not whole channel messages (the last whole one ends at {at})")
            }
        }
    }
}

impl core::error::Error for ChannelError {}

/// How a read by deadline went.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Read {
    /// This many bytes came.
    Bytes(usize),
    /// The writer's end is closed and nothing is left.
    Closed,
    /// The deadline passed with nothing to read.
    Deadline,
}

/// How an incremental non-blocking/bounded write went.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Write {
    /// This many bytes were written into the channel.
    Bytes(usize),
    /// The deadline passed with the channel's send buffer still full (0 bytes written).
    Deadline,
}

/// Which directions of a [`Channel`] became ready in [`Channel::wait_ready`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ChannelReady {
    pub readable: bool,
    pub writable: bool,
}

/// How [`Channel::recv_message`] went.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Message {
    /// The inbox starts with a whole message of `len` bytes, its prefix counted (more bytes may
    /// follow it: a read takes what is there).
    Whole { len: usize },
    /// The deadline passed first; what came is in the inbox.
    Deadline,
    /// The child's end is closed at a message boundary, with nothing left.
    Closed,
}

/// The child's end, until the child is started with it: then dropped, so the parent holds the
/// one end and sees the child's close.
pub struct ChildEnd(OwnedFd);

impl AsFd for ChildEnd {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.0.as_fd()
    }
}

impl ChildEnd {
    /// The end, borrowed, to give as `(end.fd(), CHILD_FD)` (a caller without `std`'s `AsFd`).
    pub fn fd(&self) -> BorrowedFd<'_> {
        self.0.as_fd()
    }

    /// Consumes the handle and returns the underlying owned descriptor.
    pub fn into_fd(self) -> OwnedFd {
        self.0
    }
}

/// A descriptor read (and, for a socket, written) by deadline: non-blocking, close-on-exec.
pub struct DeadlineFd {
    fd: OwnedFd,
    what: &'static str,
}

/// Coalesced cross-thread wake pipe multiplexed into [`Channel::wait_ready_or_wake`] so
/// background worker completions wake the parent `poll()` in ~2 µs without any millisecond
/// polling tick.
///
/// N concurrent worker [`WakePipe::notify`] calls coalesce to a single 1-byte non-blocking pipe
/// write guarded by `armed`; the coordinator calls [`WakePipe::clear_if_armed`] before `poll()`
/// and re-drains worker completion channels whenever `clear_if_armed` returned `true` (zero
/// missed wakeups).
pub struct WakePipe {
    read: OwnedFd,
    write: OwnedFd,
    armed: AtomicBool,
}

impl WakePipe {
    /// Allocates a new non-blocking, close-on-exec wake pipe.
    pub fn new() -> Result<WakePipe, ChannelError> {
        let (read, write) = crate::raw::pipe().map_err(|error| io_os(ChannelOp::Pair, &error))?;
        blaze_sys::posix::io::set_nonblocking(Fd::new(read.as_raw_fd()), true)
            .map_err(|errno| sys(ChannelOp::Flags, errno))?;
        blaze_sys::posix::io::set_nonblocking(Fd::new(write.as_raw_fd()), true)
            .map_err(|errno| sys(ChannelOp::Flags, errno))?;
        Ok(WakePipe { read, write, armed: AtomicBool::new(false) })
    }

    /// Signals the waiting coordinator thread. Coalesces N concurrent calls into at most one
    /// 1-byte non-blocking pipe write while `armed` is set.
    #[inline]
    pub fn notify(&self) {
        if !self.armed.swap(true, Ordering::SeqCst) {
            let byte = [1u8; 1];
            loop {
                match blaze_sys::posix::io::write(Fd::new(self.write.as_raw_fd()), &byte) {
                    Ok(_) | Err(Errno::Again | Errno::Pipe) => break,
                    Err(Errno::Intr) => continue,
                    Err(_) => break,
                }
            }
        }
    }

    /// If armed, drains all pending wake bytes and clears `armed` with `SeqCst` ordering,
    /// returning `true` so the coordinator re-checks completion channels before sleeping in
    /// `poll()` (guaranteeing zero missed wakeups).
    #[inline]
    pub fn clear_if_armed(&self) -> bool {
        if !self.armed.load(Ordering::Acquire) {
            return false;
        }
        let mut buf = [0u8; 64];
        loop {
            match blaze_sys::posix::io::read(Fd::new(self.read.as_raw_fd()), &mut buf) {
                Ok(0) | Err(Errno::Again) => break,
                Ok(_) | Err(Errno::Intr) => continue,
                Err(_) => break,
            }
        }
        self.armed.store(false, Ordering::SeqCst);
        true
    }
}

/// The parent's end of a channel.
pub struct Channel {
    end: DeadlineFd,
}

/// A connected pair: the parent's [`Channel`] and the [`ChildEnd`] to give as [`CHILD_FD`].
pub fn pair() -> Result<(Channel, ChildEnd), ChannelError> {
    #[cfg(target_os = "linux")]
    let kind = SOCK_STREAM | blaze_sys::posix::net::SOCK_CLOEXEC;
    #[cfg(not(target_os = "linux"))]
    let kind = SOCK_STREAM;
    let ends = blaze_sys::posix::net::socketpair(AF_UNIX, kind, 0).map_err(|errno| sys(ChannelOp::Pair, errno))?;
    // SAFETY: the call made both; each is owned once from here.
    let parent = unsafe { OwnedFd::from_raw_fd(ends[0].raw()) };
    // SAFETY: as above.
    let child = unsafe { OwnedFd::from_raw_fd(ends[1].raw()) };
    #[cfg(not(target_os = "linux"))]
    {
        crate::net::set_cloexec(parent.as_raw_fd()).map_err(|error| io_os(ChannelOp::Flags, &error))?;
        crate::net::set_cloexec(child.as_raw_fd()).map_err(|error| io_os(ChannelOp::Flags, &error))?;
    }
    #[cfg(target_os = "macos")]
    setsockopt_int(Fd::new(parent.as_raw_fd()), SOL_SOCKET, blaze_sys::posix::net::SO_NOSIGPIPE, 1)
        .map_err(|errno| sys(ChannelOp::Flags, errno))?;
    set_socket_buf(parent.as_raw_fd())?;
    set_socket_buf(child.as_raw_fd())?;
    let end = DeadlineFd::new(parent, "the run child's channel").map_err(|error| io_os(ChannelOp::Flags, &error))?;
    Ok((Channel { end }, ChildEnd(child)))
}

/// `SO_SNDBUF` and `SO_RCVBUF` of the Unix stream socket `fd` set to [`SOCKET_BUF`], once
/// each: a refusal is the error ([`ChannelOp::Buffers`]), not a smaller size tried after.
fn set_socket_buf(fd: c_int) -> Result<(), ChannelError> {
    for opt in [SO_SNDBUF, SO_RCVBUF] {
        setsockopt_int(Fd::new(fd), SOL_SOCKET, opt, SOCKET_BUF).map_err(|errno| sys(ChannelOp::Buffers, errno))?;
    }
    Ok(())
}

impl DeadlineFd {
    /// `fd` made non-blocking (and close-on-exec), read by deadline from here on; `what` names
    /// its waits.
    pub fn new(fd: OwnedFd, what: &'static str) -> io::Result<DeadlineFd> {
        blaze_sys::posix::io::set_nonblocking(Fd::new(fd.as_raw_fd()), true)
            .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
        crate::net::set_cloexec(fd.as_raw_fd())?;
        Ok(DeadlineFd { fd, what })
    }

    /// Up to `into.len()` bytes by `deadline` on `clock`.
    pub fn read_some(&self, into: &mut [u8], deadline: Deadline, clock: &impl Clock) -> Result<Read, ChannelError> {
        loop {
            match blaze_sys::posix::io::read(Fd::new(self.fd.as_raw_fd()), into) {
                Ok(0) => return Ok(Read::Closed),
                Ok(n) => return Ok(Read::Bytes(n)),
                Err(Errno::Intr) => continue,
                // A Unix socket whose peer closed with bytes it never read (Linux), or a reset:
                // the peer is gone, which is the end of what it sends.
                Err(Errno::ConnReset) => return Ok(Read::Closed),
                Err(Errno::Again) => {}
                Err(errno) => return Err(sys(ChannelOp::Read, errno)),
            }
            if deadline.passed(clock.now()) {
                return Ok(Read::Deadline);
            }
            if !self.ready(PollEvents::IN, deadline, clock)? {
                return Ok(Read::Deadline);
            }
        }
    }

    /// Waits for `events` by `deadline`, returning the `revents` set when ready or `None` on
    /// deadline or when the process's active [`crate::interrupt::CommandInterrupt`] self-pipe
    /// wakes.
    fn poll_events(&self, events: PollEvents, deadline: Deadline, clock: &impl Clock) -> Result<Option<PollEvents>, ChannelError> {
        let interrupt_fd = crate::interrupt::active_wake_fd();
        let mut poll = [
            PollFd::new(Fd::new(self.fd.as_raw_fd()), events),
            PollFd::new(Fd::new(interrupt_fd.unwrap_or(-1)), PollEvents::IN),
        ];
        let count = if interrupt_fd.is_some() { 2 } else { 1 };
        // wakes: the kernel, when the peer writes, reads or closes, a stop signal rings the
        // command interrupt self-pipe, or the deadline.
        match crate::wait::readable(self.what, &mut poll[..count], deadline.finite(), clock) {
            Ok(Waited::Ready(_)) => {
                let rev = poll[0].found();
                if rev != PollEvents::NONE {
                    Ok(Some(rev))
                } else {
                    // Woken by command interrupt self-pipe: return promptly so caller observes
                    // cancellation immediately without sleeping to the full deadline.
                    Ok(None)
                }
            }
            Ok(Waited::Deadline) => Ok(None),
            Err(error) => Err(ChannelError::Os {
                op: ChannelOp::Wait,
                os: error.io_error().and_then(io::Error::raw_os_error).unwrap_or(0),
            }),
        }
    }

    /// Whether the descriptor became ready for `events` (or hung up, or failed: the next call
    /// says which) by `deadline`.
    fn ready(&self, events: PollEvents, deadline: Deadline, clock: &impl Clock) -> Result<bool, ChannelError> {
        Ok(self.poll_events(events, deadline, clock)?.is_some())
    }
}

/// Readiness outcome of [`Channel::wait_ready_or_wake_fd`] across the channel, an optional
/// [`WakePipe`], and an optional extra readable descriptor (e.g. a child PTY master fd).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct PollReady {
    pub channel: ChannelReady,
    pub woken: bool,
    pub extra_readable: bool,
}

impl Channel {
    /// Wraps an already-prepared non-blocking descriptor as a [`Channel`].
    pub fn from_end(end: DeadlineFd) -> Channel {
        Channel { end }
    }

    /// The underlying non-blocking descriptor.
    pub fn end(&self) -> &DeadlineFd {
        &self.end
    }

    /// The parent's end, for a wait on several descriptors at once.
    pub fn as_fd(&self) -> BorrowedFd<'_> {
        self.end.fd.as_fd()
    }

    /// Reads into the end of `into` until `into` starts with a whole message, by `deadline` on
    /// `clock`. `into` holds what an earlier call left (the start of a message) or nothing; the
    /// caller takes whole messages off its front. A message whose body is longer than `most` is
    /// refused before its body is read.
    pub fn recv_message<A: Allocator>(
        &mut self,
        into: &mut blaze_own::Vec<u8, A>,
        most: u32,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<Message, ChannelError> {
        loop {
            let want = match into.first_chunk::<PREFIX>() {
                Some(prefix) => {
                    let len = u32::from_be_bytes(*prefix);
                    if len > most {
                        return Err(ChannelError::TooLong { len, most });
                    }
                    PREFIX + len as usize
                }
                None => PREFIX,
            };
            if into.len() >= want && into.len() >= PREFIX {
                return Ok(Message::Whole { len: want });
            }
            // What the message still lacks, at least: a read takes what is there, up to
            // READ_MOST, so the next messages come in the same call.
            let ask = (want - into.len()).max(READ_MOST.min(4 * want)).min(READ_MOST);
            into.reserve(ask);
            let at = into.len();
            let spare = &mut into.spare_capacity_mut()[..ask];
            // SAFETY: `read` writes at most `ask` bytes into this spare capacity, which a byte
            // slice may view as written-to memory: the bytes past what `read` fills are never
            // read (the length is set to `at + n` alone below).
            let room = unsafe { core::slice::from_raw_parts_mut(spare.as_mut_ptr().cast::<u8>(), ask) };
            match self.end.read_some(room, deadline, clock)? {
                Read::Bytes(n) => {
                    // SAFETY: `read` initialised `n <= ask` bytes from `at`, within capacity.
                    unsafe { into.set_len(at + n) };
                }
                Read::Deadline => return Ok(Message::Deadline),
                Read::Closed if into.is_empty() => return Ok(Message::Closed),
                Read::Closed => return Err(ChannelError::Torn { have: into.len(), want }),
            }
        }
    }

    /// Writes as many bytes from `bytes` as fit into the channel without blocking once any byte
    /// has moved, waiting up to `deadline` only if 0 bytes fit immediately. Returns
    /// [`Write::Bytes`] with the count written, or [`Write::Deadline`] if the send buffer stayed
    /// full past `deadline`. The caller keeps any unwritten suffix and can pump reads/pipes before
    /// continuing, so arbitrary payload sizes never deadlock.
    pub fn send_some(&mut self, bytes: &[u8], deadline: Deadline, clock: &impl Clock) -> Result<Write, ChannelError> {
        if bytes.is_empty() {
            return Ok(Write::Bytes(0));
        }
        let mut sent = 0;
        while let Some(rest) = bytes.get(sent..)
            && !rest.is_empty()
        {
            #[cfg(target_os = "linux")]
            let flags = MsgFlags::NO_SIGNAL;
            #[cfg(not(target_os = "linux"))]
            let flags = MsgFlags::NONE;
            match blaze_sys::posix::net::send(Fd::new(self.end.fd.as_raw_fd()), rest, flags) {
                // A send of a non-empty `rest` that took nothing and failed nothing: no room
                // now, waited for as `EAGAIN` is (never a spin of sends).
                Ok(0) => {}
                Ok(put) => {
                    sent += put;
                    continue;
                }
                Err(Errno::Intr) => continue,
                Err(Errno::Pipe | Errno::ConnReset) => return Err(ChannelError::Hangup),
                Err(Errno::Again) => {}
                Err(errno) => return Err(sys(ChannelOp::Write, errno)),
            }
            if sent > 0 {
                return Ok(Write::Bytes(sent));
            }
            if deadline.passed(clock.now()) || !self.end.ready(PollEvents::OUT, deadline, clock)? {
                return Ok(Write::Deadline);
            }
        }
        Ok(Write::Bytes(sent))
    }

    /// Waits up to `deadline` for the channel to become readable (`want_read`) and/or writable
    /// (`want_write`) in a single `poll` call. Hangup or error marks both requested directions
    /// ready so the caller observes the close on its next read/write.
    pub fn wait_ready(
        &self,
        want_read: bool,
        want_write: bool,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<ChannelReady, ChannelError> {
        self.wait_ready_or_wake(want_read, want_write, None, deadline, clock).map(|(ready, _)| ready)
    }

    /// Waits up to `deadline` in a single `poll` call multiplexed over this channel (`want_read` /
    /// `want_write`), an optional [`WakePipe`] (`PollEvents::IN` on its read end), and the
    /// process's active [`crate::interrupt::CommandInterrupt`] self-pipe (`wake_fd`). Returns
    /// `(ready, woken)` where `woken` is `true` when `wake` or the command interrupt pipe signaled.
    pub fn wait_ready_or_wake(
        &self,
        want_read: bool,
        want_write: bool,
        wake: Option<&WakePipe>,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<(ChannelReady, bool), ChannelError> {
        let res = self.wait_ready_or_wake_fd(want_read, want_write, wake, None, deadline, clock)?;
        Ok((res.channel, res.woken))
    }

    /// Waits up to `deadline` in a single `poll` call multiplexed over this channel (`want_read` /
    /// `want_write`), an optional [`WakePipe`], and an optional extra readable descriptor (such as
    /// a child PTY master fd for zero-latency split-pane output streaming).
    pub fn wait_ready_or_wake_fd(
        &self,
        want_read: bool,
        want_write: bool,
        wake: Option<&WakePipe>,
        extra_read: Option<Fd>,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<PollReady, ChannelError> {
        let mut events = PollEvents::NONE;
        if want_read {
            events = events | PollEvents::IN;
        }
        if want_write {
            events = events | PollEvents::OUT;
        }
        let interrupt_fd = crate::interrupt::active_wake_fd();
        if (events == PollEvents::NONE && wake.is_none() && extra_read.is_none() && interrupt_fd.is_none()) || deadline.passed(clock.now()) {
            return Ok(PollReady::default());
        }
        let mut poll = [
            PollFd::new(Fd::new(-1), PollEvents::NONE),
            PollFd::new(Fd::new(-1), PollEvents::NONE),
            PollFd::new(Fd::new(-1), PollEvents::NONE),
            PollFd::new(Fd::new(-1), PollEvents::NONE),
        ];
        let mut count = 0usize;
        let ch_idx = if events != PollEvents::NONE {
            poll[count] = PollFd::new(Fd::new(self.end.fd.as_raw_fd()), events);
            let idx = count;
            count += 1;
            Some(idx)
        } else {
            None
        };
        let wake_idx = if let Some(w) = wake {
            poll[count] = PollFd::new(Fd::new(w.read.as_raw_fd()), PollEvents::IN);
            let idx = count;
            count += 1;
            Some(idx)
        } else {
            None
        };
        let extra_idx = if let Some(fd) = extra_read {
            poll[count] = PollFd::new(fd, PollEvents::IN);
            let idx = count;
            count += 1;
            Some(idx)
        } else {
            None
        };
        let interrupt_idx = if let Some(fd) = interrupt_fd {
            poll[count] = PollFd::new(Fd::new(fd), PollEvents::IN);
            let idx = count;
            count += 1;
            Some(idx)
        } else {
            None
        };
        // wakes: the kernel, when the peer writes/reads/closes, a worker rings `wake`, `extra_read`
        // receives child PTY output, a stop signal rings the command interrupt self-pipe, or `deadline` passes.
        match crate::wait::readable(self.end.what, &mut poll[..count], deadline.finite(), clock) {
            Ok(Waited::Ready(_)) => {
                let hup_mask = (PollEvents::HUP | PollEvents::ERR | PollEvents::NVAL).bits();
                let channel = match ch_idx {
                    Some(i) => {
                        let rev = poll[i].found();
                        let hup = rev.bits() & hup_mask != 0;
                        ChannelReady {
                            readable: want_read && (rev.contains(PollEvents::IN) || hup),
                            writable: want_write && (rev.contains(PollEvents::OUT) || hup),
                        }
                    }
                    None => ChannelReady::default(),
                };
                let worker_woken = wake_idx.is_some_and(|i| poll[i].found().contains(PollEvents::IN));
                let interrupt_woken = interrupt_idx.is_some_and(|i| poll[i].found().contains(PollEvents::IN));
                let extra_readable = extra_idx.is_some_and(|i| {
                    let rev = poll[i].found();
                    rev.contains(PollEvents::IN) || (rev.bits() & hup_mask != 0)
                });
                Ok(PollReady { channel, woken: worker_woken || interrupt_woken, extra_readable })
            }
            Ok(Waited::Deadline) => Ok(PollReady::default()),
            Err(error) => Err(ChannelError::Os {
                op: ChannelOp::Wait,
                os: error.io_error().and_then(io::Error::raw_os_error).unwrap_or(0),
            }),
        }
    }

    /// All of `bytes`, which are whole messages, written by `deadline` on `clock`.
    pub fn send(&mut self, bytes: &[u8], deadline: Deadline, clock: &impl Clock) -> Result<(), ChannelError> {
        let whole = whole_messages(bytes);
        if whole != bytes.len() {
            return Err(ChannelError::NotWhole { at: whole, of: bytes.len() });
        }
        let mut sent = 0;
        while let Some(rest) = bytes.get(sent..)
            && !rest.is_empty()
        {
            match self.send_some(rest, deadline, clock)? {
                Write::Bytes(n) if n > 0 => sent += n,
                Write::Bytes(_) | Write::Deadline => {
                    return Err(ChannelError::WriteDeadline { sent, of: bytes.len() });
                }
            }
        }
        Ok(())
    }
}

/// Where the last whole message at the front of `bytes` ends (a work list over the prefixes).
pub fn whole_messages(bytes: &[u8]) -> usize {
    let mut at = 0;
    while let Some(prefix) = bytes[at..].first_chunk::<PREFIX>() {
        let end = at + PREFIX + u32::from_be_bytes(*prefix) as usize;
        if end > bytes.len() {
            break;
        }
        at = end;
    }
    at
}

fn sys(op: ChannelOp, errno: Errno) -> ChannelError {
    ChannelError::Os { op, os: i32::from(errno.raw()) }
}

fn io_os(op: ChannelOp, error: &io::Error) -> ChannelError {
    ChannelError::Os { op, os: error.raw_os_error().unwrap_or(0) }
}

#[cfg(test)]
mod tests {
    //! The platform's rules: socketpair(2) "creates an unnamed pair of connected sockets";
    //! read(2) on a stream socket "returns zero ... end of file" once the peer has closed;
    //! send(2) "MSG_NOSIGNAL: Don't generate a SIGPIPE signal if the peer on a stream-oriented
    //! socket has closed the connection. The EPIPE error is still returned" (Linux), and
    //! SO_NOSIGPIPE on macOS (socket(2): "do not generate SIGPIPE, instead return EPIPE").

    use core::time::Duration;

    use super::*;
    use crate::wait::Monotonic;

    fn raw_write(end: &ChildEnd, bytes: &[u8]) {
        // The child's end, a blocking socket.
        let put = blaze_sys::posix::io::write(Fd::new(end.0.as_raw_fd()), bytes);
        assert_eq!(put, Ok(bytes.len()), "the test's write went whole");
    }

    /// A buffer size refused is [`ChannelOp::Buffers`]'s error naming the errno, not a smaller
    /// size tried or the refusal ignored: planted with a pipe, which takes no `SO_SNDBUF`
    /// (`ENOTSOCK`). Fails with `set_socket_buf`'s `rc != 0` arm removed.
    #[test]
    fn a_refused_buffer_size_is_named() {
        let (read, write) = blaze_sys::posix::io::pipe().expect("a pipe");
        assert_eq!(
            set_socket_buf(read.fd().raw()),
            Err(ChannelError::Os { op: ChannelOp::Buffers, os: i32::from(Errno::NotSock.raw()) })
        );
        drop(write);
        pair().expect("a socket pair takes its buffer size");
    }

    /// Prints "channel: split frame joined, deadline kept the half, torn named, hangup named".
    /// A reader that returned a short message at the peer's close, or dropped the half message
    /// at a deadline, fails it.
    #[test]
    fn messages_come_whole_or_are_named() {
        let clock = Monotonic::new();
        let soon = || Deadline::after(clock.now(), Duration::from_millis(50));
        let (mut parent, child) = pair().expect("a pair");
        let alloc = blaze_own::testing::heap().alloc();
        let mut inbox = blaze_own::Vec::new_in(alloc);
        raw_write(&child, b"\0\0\0\x03a");
        assert_eq!(parent.recv_message(&mut inbox, 16, soon(), &clock).expect("a wait"), Message::Deadline);
        assert_eq!(&inbox[..], b"\0\0\0\x03a", "the half stays for the next call");
        raw_write(&child, b"bc\0\0\0\x09xy");
        assert_eq!(parent.recv_message(&mut inbox, 16, soon(), &clock).expect("a read"), Message::Whole { len: 7 });
        inbox.drain(..7);
        assert_eq!(&inbox[..], b"\0\0\0\x09xy");
        assert!(parent.send(b"\0\0\0\x02h", soon(), &clock).is_err(), "a part message is never sent");
        parent.send(b"\0\0\0\x02hi", soon(), &clock).expect("a whole message is sent");
        drop(child);
        assert_eq!(
            parent.recv_message(&mut inbox, 16, soon(), &clock),
            Err(ChannelError::Torn { have: 6, want: 13 })
        );
        assert_eq!(parent.send(b"\0\0\0\x00", soon(), &clock), Err(ChannelError::Hangup));
        let (mut parent, child) = pair().expect("a pair");
        raw_write(&child, b"\0\0\0\x40");
        assert_eq!(
            parent.recv_message(&mut blaze_own::Vec::new_in(alloc), 16, soon(), &clock),
            Err(ChannelError::TooLong { len: 64, most: 16 })
        );
        println!("channel: split frame joined, deadline kept the half, torn named, hangup named");
    }

    /// Verifies that sending a large multi-message payload (512 KiB) while the peer simultaneously
    /// writes back 256 KiB across a real Unix stream socket pair never deadlocks when driven with
    /// incremental `send_some` + `wait_ready` + `recv_message`, even with both ends shrunk to
    /// macOS's 8 KiB default `AF_UNIX` buffer.
    #[test]
    fn large_bidirectional_payloads_never_deadlock() {
        let clock = Monotonic::new();
        let (mut parent, child_end) = pair().expect("a pair");
        let mut child = Channel::from_end(DeadlineFd::new(child_end.into_fd(), "child").expect("child fd"));
        // Shrink both ends to 8 KiB to prove the protocol itself is deadlock-free even on an
        // 8 KiB kernel buffer (far smaller than the 512 KiB / 256 KiB messages exchanged).
        let tiny: c_int = 8192;
        for fd in [parent.as_fd().as_raw_fd(), child.as_fd().as_raw_fd()] {
            for opt in [SO_SNDBUF, SO_RCVBUF] {
                setsockopt_int(Fd::new(fd), SOL_SOCKET, opt, tiny).expect("an 8 KiB socket buffer");
            }
        }

        let frame = blaze_mem::Frame::with_reserve(1 << 21, blaze_mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // Build a 512 KiB parent->child batch of length-prefixed frames (8 x 64 KiB) and a
        // 256 KiB child->parent batch (4 x 64 KiB).
        let mut parent_out: blaze_own::AVec<'_, u8> = blaze_own::AVec::new_in(alloc);
        for idx in 0u8..8 {
            let body_len = 64u32 * 1024;
            parent_out.extend_from_slice(&body_len.to_be_bytes());
            parent_out.resize(parent_out.len() + body_len as usize, idx.wrapping_add(1));
        }
        let expected_parent_len = parent_out.len();
        assert_eq!(whole_messages(&parent_out), expected_parent_len);

        let mut child_out: blaze_own::AVec<'_, u8> = blaze_own::AVec::new_in(alloc);
        for idx in 0u8..4 {
            let body_len = 64u32 * 1024;
            child_out.extend_from_slice(&body_len.to_be_bytes());
            child_out.resize(child_out.len() + body_len as usize, idx.wrapping_add(0xA0));
        }
        let expected_child_len = child_out.len();

        let deadline = Deadline::after(clock.now(), Duration::from_secs(10));
        let mut parent_sent = 0usize;
        let mut child_sent = 0usize;
        let mut parent_inbox: blaze_own::AVec<'_, u8> = blaze_own::AVec::new_in(alloc);
        let mut child_inbox: blaze_own::AVec<'_, u8> = blaze_own::AVec::new_in(alloc);
        let mut parent_got: blaze_own::AVec<'_, u8> = blaze_own::AVec::with_capacity_in(expected_child_len, alloc);
        let mut child_got: blaze_own::AVec<'_, u8> = blaze_own::AVec::with_capacity_in(expected_parent_len, alloc);
        let mut saw_backpressure = false;

        while parent_sent < expected_parent_len
            || child_sent < expected_child_len
            || parent_got.len() < expected_child_len
            || child_got.len() < expected_parent_len
        {
            assert!(!deadline.passed(clock.now()), "timed out: ps={parent_sent} cs={child_sent} pg={} cg={}", parent_got.len(), child_got.len());
            if parent_sent < expected_parent_len {
                let rem = expected_parent_len - parent_sent;
                match parent.send_some(&parent_out[parent_sent..], Deadline::PASSED, &clock).expect("parent send_some") {
                    Write::Bytes(n) => {
                        if n < rem {
                            saw_backpressure = true;
                        }
                        parent_sent += n;
                    }
                    Write::Deadline => saw_backpressure = true,
                }
            }
            if child_sent < expected_child_len {
                let rem = expected_child_len - child_sent;
                match child.send_some(&child_out[child_sent..], Deadline::PASSED, &clock).expect("child send_some") {
                    Write::Bytes(n) => {
                        if n < rem {
                            saw_backpressure = true;
                        }
                        child_sent += n;
                    }
                    Write::Deadline => saw_backpressure = true,
                }
            }
            if parent_got.len() < expected_child_len {
                match parent.recv_message(&mut parent_inbox, 128 * 1024, Deadline::PASSED, &clock).expect("parent recv") {
                    Message::Whole { len } => {
                        parent_got.extend_from_slice(&parent_inbox[..len]);
                        parent_inbox.drain(..len);
                    }
                    Message::Deadline => {}
                    Message::Closed => panic!("unexpected close on parent"),
                }
            }
            if child_got.len() < expected_parent_len {
                match child.recv_message(&mut child_inbox, 128 * 1024, Deadline::PASSED, &clock).expect("child recv") {
                    Message::Whole { len } => {
                        child_got.extend_from_slice(&child_inbox[..len]);
                        child_inbox.drain(..len);
                    }
                    Message::Deadline => {}
                    Message::Closed => panic!("unexpected close on child"),
                }
            }
            if parent_sent < expected_parent_len || parent_got.len() < expected_child_len {
                let want_read = parent_got.len() < expected_child_len && parent_inbox.len() < PREFIX;
                let want_write = parent_sent < expected_parent_len;
                if want_read || want_write {
                    let ready = parent.wait_ready(want_read, want_write, deadline, &clock).expect("wait_ready");
                    assert!(ready.readable || ready.writable);
                }
            }
        }

        assert!(saw_backpressure, "8 KiB socket must exercise partial-write backpressure");
        assert_eq!(&child_got[..], &parent_out[..], "all 512 KiB arrived intact");
        assert_eq!(&parent_got[..], &child_out[..], "all 256 KiB received intact");
    }

    #[test]
    fn wake_pipe_coalesces_and_wakes_wait_ready_or_wake_immediately() {
        let clock = Monotonic::new();
        let (parent, _child) = pair().expect("pair");
        let wake = WakePipe::new().expect("wake pipe");

        // N concurrent notifies coalesce without blocking, and wake `wait_ready_or_wake`
        // immediately rather than waiting out the 500 ms poll deadline.
        for _ in 0..64 {
            wake.notify();
        }
        let t0 = clock.now();
        let (ready, woken) = parent
            .wait_ready_or_wake(true, false, Some(&wake), Deadline::after(t0, Duration::from_millis(500)), &clock)
            .expect("wait_ready_or_wake");
        let elapsed = clock.now().saturating_sub(t0);
        assert!(woken, "wait_ready_or_wake must report woken=true");
        assert!(!ready.readable, "peer wrote nothing");
        assert!(elapsed < Duration::from_millis(100), "wake pipe must wake immediately, took {elapsed:?}");

        // After draining, a new notify from another thread wakes a live `poll()` well before 500 ms.
        wake.clear_if_armed();
        let wake_ref = &wake;
        let t1 = clock.now();
        let (_ready2, woken2) = std::thread::scope(|s| {
            s.spawn(move || {
                std::thread::sleep(Duration::from_millis(5));
                wake_ref.notify();
            });
            parent
                .wait_ready_or_wake(true, false, Some(wake_ref), Deadline::after(t1, Duration::from_millis(500)), &clock)
                .expect("wait_ready_or_wake thread wake")
        });
        let elapsed2 = clock.now().saturating_sub(t1);
        assert!(woken2, "background thread notify must wake poll()");
        assert!(elapsed2 < Duration::from_millis(250), "background wake must beat 500 ms timeout, took {elapsed2:?}");
    }
}
