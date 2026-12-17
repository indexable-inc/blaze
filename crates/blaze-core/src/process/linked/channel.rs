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
use core::sync::atomic::{AtomicU8, Ordering};

use crate::wait::{Clock, Deadline, Waited};

/// The most bytes one read asks for.
const READ_MOST: usize = 64 << 10;

/// The kernel send/receive buffer size asked for each end of the Unix stream socket pair
/// (256 KiB): past macOS's tiny 8 KiB default `AF_UNIX` buffer while bounded. Asked once; a
/// refusal is [`ChannelOp::Buffers`]'s error, never a smaller size tried in its place. (Linux
/// takes it clamped to `net.core.wmem_max`/`rmem_max` without refusing; macOS refuses only
/// past `kern.ipc.maxsockbuf`, 8 MiB by default.)
const SOCKET_BUF: c_int = 256 << 10;

pub use crate::linked_types::{
    CHILD_FD, ChannelError, ChannelOp, ChannelReady, Message, PREFIX, PollReady, Read, Write, whole_messages,
};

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
/// write guarded by `state`. The coordinator calls [`WakePipe::clear_if_armed`] before `poll()`
/// and re-drains worker completion channels whenever `clear_if_armed` returned `true`.
pub struct WakePipe {
    read: OwnedFd,
    write: OwnedFd,
    state: AtomicU8,
}

impl WakePipe {
    const IDLE: u8 = 0;
    const ARMED: u8 = 1;
    const WRITE_FAILED: u8 = 2;

    /// Allocates a new non-blocking, close-on-exec wake pipe.
    pub fn new() -> Result<WakePipe, ChannelError> {
        let (read, write) = crate::raw::pipe().map_err(|error| io_os(ChannelOp::Pair, &error))?;
        crate::raw::retry_intr(|| blaze_sys::posix::io::set_nonblocking(Fd::new(read.as_raw_fd()), true))
            .map_err(|errno| sys(ChannelOp::Flags, errno))?;
        crate::raw::retry_intr(|| blaze_sys::posix::io::set_nonblocking(Fd::new(write.as_raw_fd()), true))
            .map_err(|errno| sys(ChannelOp::Flags, errno))?;
        Ok(WakePipe { read, write, state: AtomicU8::new(Self::IDLE) })
    }

    /// Signals the waiting coordinator thread. Coalesces N concurrent calls into at most one
    /// 1-byte non-blocking pipe write while armed.
    #[inline]
    pub fn notify(&self) {
        if self.state.swap(Self::ARMED, Ordering::SeqCst) != Self::ARMED {
            let byte = [1u8; 1];
            loop {
                match blaze_sys::posix::io::write(Fd::new(self.write.as_raw_fd()), &byte) {
                    Ok(1) | Err(Errno::Again) => break,
                    Err(Errno::Intr) => continue,
                    Ok(_) | Err(_) => {
                        // No byte to consume. Preserve coalesced completions for the
                        // coordinator and let the next notifier attempt a fresh write.
                        self.state.swap(Self::WRITE_FAILED, Ordering::SeqCst);
                        break;
                    }
                }
            }
        }
    }

    /// Consume the single wake byte before disarming. If the writer has only set the bit,
    /// leave it armed so the pending write wakes poll and can still be consumed.
    #[inline]
    pub fn clear_if_armed(&self) -> bool {
        let state = self.state.load(Ordering::Acquire);
        if state == Self::IDLE {
            return false;
        }
        if state == Self::WRITE_FAILED {
            // A concurrent notifier may already have taken responsibility for the byte.
            return self.state.compare_exchange(
                Self::WRITE_FAILED, Self::IDLE, Ordering::SeqCst, Ordering::SeqCst,
            ).is_ok();
        }
        let mut buf = [0u8; 1];
        loop {
            match blaze_sys::posix::io::read(Fd::new(self.read.as_raw_fd()), &mut buf) {
                Ok(0) => return false,
                Ok(_) => break,
                Err(Errno::Intr) => continue,
                Err(_) => return false,
            }
        }
        // Acquire every coalesced notification, including those between the initial
        // load and this exchange. Later notifiers see IDLE and write a fresh byte.
        self.state.swap(Self::IDLE, Ordering::SeqCst) != Self::IDLE
    }
}

/// The parent's end of a channel.
pub struct Channel {
    end: DeadlineFd,
}

/// A connected pair: the parent's [`Channel`] and the [`ChildEnd`] to give as [`CHILD_FD`].
#[expect(unsafe_code, reason = "adopt both socketpair descriptors exactly once")]
pub fn pair() -> Result<(Channel, ChildEnd), ChannelError> {
    #[cfg(target_os = "linux")]
    let kind = SOCK_STREAM | blaze_sys::posix::net::SOCK_CLOEXEC;
    #[cfg(not(target_os = "linux"))]
    let kind = SOCK_STREAM;
    let [parent, child] = crate::raw::retry_intr(|| blaze_sys::posix::net::socketpair(AF_UNIX, kind, 0))
        .map_err(|errno| sys(ChannelOp::Pair, errno))?;
    // SAFETY: the call made both; each is owned once from here.
    let parent = unsafe { OwnedFd::from_raw_fd(parent.raw()) };
    // SAFETY: as above.
    let child = unsafe { OwnedFd::from_raw_fd(child.raw()) };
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

enum ChannelPoll {
    Ready(PollEvents),
    Interrupt,
    Deadline,
}

// Command teardown waits for pins. Release ours before calling the caller's
// clock (which can itself drop the command), keeping a close-on-exec copy
// through poll so teardown still wakes us with POLLHUP.
fn interrupt_reader(pin: Option<crate::interrupt::WakeFdGuard>) -> Result<Option<OwnedFd>, ChannelError> {
    pin.map(|guard| super::copy_past(guard.as_fd(), 3))
        .transpose()
        .map_err(|error| io_os(ChannelOp::Wait, &error))
}

impl DeadlineFd {
    /// `fd` made non-blocking (and close-on-exec), read by deadline from here on; `what` names
    /// its waits.
    pub fn new(fd: OwnedFd, what: &'static str) -> io::Result<DeadlineFd> {
        crate::raw::retry_intr(|| blaze_sys::posix::io::set_nonblocking(Fd::new(fd.as_raw_fd()), true))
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

    fn poll_events(&self, events: PollEvents, interrupt_fd: Option<c_int>, deadline: Deadline, clock: &impl Clock) -> Result<ChannelPoll, ChannelError> {
        let mut poll = [
            PollFd::new(Fd::new(self.fd.as_raw_fd()), events),
            PollFd::new(Fd::new(interrupt_fd.unwrap_or(-1)), PollEvents::IN),
        ];
        let count = if interrupt_fd.is_some() { 2 } else { 1 };
        let active = poll.get_mut(..count).ok_or_else(|| sys(ChannelOp::Wait, Errno::Overflow))?;
        match crate::wait::readable(self.what, active, deadline.finite(), clock) {
            Ok(Waited::Ready(_)) => {
                let [channel, _] = poll;
                let found = channel.found();
                if found == PollEvents::NONE {
                    Ok(ChannelPoll::Interrupt)
                } else {
                    Ok(ChannelPoll::Ready(found))
                }
            }
            Ok(Waited::Deadline) => Ok(ChannelPoll::Deadline),
            Err(error) => Err(ChannelError::Os {
                op: ChannelOp::Wait,
                os: error.io_error().and_then(io::Error::raw_os_error).unwrap_or(0),
            }),
        }
    }

    fn ready(&self, events: PollEvents, deadline: Deadline, clock: &impl Clock) -> Result<bool, ChannelError> {
        Ok(self.wait_events(events, deadline, clock)?.is_some())
    }

    fn wait_events(&self, events: PollEvents, deadline: Deadline, clock: &impl Clock) -> Result<Option<PollEvents>, ChannelError> {
        let token = crate::interrupt::CancelToken::active();
        let interrupt = interrupt_reader(token.pin_wake_fd())?;
        wait_channel(deadline, clock, || token.is_cancelled(), |until| {
            self.poll_events(events, interrupt.as_ref().map(|fd| fd.as_raw_fd()), until, clock)
        })
    }
}

fn wait_channel(
    deadline: Deadline,
    clock: &impl Clock,
    cancelled: impl Fn() -> bool,
    mut poll: impl FnMut(Deadline) -> Result<ChannelPoll, ChannelError>,
) -> Result<Option<PollEvents>, ChannelError> {
    let mut confirming = false;
    let mut polled = false;
    loop {
        if cancelled() {
            return Err(sys(ChannelOp::Wait, Errno::Canceled));
        }
        if polled && deadline.passed(clock.now()) {
            return Ok(None);
        }
        // Only the foreground owner can take SIGTERM or SIGWINCH. Peek without
        // draining the pipe so a pending request returns control to that owner
        // immediately. Resume the original wait only if the wake has gone away.
        let until = if confirming { Deadline::PASSED } else { deadline };
        polled = true;
        match poll(until)? {
            ChannelPoll::Ready(events) => return Ok(Some(events)),
            ChannelPoll::Interrupt if confirming => {
                if cancelled() {
                    return Err(sys(ChannelOp::Wait, Errno::Canceled));
                }
                return Ok(None);
            }
            ChannelPoll::Interrupt => confirming = true,
            ChannelPoll::Deadline if confirming => confirming = false,
            ChannelPoll::Deadline => return Ok(None),
        }
    }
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
            let want = if let [a, b, c, d, ..] = into.as_slice() {
                let len = u32::from_be_bytes([*a, *b, *c, *d]);
                if len > most {
                    return Err(ChannelError::TooLong { len, most });
                }
                let body = usize::try_from(len).map_err(|_| sys(ChannelOp::Read, Errno::Overflow))?;
                body.checked_add(PREFIX).ok_or_else(|| sys(ChannelOp::Read, Errno::Overflow))?
            } else {
                PREFIX
            };
            if into.len() >= want && into.len() >= PREFIX {
                return Ok(Message::Whole { len: want });
            }
            // What the message still lacks, at least: a read takes what is there, up to
            // READ_MOST, so the next messages come in the same call.
            let ask = want.saturating_mul(4).min(READ_MOST);
            into.try_reserve(ask).map_err(|_| sys(ChannelOp::Read, Errno::NoMem))?;
            let at = into.len();
            // read_some takes initialized bytes. Keep only the bytes read, including
            // when the call returns a deadline, EOF or an error, or the clock unwinds.
            let mut pending = blaze_own::LinearGuard::new(&mut *into, |buf| buf.truncate(at));
            pending.resize(at + ask, 0);
            let room = pending.as_mut_slice().get_mut(at..).ok_or_else(|| sys(ChannelOp::Read, Errno::Overflow))?;
            let read = self.end.read_some(room, deadline, clock);
            let filled = match &read {
                Ok(Read::Bytes(n)) => *n,
                Ok(Read::Deadline | Read::Closed) | Err(_) => 0,
            };
            blaze_own::LinearGuard::dismiss(pending).truncate(at + filled);
            match read? {
                Read::Bytes(_) => {}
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
        while sent < bytes.len() {
            let rest = bytes.get(sent..).ok_or_else(|| sys(ChannelOp::Write, Errno::Overflow))?;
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
                // On macOS XNU (`uipc_send`), a `socketpair(AF_UNIX, SOCK_STREAM)` whose peer exits
                // can clear `SS_ISCONNECTED` and return `ENOTCONN` in addition to `EPIPE`/`ECONNRESET`.
                Err(Errno::Pipe | Errno::ConnReset | Errno::NotConn) => return Err(ChannelError::Hangup),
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
    /// (`want_write`). Hangup or error marks both requested directions
    /// ready so the caller observes the close on its next read/write.
    pub fn wait_ready(
        &self,
        want_read: bool,
        want_write: bool,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<ChannelReady, ChannelError> {
        let events = match (want_read, want_write) {
            (true, true) => PollEvents::IN | PollEvents::OUT,
            (true, false) => PollEvents::IN,
            (false, true) => PollEvents::OUT,
            (false, false) => return Ok(ChannelReady::default()),
        };
        let Some(rev) = self.end.wait_events(events, deadline, clock)? else {
            return Ok(ChannelReady::default());
        };
        Ok(channel_ready(rev, want_read, want_write))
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
        let interrupt = interrupt_reader(crate::interrupt::pin_active_wake_fd())?;
        let interrupt_fd = interrupt.as_ref().map(|fd| fd.as_raw_fd());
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
        let overflow = || sys(ChannelOp::Wait, Errno::Overflow);
        let mut add = |fd, mask| -> Result<usize, ChannelError> {
            let idx = count;
            *poll.get_mut(idx).ok_or_else(overflow)? = PollFd::new(fd, mask);
            count += 1;
            Ok(idx)
        };
        let ch_idx = if events != PollEvents::NONE {
            Some(add(Fd::new(self.end.fd.as_raw_fd()), events)?)
        } else {
            None
        };
        let wake_idx = wake.map(|w| add(Fd::new(w.read.as_raw_fd()), PollEvents::IN)).transpose()?;
        let extra_idx = extra_read.map(|fd| add(fd, PollEvents::IN)).transpose()?;
        let interrupt_idx = interrupt_fd.map(|fd| add(Fd::new(fd), PollEvents::IN)).transpose()?;
        let active = poll.get_mut(..count).ok_or_else(overflow)?;
        // wakes: the kernel, when the peer writes/reads/closes, a worker rings `wake`, `extra_read`
        // receives child PTY output, a stop signal rings the command interrupt self-pipe, or `deadline` passes.
        match crate::wait::readable(self.end.what, active, deadline.finite(), clock) {
            Ok(Waited::Ready(_)) => {
                let hup_mask = (PollEvents::HUP | PollEvents::ERR | PollEvents::NVAL).bits();
                let found = |idx: Option<usize>| match idx {
                    Some(i) => active.get(i).map(|fd| fd.found()).ok_or_else(overflow),
                    None => Ok(PollEvents::NONE),
                };
                let channel = channel_ready(found(ch_idx)?, want_read, want_write);
                let worker_woken = found(wake_idx)?.contains(PollEvents::IN);
                let interrupt_woken = found(interrupt_idx)?.contains(PollEvents::IN);
                let rev = found(extra_idx)?;
                let extra_readable = rev.contains(PollEvents::IN) || (rev.bits() & hup_mask != 0);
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
        while sent < bytes.len() {
            let rest = bytes.get(sent..).ok_or_else(|| sys(ChannelOp::Write, Errno::Overflow))?;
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

fn channel_ready(rev: PollEvents, want_read: bool, want_write: bool) -> ChannelReady {
    let hup = rev.bits() & (PollEvents::HUP | PollEvents::ERR | PollEvents::NVAL).bits() != 0;
    ChannelReady {
        readable: want_read && (rev.contains(PollEvents::IN) || hup),
        writable: want_write && (rev.contains(PollEvents::OUT) || hup),
    }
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

    use blaze_own::{Alloc, DropWith, LinearGuard, cap};

    use super::{
        Channel, ChannelError, ChannelOp, ChannelPoll, ChildEnd, Clock, Deadline,
        DeadlineFd, Errno, Fd, Message, Ordering, PREFIX, PollEvents, READ_MOST, SOL_SOCKET,
        SO_RCVBUF, SO_SNDBUF, WakePipe, Write, c_int, pair, set_socket_buf, setsockopt_int,
        sys, wait_channel, whole_messages,
    };
    use std::os::fd::AsRawFd as _;
    use crate::wait::Monotonic;

    #[test]
    fn interrupt_only_wake_rechecks_cancellation_and_the_original_deadline() {
        use core::cell::Cell;
        struct Time(Cell<Duration>);
        impl Clock for Time {
            fn now(&self) -> Duration {
                self.0.get()
            }
        }
        let clock = Time(Cell::new(Duration::ZERO));
        let end = Deadline::at(Duration::from_millis(3));
        let mut calls = 0;
        let ready = crate::ok(wait_channel(end, &clock, || false, |until| {
            calls += 1;
            if calls == 1 {
                assert_eq!(until, end);
                Ok(ChannelPoll::Interrupt)
            } else if calls == 2 {
                assert_eq!(until, Deadline::PASSED);
                Ok(ChannelPoll::Deadline)
            } else {
                assert_eq!(until, end);
                Ok(ChannelPoll::Ready(PollEvents::IN))
            }
        }));
        assert!(ready == Some(PollEvents::IN));
        assert_eq!(calls, 3);

        let mut calls = 0;
        let signalled = wait_channel(end, &clock, || false, |until| {
            calls += 1;
            assert!(calls <= 2);
            assert_eq!(until, if calls == 1 { end } else { Deadline::PASSED });
            Ok(ChannelPoll::Interrupt)
        });
        assert!(signalled == Ok(None));
        assert_eq!(calls, 2);

        let cancelled = Cell::new(false);
        let stopped = wait_channel(end, &clock, || cancelled.get(), |_| {
            assert!(!cancelled.replace(true));
            Ok(ChannelPoll::Interrupt)
        });
        assert!(stopped == Err(sys(ChannelOp::Wait, Errno::Canceled)));

        let expired = wait_channel(end, &clock, || false, |_| {
            assert_eq!(clock.0.replace(end.get()), Duration::ZERO);
            Ok(ChannelPoll::Interrupt)
        });
        assert!(expired == Ok(None));
    }

    fn raw_write(end: &ChildEnd, bytes: &[u8]) {
        // The child's end, a blocking socket.
        let put = crate::raw::retry_intr(|| blaze_sys::posix::io::write(Fd::new(end.0.as_raw_fd()), bytes));
        assert_eq!(put, Ok(bytes.len()), "the test's write went whole");
    }

    /// A buffer size refused is [`ChannelOp::Buffers`]'s error naming the errno, not a smaller
    /// size tried or the refusal ignored: planted with a pipe, which takes no `SO_SNDBUF`
    /// (`ENOTSOCK`). Fails with `set_socket_buf`'s `rc != 0` arm removed.
    #[test]
    fn a_refused_buffer_size_is_named() {
        let (read, write) = crate::ok(crate::raw::pipe());
        assert_eq!(
            set_socket_buf(read.as_raw_fd()),
            Err(ChannelError::Os { op: ChannelOp::Buffers, os: i32::from(Errno::NotSock.raw()) })
        );
        drop(write);
        crate::ok(pair());
    }

    /// Prints "channel: split frame joined, deadline kept the half, torn named, hangup named".
    /// A reader that returned a short message at the peer's close, or dropped the half message
    /// at a deadline, fails it.
    #[test]
    fn messages_come_whole_or_are_named() {
        let clock = Monotonic::new();
        let soon = || Deadline::after(clock.now(), Duration::from_millis(50));
        let (mut parent, child) = crate::ok(pair());
        let alloc = blaze_own::testing::heap().alloc();
        let mut inbox = blaze_own::Vec::new_in(alloc);
        raw_write(&child, b"\0\0\0\x03a");
        assert_eq!(crate::ok(parent.recv_message(&mut inbox, 16, soon(), &clock)), Message::Deadline);
        assert_eq!(&inbox[..], b"\0\0\0\x03a", "the half stays for the next call");
        raw_write(&child, b"bc\0\0\0\x09xy");
        assert_eq!(crate::ok(parent.recv_message(&mut inbox, 16, soon(), &clock)), Message::Whole { len: 7 });
        inbox.drain(..7);
        assert_eq!(&inbox[..], b"\0\0\0\x09xy");
        assert!(parent.send(b"\0\0\0\x02h", soon(), &clock).is_err(), "a part message is never sent");
        crate::ok(parent.send(b"\0\0\0\x02hi", soon(), &clock));
        drop(child);
        assert_eq!(
            parent.recv_message(&mut inbox, 16, soon(), &clock),
            Err(ChannelError::Torn { have: 6, want: 13 })
        );
        assert_eq!(parent.send(b"\0\0\0\x00", soon(), &clock), Err(ChannelError::Hangup));
        let (mut parent, child) = crate::ok(pair());
        raw_write(&child, b"\0\0\0\x40");
        assert_eq!(
            parent.recv_message(&mut blaze_own::Vec::new_in(alloc), 16, soon(), &clock),
            Err(ChannelError::TooLong { len: 64, most: 16 })
        );
        println!("channel: split frame joined, deadline kept the half, torn named, hangup named");
    }

    const BATCH_BODY: usize = 64 * 1024;
    const BATCH_MESSAGE: usize = PREFIX + BATCH_BODY;

    fn message_batch<'a>(count: u8, first: u8) -> LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + 'a>
    using alloc: Alloc<'a>
    {
        let capacity = usize::from(count) * BATCH_MESSAGE;
        let mut bytes = LinearGuard::new(cap::Vec::<u8>::with_capacity(capacity), move |v| v.drop_with(alloc));
        let prefix = crate::ok(u32::try_from(BATCH_BODY)).to_be_bytes();
        for idx in 0..count {
            bytes.extend_from_slice(&prefix);
            let end = bytes.len() + BATCH_BODY;
            bytes.resize(end, idx.wrapping_add(first));
        }
        bytes
    }

    /// Verifies that sending a large multi-message payload (512 KiB) while the peer simultaneously
    /// writes back 256 KiB across a real Unix stream socket pair never deadlocks when driven with
    /// incremental `send_some` + `wait_ready` + `recv_message`, even with both ends shrunk to
    /// macOS's 8 KiB default `AF_UNIX` buffer.
    #[test]
    fn large_bidirectional_payloads_never_deadlock() {
        let clock = Monotonic::new();
        let (mut parent, child_end) = crate::ok(pair());
        let mut child = Channel::from_end(crate::ok(DeadlineFd::new(child_end.into_fd(), "child")));
        // Shrink both ends to 8 KiB to prove the protocol itself is deadlock-free even on an
        // 8 KiB kernel buffer (far smaller than the 512 KiB / 256 KiB messages exchanged).
        let tiny: c_int = 8192;
        for fd in [parent.as_fd().as_raw_fd(), child.as_fd().as_raw_fd()] {
            for opt in [SO_SNDBUF, SO_RCVBUF] {
                crate::ok(setsockopt_int(Fd::new(fd), SOL_SOCKET, opt, tiny));
            }
        }

        let frame = crate::ok(blaze_mem::Frame::with_reserve(1 << 21, blaze_mem::Tag::Other));
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // Build a 512 KiB parent->child batch of length-prefixed frames (8 x 64 KiB) and a
        // 256 KiB child->parent batch (4 x 64 KiB).
        let parent_out = with alloc = alloc { message_batch(8, 1) };
        let expected_parent_len = parent_out.len();
        assert_eq!(whole_messages(&parent_out), expected_parent_len);

        let child_out = with alloc = alloc { message_batch(4, 0xA0) };
        let expected_child_len = child_out.len();

        let deadline = Deadline::after(clock.now(), Duration::from_secs(10));
        let mut parent_sent = 0usize;
        let mut child_sent = 0usize;
        // recv_message can reserve a full read while one message lacks just its last byte.
        // Size both inboxes once so interleaved growth cannot exhaust the 2 MiB frame.
        let mut parent_inbox = blaze_own::Vec::with_capacity_in(BATCH_MESSAGE + READ_MOST, alloc);
        let mut child_inbox = blaze_own::Vec::with_capacity_in(BATCH_MESSAGE + READ_MOST, alloc);
        let received = |len| with alloc = alloc {
            LinearGuard::new(cap::Vec::<u8>::with_capacity(len), move |v| v.drop_with(alloc))
        };
        let mut parent_got = received(expected_child_len);
        let mut child_got = received(expected_parent_len);
        let mut saw_backpressure = false;

        while parent_sent < expected_parent_len
            || child_sent < expected_child_len
            || parent_got.len() < expected_child_len
            || child_got.len() < expected_parent_len
        {
            assert!(!deadline.passed(clock.now()), "timed out: ps={parent_sent} cs={child_sent} pg={} cg={}", parent_got.len(), child_got.len());
            if parent_sent < expected_parent_len {
                let rem = expected_parent_len - parent_sent;
                match crate::ok(parent.send_some(&parent_out[parent_sent..], Deadline::PASSED, &clock)) {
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
                match crate::ok(child.send_some(&child_out[child_sent..], Deadline::PASSED, &clock)) {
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
                match crate::ok(parent.recv_message(&mut parent_inbox, 128 * 1024, Deadline::PASSED, &clock)) {
                    Message::Whole { len } => {
                        with alloc = alloc { parent_got.extend_from_slice(&parent_inbox[..len]) };
                        parent_inbox.drain(..len);
                    }
                    Message::Deadline => {}
                    Message::Closed => panic!("unexpected close on parent"),
                }
            }
            if child_got.len() < expected_parent_len {
                match crate::ok(child.recv_message(&mut child_inbox, 128 * 1024, Deadline::PASSED, &clock)) {
                    Message::Whole { len } => {
                        with alloc = alloc { child_got.extend_from_slice(&child_inbox[..len]) };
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
                    let ready = crate::ok(parent.wait_ready(want_read, want_write, deadline, &clock));
                    assert!(ready.readable || ready.writable);
                }
            }
        }

        assert!(saw_backpressure, "8 KiB socket must exercise partial-write backpressure");
        assert_eq!(&child_got[..], &parent_out[..], "all 512 KiB arrived intact");
        assert_eq!(&parent_got[..], &child_out[..], "all 256 KiB received intact");
    }

    #[test]
    fn clearing_during_notify_cannot_strand_a_wake_byte() {
        let wake = crate::ok(WakePipe::new());
        assert_eq!(wake.state.swap(WakePipe::ARMED, Ordering::SeqCst), WakePipe::IDLE);
        assert!(!wake.clear_if_armed());
        let fd = Fd::new(wake.write.as_raw_fd());
        assert_eq!(crate::raw::retry_intr(|| blaze_sys::posix::io::write(fd, &[1])), Ok(1));
        assert!(wake.clear_if_armed());
        assert!(!wake.clear_if_armed());
    }

    #[test]
    fn failed_write_allows_a_clear_or_a_fresh_notification() {
        let wake = crate::ok(WakePipe::new());
        wake.state.store(WakePipe::WRITE_FAILED, Ordering::SeqCst);
        assert!(wake.clear_if_armed());
        assert!(!wake.clear_if_armed());
        wake.state.store(WakePipe::WRITE_FAILED, Ordering::SeqCst);
        wake.notify();
        assert_eq!(wake.state.load(Ordering::Acquire), WakePipe::ARMED);
        assert!(wake.clear_if_armed());
        assert!(!wake.clear_if_armed());
    }

    #[test]
    fn wake_pipe_coalesces_and_wakes_wait_ready_or_wake_immediately() {
        let clock = Monotonic::new();
        let (parent, _child) = crate::ok(pair());
        let wake = crate::ok(WakePipe::new());

        // N concurrent notifies coalesce without blocking, and wake `wait_ready_or_wake`
        // immediately rather than waiting out the 500 ms poll deadline.
        for _ in 0..64 {
            wake.notify();
        }
        let t0 = clock.now();
        let (ready, woken) = crate::ok(parent.wait_ready_or_wake(
            true, false, Some(&wake), Deadline::after(t0, Duration::from_millis(500)), &clock,
        ));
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
            crate::ok(parent.wait_ready_or_wake(
                true, false, Some(wake_ref), Deadline::after(t1, Duration::from_millis(500)), &clock,
            ))
        });
        let elapsed2 = clock.now().saturating_sub(t1);
        assert!(woken2, "background thread notify must wake poll()");
        assert!(elapsed2 < Duration::from_millis(250), "background wake must beat 500 ms timeout, took {elapsed2:?}");
    }
}
