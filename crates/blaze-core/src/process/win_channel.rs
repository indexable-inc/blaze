//! Windows ARM64 served children. Two anonymous byte pipes carry the usual
//! four-byte big-endian frames. Each pipe has a single reader and writer.
//! Handle inheritance is limited to the intended child at CreateProcessW.

use core::alloc::Allocator;
use core::sync::atomic::{AtomicBool, Ordering};
use core::time::Duration;
use std::ffi::OsString;

use blaze_sys::windows::{
    Handle, OwnedHandle, WinError,
    console::{StdStream, std_handle},
    foundation::{
        ERROR_BROKEN_PIPE, ERROR_HANDLE_EOF, ERROR_INVALID_PARAMETER, ERROR_NOT_ENOUGH_MEMORY, ERROR_NO_DATA,
        duplicate_handle, handle_inheritable, set_handle_inherit,
    },
    fs::write_file_sync,
    io::{create_pipe_pair, is_pipe, nonblocking_pipe_writer, peek_pipe_available},
};

use crate::{
    linked_types::{ChannelError, ChannelOp, ChannelReady, Message, PREFIX, PollReady, Read, WakePipe, Write, whole_messages},
    wait::{self, Clock, Deadline},
    win_linked::DeadlinePipe,
};

/// Reserved by the Windows served spawn. Remove it before starting guest code.
pub const WINDOWS_CHANNEL_VAR: &str = "BLAZE_LAUNCH_WINDOWS_CHANNEL";
const CHUNK: usize = 64 << 10;
const POLL: Duration = Duration::from_millis(1);

/// One end of the channel. Writes use PIPE_NOWAIT, reads use a sole-reader
/// PeekNamedPipe probe. Neither direction uses overlapped IO on anonymous pipes.
pub struct Channel {
    reader: DeadlinePipe,
    writer: OwnedHandle,
}

pub(crate) fn pair(size: u32) -> Result<(Channel, [OwnedHandle; 2], OsString), WinError> {
    let (parent_read, child_write) = create_pipe_pair(size, false, true)?;
    let (child_read, parent_write) = create_pipe_pair(size, true, false)?;
    nonblocking_pipe_writer(parent_write.handle())?;
    nonblocking_pipe_writer(child_write.handle())?;
    let token = format!("v1:{}:{}", child_read.handle().raw().addr(), child_write.handle().raw().addr());
    let parent = Channel { reader: DeadlinePipe::new(parent_read, "served child"), writer: parent_write };
    Ok((parent, [child_read, child_write], token.into()))
}

fn os(op: ChannelOp, why: WinError) -> ChannelError {
    ChannelError::Os { op, os: why.code() as i32 }
}

fn invalid() -> ChannelError {
    os(ChannelOp::Flags, WinError(ERROR_INVALID_PARAMETER))
}

fn decode(text: &str) -> Result<Handle, ChannelError> {
    if text.starts_with('0') || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(invalid());
    }
    let raw = text.parse::<usize>().map_err(|_| invalid())?;
    // Reject pseudo-handles and alternate spellings using the reserved low bits.
    if raw > isize::MAX as usize || raw & 3 != 0 {
        return Err(invalid());
    }
    Ok(Handle::from_raw(core::ptr::without_provenance_mut(raw)))
}

fn pause(deadline: Deadline, clock: &impl Clock) -> Result<(), ChannelError> {
    let next = Deadline::after(clock.now(), POLL).min(deadline);
    wait::sleep_until("served channel", next, clock).map_err(|why| ChannelError::Os {
        op: ChannelOp::Wait,
        os: why.io_error().and_then(std::io::Error::raw_os_error).unwrap_or(0),
    })
}

impl Channel {
    /// Called by the single-use child before starting any other threads. The
    /// token is untrusted. Never take ownership of an arbitrary raw handle.
    /// Keep the inherited originals non-inheritable until process exit, and
    /// use only fresh OS-owned duplicates for channel operations.
    pub fn from_inherited(token: &str) -> Result<Self, ChannelError> {
        static CLAIMED: AtomicBool = AtomicBool::new(false);
        let flags = |why| os(ChannelOp::Flags, why);
        let (r, w) = token.strip_prefix("v1:").and_then(|v| v.split_once(':')).ok_or_else(invalid)?;
        let read = decode(r)?;
        let write = decode(w)?;
        if read == write {
            return Err(invalid());
        }
        for which in [StdStream::Input, StdStream::Output, StdStream::Error] {
            let stream = std_handle(which).map_err(flags)?;
            if stream == Some(read) || stream == Some(write) {
                return Err(invalid());
            }
        }
        for handle in [read, write] {
            if !handle_inheritable(handle).map_err(flags)? || !is_pipe(handle) {
                return Err(invalid());
            }
        }
        // A child has exactly one private channel. Even concurrent attempts
        // must never expose two readers that can race between peek and read.
        // No other state is published. A failed claim stays closed.
        if CLAIMED.swap(true, Ordering::Relaxed) {
            return Err(invalid());
        }
        let reader = duplicate_handle(read, false).map_err(flags)?;
        let writer = duplicate_handle(write, false).map_err(flags)?;
        // The read probe and write-mode change also verify pipe direction.
        peek_pipe_available(reader.handle()).map_err(flags)?;
        nonblocking_pipe_writer(writer.handle()).map_err(flags)?;
        set_handle_inherit(read, false).map_err(flags)?;
        set_handle_inherit(write, false).map_err(flags)?;
        Ok(Self { reader: DeadlinePipe::new(reader, "serving parent"), writer })
    }

    /// Append to the caller's inbox. The returned length includes the prefix.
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
                PREFIX + len as usize
            } else {
                PREFIX
            };
            let at = into.len();
            if at >= want {
                return Ok(Message::Whole { len: want });
            }
            // Read only what the current frame lacks. Never allocate a body
            // until the prefix has been checked against the caller's bound.
            let ask = (want - at).min(CHUNK);
            into.try_reserve(ask).map_err(|_| os(ChannelOp::Read, WinError(ERROR_NOT_ENOUGH_MEMORY)))?;
            // Do not leave initialized padding in the inbox if the clock unwinds.
            let mut pending = blaze_own::LinearGuard::new(&mut *into, |buf| buf.truncate(at));
            pending.resize(at + ask, 0);
            let result = self.reader.read_some(&mut pending.as_mut_slice()[at..], deadline, clock);
            let added = match &result {
                Ok(Read::Bytes(n)) => *n,
                Ok(Read::Deadline | Read::Closed) | Err(_) => 0,
            };
            blaze_own::LinearGuard::dismiss(pending).truncate(at + added);
            match result? {
                Read::Bytes(_) => {}
                Read::Deadline => return Ok(Message::Deadline),
                Read::Closed if at == 0 => return Ok(Message::Closed),
                Read::Closed => return Err(ChannelError::Torn { have: at, want }),
            }
        }
    }

    /// Try immediately even at a passed deadline. A nonblocking byte-pipe
    /// write returns the count actually accepted, possibly zero.
    pub fn send_some(&mut self, bytes: &[u8], deadline: Deadline, clock: &impl Clock) -> Result<Write, ChannelError> {
        if bytes.is_empty() {
            return Ok(Write::Bytes(0));
        }
        loop {
            match write_file_sync(self.writer.handle(), &bytes[..bytes.len().min(CHUNK)]) {
                Ok(0) if deadline.passed(clock.now()) => return Ok(Write::Deadline),
                Ok(0) => pause(deadline, clock)?,
                Ok(n) => return Ok(Write::Bytes(n)),
                Err(why) if matches!(why.code(), ERROR_BROKEN_PIPE | ERROR_HANDLE_EOF | ERROR_NO_DATA) => {
                    return Err(ChannelError::Hangup);
                }
                Err(why) => return Err(os(ChannelOp::Write, why)),
            }
        }
    }

    /// Validate the complete frame sequence before writing any of it.
    pub fn send(&mut self, bytes: &[u8], deadline: Deadline, clock: &impl Clock) -> Result<(), ChannelError> {
        let at = whole_messages(bytes);
        if at != bytes.len() {
            return Err(ChannelError::NotWhole { at, of: bytes.len() });
        }
        let mut sent = 0;
        while sent < bytes.len() {
            match self.send_some(&bytes[sent..], deadline, clock)? {
                Write::Bytes(n) => sent += n,
                Write::Deadline => return Err(ChannelError::WriteDeadline { sent, of: bytes.len() }),
            }
        }
        Ok(())
    }

    /// Anonymous pipes have no writable wait event. A bounded retry tick
    /// advises the caller to try send_some again. A read or closure wins.
    pub fn wait_ready_or_wake_fd(
        &mut self,
        want_read: bool,
        want_write: bool,
        wake: Option<&WakePipe>,
        extra_read: Option<blaze_sys::Fd>,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<PollReady, ChannelError> {
        if wake.is_some() || extra_read.is_some() {
            return Err(ChannelError::Unsupported {
                op: ChannelOp::Wait,
                what: "Windows served channels do not support Unix wake or PTY descriptors",
            });
        }
        let mut retried = false;
        loop {
            let readable = want_read && self.reader.ready()?;
            let expired = deadline.passed(clock.now());
            let writable = want_write && retried && !expired;
            if readable || writable || expired {
                return Ok(PollReady { channel: ChannelReady { readable, writable }, woken: false, extra_readable: false });
            }
            pause(deadline, clock)?;
            retried = true;
        }
    }
}
