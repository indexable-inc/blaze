//! BLZD v3. The little-endian u32 body length includes the tag. Strings and
//! lists have u32 lengths, raw stream bytes occupy the remainder of a frame.
//! A decoding error terminates the connection. Never scan ahead for magic.

use core::fmt;
use std::io::{self, Write};
use std::os::fd::{AsFd, AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::net::UnixStream;

use blaze_sys::Fd;
use blaze_sys::posix::{io as fd, net};

pub(super) const PROTOCOL_VERSION: u16 = 3;
pub(super) const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
pub(super) const MAX_STR_LEN: usize = 1024 * 1024;
pub(super) const MAX_ARGS: usize = 4097; // executable plus 4096 command words
pub(super) const MAX_ENV_ENTRIES: usize = 512;
const MAGIC: &[u8; 4] = b"BLZD";
const HEADER: usize = 8;

// The guest launcher inherits native descriptors. A single byte after the
// request carries exactly three rights, so a partial write cannot start it.
#[repr(C)]
struct Rights {
    header: net::cmsghdr,
    descriptors: [i32; 3],
}

const STDIO: [i32; 3] = [0, 1, 2];
const MARKER: u8 = b'S';

impl Rights {
    fn message(&mut self, part: &mut fd::IoSliceMut<'_>) -> net::msghdr {
        let mut msg = net::msghdr::ZERO;
        msg.msg_iov = core::ptr::from_mut(part).cast();
        msg.msg_iovlen = 1;
        // Exclude tail padding. On Linux it could hold a fourth descriptor.
        msg.msg_controllen = self.header.cmsg_len;
        msg.msg_control = core::ptr::from_mut(self).cast();
        msg
    }

    fn new(descriptors: [i32; 3]) -> io::Result<Self> {
        let bytes = u32::try_from(size_of::<[i32; 3]>()).map_err(io::Error::other)?;
        let header = net::cmsghdr {
            cmsg_len: net::CMSG_LEN(bytes).try_into().map_err(io::Error::other)?,
            cmsg_level: net::SOL_SOCKET,
            cmsg_type: net::SCM_RIGHTS,
        };
        Ok(Self { header, descriptors })
    }
}

#[expect(unsafe_code, reason = "sendmsg borrows the live stdio control message for one syscall")]
pub(super) fn send_stdio(stream: &UnixStream) -> io::Result<()> {
    let mut rights = Rights::new(STDIO)?;
    let mut byte = [MARKER];
    let mut part = fd::IoSliceMut::new(&mut byte);
    let msg = rights.message(&mut part);
    let socket = Fd::new(stream.as_raw_fd());
    // SAFETY: one live iovec borrows the marker. CMSG_LEN covers exactly the
    // repr(C) header and three initialized ints, all live through sendmsg.
    let sent = unsafe { net::sendmsg(socket, &msg, net::MsgFlags::NO_SIGNAL) }.map_err(io::Error::other)?;
    if sent != 1 {
        return Err(io::ErrorKind::WriteZero.into());
    }
    Ok(())
}

#[expect(unsafe_code, reason = "recvmsg installs new descriptors owned by this request")]
pub(super) fn receive_stdio(stream: &UnixStream) -> io::Result<[OwnedFd; 3]> {
    let mut rights = Rights::new([-1; 3])?;
    let expected = rights.header;
    let mut byte = [0];
    let mut part = fd::IoSliceMut::new(&mut byte);
    let mut msg = rights.message(&mut part);
    let socket = Fd::new(stream.as_raw_fd());
    #[cfg(target_os = "linux")]
    let flags = net::MsgFlags::CMSG_CLOSE_ON_EXEC;
    #[cfg(target_os = "macos")]
    let flags = net::MsgFlags::NONE;
    // SAFETY: the one-byte iovec and repr(C) control buffer are exclusively
    // borrowed through recvmsg. CMSG_LEN ends at the third descriptor.
    let received = unsafe { net::recvmsg(socket, &mut msg, flags) }.map_err(io::Error::other)?;
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid blazed stdio transfer");
    if rights.header.cmsg_level != net::SOL_SOCKET || rights.header.cmsg_type != net::SCM_RIGHTS {
        return Err(invalid());
    }
    // A second header plus a descriptor cannot fit on either ABI. Own every
    // complete slot before rejecting even a truncated or mistagged transfer.
    let used = usize::try_from(msg.msg_controllen.min(rights.header.cmsg_len).min(expected.cmsg_len))
        .map_err(io::Error::other)?;
    let count = used.saturating_sub(size_of::<net::cmsghdr>()) / size_of::<i32>();
    let mut descriptors = [None, None, None];
    for (slot, raw) in descriptors.iter_mut().zip(rights.descriptors).take(count) {
        if raw >= 0 {
            // SAFETY: the kernel replaces sender numbers with distinct new
            // descriptors. Each complete SCM_RIGHTS slot is consumed once.
            *slot = Some(unsafe { OwnedFd::from_raw_fd(raw) });
        }
    }
    if received != 1 || byte != [MARKER] || msg.msg_flags & net::MSG_CTRUNC != 0
        || rights.header != expected || msg.msg_controllen != expected.cmsg_len
    {
        return Err(invalid());
    }
    let [Some(input), Some(output), Some(error)] = descriptors else { return Err(invalid()) };
    // A closed daemon stream can let recvmsg allocate 0, 1 or 2. Installing
    // over an owned source with dup2 would leave its owner closing the target.
    if [&input, &output, &error].iter().any(|fd| STDIO.contains(&fd.as_raw_fd())) {
        return Err(invalid());
    }
    #[cfg(target_os = "macos")]
    for descriptor in [&input, &output, &error] {
        fd::set_close_on_exec(Fd::new(descriptor.as_raw_fd()), true).map_err(io::Error::other)?;
    }
    Ok([input, output, error])
}

fn install_stdio(descriptors: &[OwnedFd; 3]) -> io::Result<()> {
    for (source, target) in descriptors.iter().zip(STDIO) {
        fd::dup2(Fd::new(source.as_raw_fd()), Fd::new(target)).map_err(io::Error::other)?;
    }
    Ok(())
}

/// Only the serial server may change process-wide descriptors. Save all
/// three before the first dup2, including on a partial install or unwind.
pub(super) fn with_stdio<T>(descriptors: [OwnedFd; 3], run: impl FnOnce() -> io::Result<T>) -> io::Result<T> {
    // Only failures before entering run can authorize local execution.
    let refuse = |_: io::Error| io::Error::other(super::server::Refused);
    io::stdout().flush().map_err(refuse)?;
    io::stderr().flush().map_err(refuse)?;
    let restore = [
        io::stdin().as_fd().try_clone_to_owned().map_err(refuse)?,
        io::stdout().as_fd().try_clone_to_owned().map_err(refuse)?,
        io::stderr().as_fd().try_clone_to_owned().map_err(refuse)?,
    ];
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        install_stdio(&descriptors).map_err(refuse)?;
        drop(descriptors);
        let result = run();
        io::stdout().flush()?;
        io::stderr().flush()?;
        result
    }));
    install_stdio(&restore).map_err(|error| io::Error::other(format!("blazed cannot restore standard descriptors: {error}")))?;
    match result {
        Ok(result) => result,
        Err(payload) => std::panic::resume_unwind(payload),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Frame {
    Client(ClientMsg),
    Server(ServerMsg),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ClientMsg {
    Hello { protocol_version: u16, build_id: String, store_id: String },
    RunRequest {
        cwd: String,
        // v3 includes the caller's argv[0]. Git replay hashes the entire
        // command line, so synthesizing "blaze" changes the replay key.
        argv: Vec<String>,
        env_subset: Vec<(String, String)>,
        tty_cols: Option<u16>,
        color: bool,
    },
    StdinChunk { data: Vec<u8> },
    StdinEof,
    Status,
    Shutdown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ServerMsg {
    HelloAck { protocol_version: u16, build_id: String, store_id: String, pid: u32 },
    HelloReject { reason: RejectReason, daemon_build_id: String, daemon_protocol_version: u16 },
    StreamChunk { stream: OutputStream, data: Vec<u8> },
    Exit { code: i32 },
    StatusReply(DaemonStatus),
    ShutdownAck,
    Error { message: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RejectReason {
    ProtocolVersion,
    BuildId,
    StoreId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum OutputStream {
    Stdout,
    Stderr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct DaemonStatus {
    pub(super) pid: u32,
    pub(super) build_id: String,
    pub(super) store_id: String,
    pub(super) uptime_ms: u64,
    pub(super) requests_served: u64,
    pub(super) watched_roots: u64,
    pub(super) dirty_paths: u64,
    pub(super) full_rescan_roots: u64,
    pub(super) idle_timeout_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ProtocolError {
    BadMagic,
    OversizedFrame,
    UnexpectedEof,
    InvalidTag(u8),
    InvalidUtf8,
    TooManyItems,
    StringTooLong,
    TrailingBytes,
    UnexpectedMessage,
    HandshakeMismatch,
}

impl fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "blazed protocol: {self:?}")
    }
}

impl core::error::Error for ProtocolError {}

pub(super) fn handshake(hello: &ClientMsg, build_id: &str, store_id: &str, pid: u32) -> Result<ServerMsg, ProtocolError> {
    let ClientMsg::Hello { protocol_version, build_id: build, store_id: store } = hello else {
        return Err(ProtocolError::UnexpectedMessage);
    };
    let reason = if *protocol_version != PROTOCOL_VERSION {
        RejectReason::ProtocolVersion
    } else if build != build_id {
        RejectReason::BuildId
    } else if store != store_id {
        RejectReason::StoreId
    } else {
        return Ok(ServerMsg::HelloAck {
            protocol_version: PROTOCOL_VERSION, build_id: build_id.into(), store_id: store_id.into(), pid,
        });
    };
    Ok(ServerMsg::HelloReject {
        reason,
        daemon_build_id: build_id.into(),
        daemon_protocol_version: PROTOCOL_VERSION,
    })
}

struct Writer(Vec<u8>);

impl Writer {
    fn put(&mut self, bytes: &[u8]) -> Result<(), ProtocolError> {
        if bytes.len() > HEADER + MAX_FRAME_BYTES - self.0.len() {
            return Err(ProtocolError::OversizedFrame);
        }
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    fn count(&mut self, n: usize, limit: usize) -> Result<(), ProtocolError> {
        if n > limit {
            return Err(ProtocolError::TooManyItems);
        }
        self.put(&u32::try_from(n).map_err(|_| ProtocolError::TooManyItems)?.to_le_bytes())
    }

    fn string(&mut self, s: &str) -> Result<(), ProtocolError> {
        if s.len() > MAX_STR_LEN {
            return Err(ProtocolError::StringTooLong);
        }
        self.count(s.len(), MAX_STR_LEN)?;
        self.put(s.as_bytes())
    }
}

pub(super) fn encode_frame(frame: &Frame) -> Result<Vec<u8>, ProtocolError> {
    use Frame::{Client, Server};
    let mut w = Writer(vec![0; HEADER + 1]);
    let tag = match frame {
        Client(ClientMsg::Hello { protocol_version, build_id, store_id }) => {
            w.put(&protocol_version.to_le_bytes())?;
            w.string(build_id)?;
            w.string(store_id)?;
            1
        }
        Client(ClientMsg::RunRequest { cwd, argv, env_subset, tty_cols, color }) => {
            w.string(cwd)?;
            w.count(argv.len(), MAX_ARGS)?;
            for arg in argv {
                w.string(arg)?;
            }
            w.count(env_subset.len(), MAX_ENV_ENTRIES)?;
            for (key, value) in env_subset {
                w.string(key)?;
                w.string(value)?;
            }
            w.put(&[u8::from(tty_cols.is_some())])?;
            if let Some(cols) = tty_cols {
                w.put(&cols.to_le_bytes())?;
            }
            w.put(&[u8::from(*color)])?;
            2
        }
        Client(ClientMsg::StdinChunk { data }) => {
            w.put(data)?;
            3
        }
        Client(ClientMsg::StdinEof) => 4,
        Client(ClientMsg::Status) => 5,
        Client(ClientMsg::Shutdown) => 6,
        Server(ServerMsg::HelloAck { protocol_version, build_id, store_id, pid }) => {
            w.put(&protocol_version.to_le_bytes())?;
            w.string(build_id)?;
            w.string(store_id)?;
            w.put(&pid.to_le_bytes())?;
            129
        }
        Server(ServerMsg::HelloReject { reason, daemon_build_id, daemon_protocol_version }) => {
            w.put(&[match reason {
                RejectReason::ProtocolVersion => 1,
                RejectReason::BuildId => 2,
                RejectReason::StoreId => 3,
            }])?;
            w.string(daemon_build_id)?;
            w.put(&daemon_protocol_version.to_le_bytes())?;
            130
        }
        Server(ServerMsg::StreamChunk { stream, data }) => {
            w.put(&[match stream {
                OutputStream::Stdout => 1,
                OutputStream::Stderr => 2,
            }])?;
            w.put(data)?;
            131
        }
        Server(ServerMsg::Exit { code }) => {
            w.put(&code.to_le_bytes())?;
            132
        }
        Server(ServerMsg::StatusReply(status)) => {
            w.put(&status.pid.to_le_bytes())?;
            w.string(&status.build_id)?;
            w.string(&status.store_id)?;
            for n in [
                status.uptime_ms,
                status.requests_served,
                status.watched_roots,
                status.dirty_paths,
                status.full_rescan_roots,
                status.idle_timeout_ms,
            ] {
                w.put(&n.to_le_bytes())?;
            }
            133
        }
        Server(ServerMsg::ShutdownAck) => 134,
        Server(ServerMsg::Error { message }) => {
            w.string(message)?;
            135
        }
    };
    let size = w.0.len().checked_sub(HEADER).ok_or(ProtocolError::UnexpectedEof)?;
    let len = u32::try_from(size).map_err(|_| ProtocolError::OversizedFrame)?;
    w.0.get_mut(..4).ok_or(ProtocolError::UnexpectedEof)?.copy_from_slice(MAGIC);
    w.0.get_mut(4..HEADER).ok_or(ProtocolError::UnexpectedEof)?.copy_from_slice(&len.to_le_bytes());
    *w.0.get_mut(HEADER).ok_or(ProtocolError::UnexpectedEof)? = tag;
    Ok(w.0)
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn fixed<const N: usize>(&mut self) -> Result<[u8; N], ProtocolError> {
        let bytes = self.0.get(..N).ok_or(ProtocolError::UnexpectedEof)?
            .try_into().map_err(|_| ProtocolError::UnexpectedEof)?;
        self.0 = &self.0[N..];
        Ok(bytes)
    }

    fn byte(&mut self) -> Result<u8, ProtocolError> {
        Ok(self.fixed::<1>()?[0])
    }

    fn flag(&mut self) -> Result<bool, ProtocolError> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            tag => Err(ProtocolError::InvalidTag(tag)),
        }
    }

    fn read_len(&mut self) -> Result<usize, ProtocolError> {
        usize::try_from(u32::from_le_bytes(self.fixed()?)).map_err(|_| ProtocolError::OversizedFrame)
    }

    fn string(&mut self) -> Result<String, ProtocolError> {
        let n = self.read_len()?;
        if n > MAX_STR_LEN {
            return Err(ProtocolError::StringTooLong);
        }
        let bytes = self.0.get(..n).ok_or(ProtocolError::UnexpectedEof)?;
        self.0 = self.0.get(n..).ok_or(ProtocolError::UnexpectedEof)?;
        Ok(core::str::from_utf8(bytes).map_err(|_| ProtocolError::InvalidUtf8)?.into())
    }

    fn list<T>(&mut self, limit: usize, mut item: impl FnMut(&mut Self) -> Result<T, ProtocolError>) -> Result<Vec<T>, ProtocolError> {
        let n = self.read_len()?;
        if n > limit {
            return Err(ProtocolError::TooManyItems);
        }
        (0..n).map(|_| item(self)).collect()
    }

    fn tail(&mut self) -> Vec<u8> {
        core::mem::take(&mut self.0).to_vec()
    }
}

fn decode_body(bytes: &[u8]) -> Result<Frame, ProtocolError> {
    use Frame::{Client, Server};
    let mut r = Reader(bytes);
    let frame = match r.byte()? {
        1 => Client(ClientMsg::Hello {
            protocol_version: u16::from_le_bytes(r.fixed()?),
            build_id: r.string()?,
            store_id: r.string()?,
        }),
        2 => Client(ClientMsg::RunRequest {
            cwd: r.string()?,
            argv: r.list(MAX_ARGS, Reader::string)?,
            env_subset: r.list(MAX_ENV_ENTRIES, |r| Ok((r.string()?, r.string()?)))?,
            tty_cols: if r.flag()? { Some(u16::from_le_bytes(r.fixed()?)) } else { None },
            color: r.flag()?,
        }),
        3 => Client(ClientMsg::StdinChunk { data: r.tail() }),
        4 => Client(ClientMsg::StdinEof),
        5 => Client(ClientMsg::Status),
        6 => Client(ClientMsg::Shutdown),
        129 => Server(ServerMsg::HelloAck {
            protocol_version: u16::from_le_bytes(r.fixed()?),
            build_id: r.string()?,
            store_id: r.string()?,
            pid: u32::from_le_bytes(r.fixed()?),
        }),
        130 => Server(ServerMsg::HelloReject {
            reason: match r.byte()? {
                1 => RejectReason::ProtocolVersion,
                2 => RejectReason::BuildId,
                3 => RejectReason::StoreId,
                tag => return Err(ProtocolError::InvalidTag(tag)),
            },
            daemon_build_id: r.string()?,
            daemon_protocol_version: u16::from_le_bytes(r.fixed()?),
        }),
        131 => Server(ServerMsg::StreamChunk {
            stream: match r.byte()? {
                1 => OutputStream::Stdout,
                2 => OutputStream::Stderr,
                tag => return Err(ProtocolError::InvalidTag(tag)),
            },
            data: r.tail(),
        }),
        132 => Server(ServerMsg::Exit { code: i32::from_le_bytes(r.fixed()?) }),
        133 => Server(ServerMsg::StatusReply(DaemonStatus {
            pid: u32::from_le_bytes(r.fixed()?),
            build_id: r.string()?,
            store_id: r.string()?,
            uptime_ms: u64::from_le_bytes(r.fixed()?),
            requests_served: u64::from_le_bytes(r.fixed()?),
            watched_roots: u64::from_le_bytes(r.fixed()?),
            dirty_paths: u64::from_le_bytes(r.fixed()?),
            full_rescan_roots: u64::from_le_bytes(r.fixed()?),
            idle_timeout_ms: u64::from_le_bytes(r.fixed()?),
        })),
        134 => Server(ServerMsg::ShutdownAck),
        135 => Server(ServerMsg::Error { message: r.string()? }),
        tag => return Err(ProtocolError::InvalidTag(tag)),
    };
    if !r.0.is_empty() {
        return Err(ProtocolError::TrailingBytes);
    }
    Ok(frame)
}

/// At most one partial frame. Body parsing runs once, even on single-byte feeds.
#[derive(Default)]
pub(super) struct Decoder {
    bytes: Vec<u8>,
    body_len: usize,
}

impl Decoder {
    /// Maximum read without crossing the next header or body boundary.
    pub(super) fn remaining(&self) -> usize {
        HEADER + self.body_len - self.bytes.len()
    }

    /// Returns bytes consumed and at most one frame. Feed any remaining suffix again.
    pub(super) fn feed(&mut self, bytes: &[u8]) -> Result<(usize, Option<Frame>), ProtocolError> {
        let mut used = 0;
        if self.body_len == 0 {
            used = self.remaining().min(bytes.len());
            self.bytes.extend_from_slice(bytes.get(..used).ok_or(ProtocolError::UnexpectedEof)?);
            if self.bytes.len() < HEADER {
                return Ok((used, None));
            }
            let mut header = Reader(&self.bytes);
            if header.fixed::<4>()? != *MAGIC {
                return Err(ProtocolError::BadMagic);
            }
            let n = header.read_len()?;
            if n == 0 {
                return Err(ProtocolError::UnexpectedEof);
            }
            if n > MAX_FRAME_BYTES {
                return Err(ProtocolError::OversizedFrame);
            }
            self.body_len = n;
        }
        let tail = bytes.get(used..).ok_or(ProtocolError::UnexpectedEof)?;
        let take = self.remaining().min(tail.len());
        let end = used.checked_add(take).ok_or(ProtocolError::OversizedFrame)?;
        self.bytes.extend_from_slice(tail.get(..take).ok_or(ProtocolError::UnexpectedEof)?);
        if self.remaining() != 0 {
            return Ok((end, None));
        }
        let frame = decode_body(self.bytes.get(HEADER..).ok_or(ProtocolError::UnexpectedEof)?)?;
        self.bytes.clear();
        self.body_len = 0;
        Ok((end, Some(frame)))
    }

    #[cfg(test)]
    pub(super) fn finish(&self) -> Result<(), ProtocolError> {
        if self.bytes.is_empty() { Ok(()) } else { Err(ProtocolError::UnexpectedEof) }
    }
}
