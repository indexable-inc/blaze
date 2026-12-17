//! BLZD v3. The little-endian u32 body length includes the tag. Strings and
//! lists have u32 lengths, raw stream bytes occupy the remainder of a frame.
//! A decoding error terminates the connection. Never scan ahead for magic.

#![no_std]
#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

use blaze_own::{String, Vec};
use core::alloc::Allocator;
use core::fmt;

pub const PROTOCOL_VERSION: u16 = 3;
pub const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_STR_LEN: usize = 1024 * 1024;
pub const MAX_ARGS: usize = 4097; // executable plus 4096 command words
pub const MAX_ENV_ENTRIES: usize = 512;
const MAGIC: &[u8; 4] = b"BLZD";
const HEADER: usize = 8;

#[derive(Debug, Clone)]
pub enum Frame<A: Allocator + Copy> {
    Client(ClientMsg<A>),
    Server(ServerMsg<A>),
}

#[derive(Debug, Clone)]
pub enum ClientMsg<A: Allocator + Copy> {
    Hello { protocol_version: u16, build_id: String<A>, store_id: String<A> },
    RunRequest {
        cwd: String<A>,
        // v3 includes the caller's argv[0]. Git replay hashes the entire
        // command line, so synthesizing "blaze" changes the replay key.
        argv: Vec<String<A>, A>,
        env_subset: Vec<(String<A>, String<A>), A>,
        tty_cols: Option<u16>,
        color: bool,
    },
    StdinChunk { data: Vec<u8, A> },
    StdinEof,
    Status,
    Shutdown,
}

#[derive(Debug, Clone)]
pub enum ServerMsg<A: Allocator + Copy> {
    HelloAck { protocol_version: u16, build_id: String<A>, store_id: String<A>, pid: u32 },
    HelloReject { reason: RejectReason, daemon_build_id: String<A>, daemon_protocol_version: u16 },
    StreamChunk { stream: OutputStream, data: Vec<u8, A> },
    Exit { code: i32 },
    StatusReply(DaemonStatus<A>),
    ShutdownAck,
    Error { message: String<A> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RejectReason {
    ProtocolVersion,
    BuildId,
    StoreId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputStream {
    Stdout,
    Stderr,
}

#[derive(Debug, Clone)]
pub struct DaemonStatus<A: Allocator + Copy> {
    pub pid: u32,
    pub build_id: String<A>,
    pub store_id: String<A>,
    pub uptime_ms: u64,
    pub requests_served: u64,
    pub watched_roots: u64,
    pub dirty_paths: u64,
    pub full_rescan_roots: u64,
    pub idle_timeout_ms: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProtocolError {
    Allocation(blaze_own::AllocFailure),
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

impl From<blaze_own::AllocFailure> for ProtocolError {
    fn from(error: blaze_own::AllocFailure) -> Self {
        Self::Allocation(error)
    }
}

impl fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "blazed protocol: {self:?}")
    }
}

impl core::error::Error for ProtocolError {}

pub fn handshake<A: Allocator + Copy>(
    hello: &ClientMsg<A>, build_id: &str, store_id: &str, pid: u32, alloc: A,
) -> Result<ServerMsg<A>, ProtocolError> {
    let ClientMsg::Hello { protocol_version, build_id: build, store_id: store } = hello else {
        return Err(ProtocolError::UnexpectedMessage);
    };
    let reason = if *protocol_version != PROTOCOL_VERSION {
        RejectReason::ProtocolVersion
    } else if build.as_str() != build_id {
        RejectReason::BuildId
    } else if store.as_str() != store_id {
        RejectReason::StoreId
    } else {
        return Ok(ServerMsg::HelloAck {
            protocol_version: PROTOCOL_VERSION,
            build_id: String::try_from_str_in(build_id, alloc)?,
            store_id: String::try_from_str_in(store_id, alloc)?,
            pid,
        });
    };
    Ok(ServerMsg::HelloReject {
        reason,
        daemon_build_id: String::try_from_str_in(build_id, alloc)?,
        daemon_protocol_version: PROTOCOL_VERSION,
    })
}

struct Writer<A: Allocator>(Vec<u8, A>);

impl<A: Allocator> Writer<A> {
    fn put(&mut self, bytes: &[u8]) -> Result<(), ProtocolError> {
        if bytes.len() > HEADER + MAX_FRAME_BYTES - self.0.len() {
            return Err(ProtocolError::OversizedFrame);
        }
        self.0.try_extend_from_slice(bytes)?;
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

pub fn encode_frame<A: Allocator + Copy>(frame: &Frame<A>, alloc: A) -> Result<Vec<u8, A>, ProtocolError> {
    use Frame::{Client, Server};
    let mut w = Writer(Vec::new_in(alloc));
    w.put(&[0; HEADER + 1])?;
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

struct Reader<'a, A>(&'a [u8], A);

impl<A: Allocator + Copy> Reader<'_, A> {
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

    fn string(&mut self) -> Result<String<A>, ProtocolError> {
        let n = self.read_len()?;
        if n > MAX_STR_LEN {
            return Err(ProtocolError::StringTooLong);
        }
        let bytes = self.0.get(..n).ok_or(ProtocolError::UnexpectedEof)?;
        self.0 = self.0.get(n..).ok_or(ProtocolError::UnexpectedEof)?;
        let text = core::str::from_utf8(bytes).map_err(|_| ProtocolError::InvalidUtf8)?;
        Ok(String::try_from_str_in(text, self.1)?)
    }

    fn list<T>(&mut self, limit: usize, mut item: impl FnMut(&mut Self) -> Result<T, ProtocolError>) -> Result<Vec<T, A>, ProtocolError> {
        let n = self.read_len()?;
        if n > limit {
            return Err(ProtocolError::TooManyItems);
        }
        let mut values = Vec::new_in(self.1);
        for _ in 0..n {
            values.try_push(item(self)?).map_err(|error| error.why)?;
        }
        Ok(values)
    }

    fn tail(&mut self) -> Result<Vec<u8, A>, ProtocolError> {
        let mut bytes = Vec::new_in(self.1);
        bytes.try_extend_from_slice(self.0)?;
        self.0 = &[];
        Ok(bytes)
    }
}

fn decode_body<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<Frame<A>, ProtocolError> {
    use Frame::{Client, Server};
    let mut r = Reader(bytes, alloc);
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
        3 => Client(ClientMsg::StdinChunk { data: r.tail()? }),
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
            data: r.tail()?,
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
pub struct Decoder<A: Allocator + Copy> {
    bytes: Vec<u8, A>,
    body_len: usize,
}

impl<A: Allocator + Copy> Decoder<A> {
    pub fn new_in(alloc: A) -> Self {
        Self { bytes: Vec::new_in(alloc), body_len: 0 }
    }

    /// Maximum read without crossing the next header or body boundary.
    pub fn remaining(&self) -> usize {
        HEADER + self.body_len - self.bytes.len()
    }

    /// Returns bytes consumed and at most one frame. Feed any remaining suffix again.
    pub fn feed(&mut self, bytes: &[u8]) -> Result<(usize, Option<Frame<A>>), ProtocolError> {
        let mut used = 0;
        if self.body_len == 0 {
            used = self.remaining().min(bytes.len());
            self.bytes.try_extend_from_slice(bytes.get(..used).ok_or(ProtocolError::UnexpectedEof)?)?;
            if self.bytes.len() < HEADER {
                return Ok((used, None));
            }
            let mut header = Reader(&self.bytes, *self.bytes.allocator());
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
        self.bytes.try_extend_from_slice(tail.get(..take).ok_or(ProtocolError::UnexpectedEof)?)?;
        if self.remaining() != 0 {
            return Ok((end, None));
        }
        let body = self.bytes.get(HEADER..).ok_or(ProtocolError::UnexpectedEof)?;
        let frame = decode_body(body, *self.bytes.allocator())?;
        self.bytes.clear();
        self.body_len = 0;
        Ok((end, Some(frame)))
    }

    #[cfg(test)]
    fn finish(&self) -> Result<(), ProtocolError> {
        if self.bytes.is_empty() { Ok(()) } else { Err(ProtocolError::UnexpectedEof) }
    }
}

#[cfg(test)]
mod tests {
    use std::alloc::Global;
    use blaze_own::{String, Vec};

    use super::{
        ClientMsg, DaemonStatus, Decoder, Frame, OutputStream, PROTOCOL_VERSION, ProtocolError,
        RejectReason, ServerMsg, encode_frame, handshake,
    };

    fn text(value: &str) -> Result<String<Global>, ProtocolError> {
        Ok(String::try_from_str_in(value, Global)?)
    }

    fn list<T, const N: usize>(items: [T; N]) -> Result<Vec<T, Global>, ProtocolError> {
        let mut values = Vec::new_in(Global);
        for item in items {
            values.try_push(item).map_err(|error| error.why)?;
        }
        Ok(values)
    }

    fn hello() -> Result<ClientMsg<Global>, ProtocolError> {
        Ok(ClientMsg::Hello { protocol_version: PROTOCOL_VERSION, build_id: text("build")?, store_id: text("store")? })
    }

    #[test]
    fn every_message_survives_split_and_coalesced_reads() -> Result<(), ProtocolError> {
        let frames = [
            Frame::Client(hello()?),
            Frame::Client(ClientMsg::RunRequest {
                cwd: text("/δ")?,
                argv: list([text("blaze")?, text("check")?, text("--stats")?])?,
                env_subset: list([(text("LANG")?, text("C")?)])?,
                tty_cols: Some(132),
                color: true,
            }),
            Frame::Client(ClientMsg::StdinChunk { data: list([0, 255])? }),
            Frame::Client(ClientMsg::StdinChunk { data: Vec::new_in(Global) }),
            Frame::Client(ClientMsg::StdinEof),
            Frame::Client(ClientMsg::Status),
            Frame::Client(ClientMsg::Shutdown),
            Frame::Server(ServerMsg::HelloAck { protocol_version: PROTOCOL_VERSION, build_id: text("build")?, store_id: text("store")?, pid: 91 }),
            Frame::Server(ServerMsg::HelloReject {
                reason: RejectReason::ProtocolVersion,
                daemon_build_id: text("older")?,
                daemon_protocol_version: 0,
            }),
            Frame::Server(ServerMsg::StreamChunk { stream: OutputStream::Stdout, data: list([255, 0])? }),
            Frame::Server(ServerMsg::StreamChunk { stream: OutputStream::Stderr, data: list([128])? }),
            Frame::Server(ServerMsg::StreamChunk { stream: OutputStream::Stdout, data: Vec::new_in(Global) }),
            Frame::Server(ServerMsg::Exit { code: -2 }),
            Frame::Server(ServerMsg::StatusReply(DaemonStatus {
                pid: 17,
                build_id: text("build")?,
                store_id: text("store")?,
                uptime_ms: u64::MAX,
                requests_served: 5,
                watched_roots: 4,
                dirty_paths: 3,
                full_rescan_roots: 2,
                idle_timeout_ms: 600_000,
            })),
            Frame::Server(ServerMsg::ShutdownAck),
            Frame::Server(ServerMsg::Error { message: text("失敗")? }),
        ];
        let mut bytes = Vec::new_in(Global);
        for frame in &frames {
            bytes.try_extend_from_slice(&encode_frame(frame, Global)?)?;
        }
        for width in [1, 7, bytes.len()] {
            let mut decoder = Decoder::new_in(Global);
            let mut expected = bytes.as_slice();
            for mut remaining in bytes.chunks(width) {
                while !remaining.is_empty() {
                    let (used, frame) = decoder.feed(remaining)?;
                    assert!((1..=remaining.len()).contains(&used));
                    remaining = &remaining[used..];
                    if let Some(frame) = frame {
                        let encoded = encode_frame(&frame, Global)?;
                        expected = expected.strip_prefix(encoded.as_slice()).ok_or(ProtocolError::UnexpectedMessage)?;
                    }
                }
            }
            decoder.finish()?;
            assert!(expected.is_empty());
        }
        Ok(())
    }

    #[test]
    fn decoder_checks_lengths_before_allocating_and_rejects_corruption() -> Result<(), ProtocolError> {
        fn rejected(bytes: &[u8], expected: ProtocolError) {
            let mut decoder = Decoder::new_in(Global);
            let result = decoder.feed(bytes).and_then(|(used, _frame)| {
                assert_eq!(used, bytes.len());
                decoder.finish()
            });
            assert_eq!(result, Err(expected));
        }
        rejected(b"XXXX\x01\0\0\0\x05", ProtocolError::BadMagic);
        rejected(b"BLZD\0\0\0\0", ProtocolError::UnexpectedEof);
        rejected(b"BLZD\xff\xff\xff\xff", ProtocolError::OversizedFrame);
        rejected(b"BLZD\x05\0\0\0\x02\xff\xff\xff\xff", ProtocolError::StringTooLong);
        rejected(b"BLZD\x01\0\0\0\xff", ProtocolError::InvalidTag(255));
        rejected(b"BLZD\x02\0\0\0\x05\0", ProtocolError::TrailingBytes);
        let mut bytes = encode_frame(&Frame::Client(hello()?), Global)?;
        for end in [1, 7, 8, bytes.len() - 1] {
            rejected(&bytes[..end], ProtocolError::UnexpectedEof);
        }
        *bytes.last_mut().ok_or(ProtocolError::UnexpectedEof)? = 255;
        rejected(&bytes, ProtocolError::InvalidUtf8);

        // RunRequest, empty cwd, then the argc and envc words. Each malicious count
        // fits in the header but has no corresponding elements on the wire.
        let mut request = encode_frame(&Frame::Client(ClientMsg::RunRequest {
            cwd: String::new_in(Global), argv: Vec::new_in(Global), env_subset: Vec::new_in(Global), tty_cols: None, color: false,
        }), Global)?;
        for start in [13, 17] {
            request[start..start + 4].fill(255);
            rejected(&request, ProtocolError::TooManyItems);
            request[start..start + 4].fill(0);
        }
        for flag in [21, 22] {
            request[flag] = 2;
            rejected(&request, ProtocolError::InvalidTag(2));
            request[flag] = 0;
        }
        Ok(())
    }

    #[test]
    fn handshake_requires_all_three_identities() -> Result<(), ProtocolError> {
        assert!(matches!(
            handshake(&ClientMsg::Shutdown, "build", "store", 23, Global),
            Err(ProtocolError::UnexpectedMessage)
        ));
        let old = ClientMsg::Hello {
            protocol_version: 2,
            build_id: text("build")?,
            store_id: text("store")?,
        };
        for (request, build, store, reason) in [
            (old, "build", "store", RejectReason::ProtocolVersion),
            (hello()?, "new", "store", RejectReason::BuildId),
            (hello()?, "build", "other", RejectReason::StoreId),
        ] {
            let answer = handshake(&request, build, store, 23, Global)?;
            assert!(matches!(&answer, ServerMsg::HelloReject {
                reason: actual, daemon_build_id, daemon_protocol_version: PROTOCOL_VERSION,
            } if *actual == reason && daemon_build_id.as_str() == build));
            let rejection = Frame::Server(answer);
            let encoded = encode_frame(&rejection, Global)?;
            let (used, decoded) = Decoder::new_in(Global).feed(&encoded)?;
            assert_eq!(used, encoded.len());
            assert!(matches!(decoded, Some(Frame::Server(ServerMsg::HelloReject {
                reason: actual, daemon_build_id, daemon_protocol_version: PROTOCOL_VERSION,
            })) if actual == reason && daemon_build_id.as_str() == build));
        }
        Ok(())
    }
}
