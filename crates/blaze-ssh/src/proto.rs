//! Sans-IO Blaze Remote Shell Protocol (`BSH1`): low-latency multiplexed framing for a remote
//! `blaze-shell` agent uploaded/bootstrapped over SSH so interactive typing stays local-speed
//! while structured pipelines, completions, and git prompt snapshots stream back over SSH stdio.

use blaze_own::Alloc;
use blaze_own::cap::Vec;

use crate::{List, Text};

/// 4-byte protocol magic for every `BSH1` frame.
pub const MAGIC: [u8; 4] = *b"BSH1";
pub const PROTOCOL_VERSION: u16 = 1;

/// Explicit frame limits (rule `bounded-progress`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameLimits {
    pub max_payload_bytes: usize,
}

impl FrameLimits {
    pub const SHIPPED: Self = Self { max_payload_bytes: 16 << 20 };
}

/// Typed framing refusal (rule `errors-name-the-thing`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// Invalid magic or unsupported BSH protocol version.
    BadMagic,
    /// A payload, receive backlog, or completion count exceeded its limit.
    PayloadTooLarge { len: usize, max: usize },
    /// Payload does not match the exact field layout (including flag values).
    Truncated,
    UnknownTag(u8),
    InvalidUtf8,
}

/// Remote completion suggestion streamed from the remote `blaze-shell` agent.
#[derive(Debug, PartialEq, Eq)]
pub struct RemoteCompletion<'a> {
    pub label: Text<'a>,
    pub detail: Text<'a>,
    pub is_dir: bool,
}

/// Compact remote Git summary streamed from the remote `blaze-shell` agent.
#[derive(Debug, PartialEq, Eq)]
pub struct RemoteGitSummary<'a> {
    pub cwd: Text<'a>,
    pub branch: Text<'a>,
    pub dirty_count: u32,
    pub stashed: u32,
}

/// Multiplexed `BSH1` protocol message exchanged between local `blaze-shell` and remote agent.
#[derive(Debug, PartialEq, Eq)]
pub enum Message<'a> {
    Hello { version: u16, client_id: Text<'a> },
    Welcome { version: u16, remote_host: Text<'a>, cwd: Text<'a> },
    Exec { job_id: u64, command: Text<'a> },
    ExecOutput { job_id: u64, is_stderr: bool, chunk: List<'a, u8> },
    ExecDone { job_id: u64, exit_code: i32, duration_ms: u64 },
    Cancel { job_id: u64 },
    CompleteReq { req_id: u64, line: Text<'a>, cursor: u32 },
    CompleteResp { req_id: u64, items: List<'a, RemoteCompletion<'a>> },
    PromptQuery { req_id: u64 },
    PromptResp { req_id: u64, summary: RemoteGitSummary<'a> },
    Ping { seq: u64 },
    Pong { seq: u64 },
}

const TAG_HELLO: u8 = 1;
const TAG_WELCOME: u8 = 2;
const TAG_EXEC: u8 = 3;
const TAG_EXEC_OUTPUT: u8 = 4;
const TAG_EXEC_DONE: u8 = 5;
const TAG_CANCEL: u8 = 6;
const TAG_COMPLETE_REQ: u8 = 7;
const TAG_COMPLETE_RESP: u8 = 8;
const TAG_PROMPT_QUERY: u8 = 9;
const TAG_PROMPT_RESP: u8 = 10;
const TAG_PING: u8 = 11;
const TAG_PONG: u8 = 12;
const HEADER: usize = 9;
const MAX_ITEMS: usize = 4096;

// Called only after the eight-byte prefix is present.
fn payload_len(frame: &[u8]) -> usize {
    u32::from_le_bytes([frame[4], frame[5], frame[6], frame[7]]) as usize
}

/// Sans-IO streaming frame encoder/decoder over any byte transport.
pub struct FrameCodec<'a> {
    limits: FrameLimits,
    rx: List<'a, u8>,
    // [head, ready) contains complete frames. Only the final frame may be partial.
    head: usize,
    ready: usize,
    error: Option<FrameError>,
}

impl<'a> FrameCodec<'a> {
    pub fn new(limits: FrameLimits) -> Self using alloc: Alloc<'a> {
        Self { limits, rx: List::new(), head: 0, ready: 0, error: None }
    }

    /// Drain with `next_message` before the backlog exceeds two maximum wire frames.
    /// Errors are terminal and reported after any complete preceding messages.
    pub fn push_bytes(&mut self, bytes: &[u8]) {
        let mut bytes = bytes;
        // Allow space for both the backlog and a consumed prefix of at most its size.
        let max = self.limits.max_payload_bytes.min(u32::MAX as usize)
            .min((isize::MAX as usize) / 4 - HEADER);
        let backlog = 2 * (HEADER + max);
        while self.error.is_none() {
            let frame = &self.rx[self.ready..];
            let have = frame.len();
            let target = if have < 4 {
                4
            } else if frame[..4] != MAGIC {
                self.error = Some(FrameError::BadMagic);
                return;
            } else if have < 8 {
                8
            } else {
                let len = payload_len(frame);
                if len > max {
                    self.error = Some(FrameError::PayloadTooLarge { len, max });
                    return;
                }
                if have < HEADER {
                    HEADER
                } else if !(TAG_HELLO..=TAG_PONG).contains(&frame[8]) {
                    self.error = Some(FrameError::UnknownTag(frame[8]));
                    return;
                } else if have == HEADER + len {
                    self.ready = self.rx.len();
                    continue;
                } else {
                    HEADER + len
                }
            };
            if bytes.is_empty() {
                return;
            }
            let room = backlog - (self.rx.len() - self.head);
            if room == 0 {
                self.error = Some(FrameError::PayloadTooLarge {
                    len: backlog.saturating_add(bytes.len()),
                    max: backlog,
                });
                return;
            }
            let n = (target - have).min(bytes.len()).min(room);
            let (part, rest) = bytes.split_at(n);
            with alloc = self.rx.alloc() { self.rx.data_mut().extend_from_slice(part) };
            bytes = rest;
        }
    }

    /// Try to decode the next complete `BSH1` message from the internal receive buffer.
    pub fn next_message(&mut self) -> Result<Option<Message<'a>>, FrameError> {
        if self.head == self.ready {
            return match self.error {
                Some(err) => Err(err),
                None => Ok(None),
            };
        }
        let frame = &self.rx[self.head..self.ready];
        let total = HEADER + payload_len(frame);
        let decoded = with alloc = self.rx.alloc() {
            decode_payload(frame[8], &frame[HEADER..total])
        };
        let msg = match decoded {
            Ok(msg) => msg,
            Err(err) => {
                self.ready = self.head;
                self.error = Some(err);
                return Err(err);
            }
        };
        self.head += total;
        let rem = self.rx.len() - self.head;
        if self.head >= rem {
            self.rx.data_mut().copy_within(self.head.., 0);
            self.rx.data_mut().truncate(rem);
            self.ready -= self.head;
            self.head = 0;
        }
        Ok(Some(msg))
    }

    /// Encode `msg` into `out` as a `BSH1` wire frame. Success always grows `out`.
    /// Invalid versions, cursors, completion counts and unrepresentable lengths leave it unchanged.
    pub fn encode(msg: &Message<'_>, out: &mut Vec<u8>) using alloc: Alloc<'_> {
        let mut size = Payload { out: None, len: 0 };
        let Some(tag) = encode_payload(msg, &mut size) else { return };
        let Ok(len) = u32::try_from(size.len) else { return };
        if size.len.saturating_add(HEADER) > (isize::MAX as usize) - out.len() {
            return;
        }
        let start = out.len();
        out.extend_from_slice(&MAGIC);
        out.extend_from_slice(&len.to_le_bytes());
        out.push(tag);
        if encode_payload(msg, &mut Payload { out: Some(&mut *out), len: 0 }).is_none() {
            out.truncate(start);
        }
    }
}

// Measure and emit with the same layout. Every string, byte slice and item count is
// bounded by the measured payload length before any narrowed value reaches the wire.
struct Payload<'a> {
    out: Option<&'a mut Vec<u8>>,
    len: usize,
}

impl Payload<'_> {
    fn extend_from_slice(&mut self, bytes: &[u8]) using alloc: Alloc<'_> {
        if let Some(out) = &mut self.out {
            out.extend_from_slice(bytes);
        } else {
            self.len = self.len.saturating_add(bytes.len());
        }
    }

    fn push(&mut self, byte: u8) using alloc: Alloc<'_> {
        self.extend_from_slice(&[byte]);
    }
}

fn push_str(buf: &mut Payload<'_>, s: &str) using alloc: Alloc<'_> {
    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
}

fn encode_payload(msg: &Message<'_>, buf: &mut Payload<'_>) -> Option<u8> using alloc: Alloc<'_> {
    Some(match msg {
        Message::Hello { version, client_id } => {
            if *version != PROTOCOL_VERSION {
                return None;
            }
            buf.extend_from_slice(&version.to_le_bytes());
            push_str(buf, client_id.as_str());
            TAG_HELLO
        }
        Message::Welcome { version, remote_host, cwd } => {
            if *version != PROTOCOL_VERSION {
                return None;
            }
            buf.extend_from_slice(&version.to_le_bytes());
            push_str(buf, remote_host.as_str());
            push_str(buf, cwd.as_str());
            TAG_WELCOME
        }
        Message::Exec { job_id, command } => {
            buf.extend_from_slice(&job_id.to_le_bytes());
            push_str(buf, command.as_str());
            TAG_EXEC
        }
        Message::ExecOutput { job_id, is_stderr, chunk } => {
            buf.extend_from_slice(&job_id.to_le_bytes());
            buf.push(u8::from(*is_stderr));
            buf.extend_from_slice(&(chunk.len() as u32).to_le_bytes());
            buf.extend_from_slice(chunk);
            TAG_EXEC_OUTPUT
        }
        Message::ExecDone { job_id, exit_code, duration_ms } => {
            buf.extend_from_slice(&job_id.to_le_bytes());
            buf.extend_from_slice(&exit_code.to_le_bytes());
            buf.extend_from_slice(&duration_ms.to_le_bytes());
            TAG_EXEC_DONE
        }
        Message::Cancel { job_id } => {
            buf.extend_from_slice(&job_id.to_le_bytes());
            TAG_CANCEL
        }
        Message::CompleteReq { req_id, line, cursor } => {
            if !line.as_str().is_char_boundary(*cursor as usize) {
                return None;
            }
            buf.extend_from_slice(&req_id.to_le_bytes());
            push_str(buf, line.as_str());
            buf.extend_from_slice(&cursor.to_le_bytes());
            TAG_COMPLETE_REQ
        }
        Message::CompleteResp { req_id, items } => {
            if items.len() > MAX_ITEMS {
                return None;
            }
            buf.extend_from_slice(&req_id.to_le_bytes());
            buf.extend_from_slice(&(items.len() as u32).to_le_bytes());
            for item in items.iter() {
                push_str(buf, item.label.as_str());
                push_str(buf, item.detail.as_str());
                buf.push(u8::from(item.is_dir));
            }
            TAG_COMPLETE_RESP
        }
        Message::PromptQuery { req_id } => {
            buf.extend_from_slice(&req_id.to_le_bytes());
            TAG_PROMPT_QUERY
        }
        Message::PromptResp { req_id, summary } => {
            buf.extend_from_slice(&req_id.to_le_bytes());
            push_str(buf, summary.cwd.as_str());
            push_str(buf, summary.branch.as_str());
            buf.extend_from_slice(&summary.dirty_count.to_le_bytes());
            buf.extend_from_slice(&summary.stashed.to_le_bytes());
            TAG_PROMPT_RESP
        }
        Message::Ping { seq } => {
            buf.extend_from_slice(&seq.to_le_bytes());
            TAG_PING
        }
        Message::Pong { seq } => {
            buf.extend_from_slice(&seq.to_le_bytes());
            TAG_PONG
        }
    })
}

struct Cursor<'b> {
    data: &'b [u8],
}

impl<'b> Cursor<'b> {
    fn take(&mut self, n: usize) -> Result<&'b [u8], FrameError> {
        let (s, rest) = self.data.split_at_checked(n).ok_or(FrameError::Truncated)?;
        self.data = rest;
        Ok(s)
    }

    fn u8(&mut self) -> Result<u8, FrameError> {
        Ok(self.take(1)?[0])
    }

    fn flag(&mut self) -> Result<bool, FrameError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            2..=255 => Err(FrameError::Truncated),
        }
    }

    fn version(&mut self) -> Result<u16, FrameError> {
        let b = self.take(2)?;
        if u16::from_le_bytes([b[0], b[1]]) != PROTOCOL_VERSION {
            return Err(FrameError::BadMagic);
        }
        Ok(PROTOCOL_VERSION)
    }

    fn u32(&mut self) -> Result<u32, FrameError> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn i32(&mut self) -> Result<i32, FrameError> {
        let b = self.take(4)?;
        Ok(i32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn u64(&mut self) -> Result<u64, FrameError> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }

    fn string<'a>(&mut self) -> Result<Text<'a>, FrameError> using alloc: Alloc<'a> {
        let n = self.u32()? as usize;
        let b = self.take(n)?;
        let s = core::str::from_utf8(b).map_err(|_| FrameError::InvalidUtf8)?;
        Ok(Text::from_str(s))
    }
}

fn decode_payload<'a>(
    tag: u8,
    payload: &[u8],
) -> Result<Message<'a>, FrameError> using alloc: Alloc<'a> {
    let mut c = Cursor { data: payload };
    let message = match tag {
        TAG_HELLO => Ok(Message::Hello { version: c.version()?, client_id: c.string()? }),
        TAG_WELCOME => Ok(Message::Welcome {
            version: c.version()?,
            remote_host: c.string()?,
            cwd: c.string()?,
        }),
        TAG_EXEC => Ok(Message::Exec { job_id: c.u64()?, command: c.string()? }),
        TAG_EXEC_OUTPUT => {
            let job_id = c.u64()?;
            let is_stderr = c.flag()?;
            let len = c.u32()? as usize;
            let bytes = c.take(len)?;
            let chunk = List::guard(Vec::from_slice(bytes));
            Ok(Message::ExecOutput { job_id, is_stderr, chunk })
        }
        TAG_EXEC_DONE => Ok(Message::ExecDone {
            job_id: c.u64()?,
            exit_code: c.i32()?,
            duration_ms: c.u64()?,
        }),
        TAG_CANCEL => Ok(Message::Cancel { job_id: c.u64()? }),
        TAG_COMPLETE_REQ => {
            let req_id = c.u64()?;
            let line = c.string()?;
            let cursor = c.u32()?;
            if !line.as_str().is_char_boundary(cursor as usize) {
                return Err(FrameError::InvalidUtf8);
            }
            Ok(Message::CompleteReq { req_id, line, cursor })
        }
        TAG_COMPLETE_RESP => {
            let req_id = c.u64()?;
            let count = c.u32()? as usize;
            if count > MAX_ITEMS {
                return Err(FrameError::PayloadTooLarge { len: count, max: MAX_ITEMS });
            }
            // Each completion requires two length prefixes and a flag.
            if count > c.data.len() / 9 {
                return Err(FrameError::Truncated);
            }
            let mut items = List::guard(Vec::<RemoteCompletion<'a>>::with_capacity(count));
            for _ in 0..count {
                items.push(RemoteCompletion {
                    label: c.string()?,
                    detail: c.string()?,
                    is_dir: c.flag()?,
                });
            }
            Ok(Message::CompleteResp { req_id, items })
        }
        TAG_PROMPT_QUERY => Ok(Message::PromptQuery { req_id: c.u64()? }),
        TAG_PROMPT_RESP => Ok(Message::PromptResp {
            req_id: c.u64()?,
            summary: RemoteGitSummary {
                cwd: c.string()?,
                branch: c.string()?,
                dirty_count: c.u32()?,
                stashed: c.u32()?,
            },
        }),
        TAG_PING => Ok(Message::Ping { seq: c.u64()? }),
        TAG_PONG => Ok(Message::Pong { seq: c.u64()? }),
        other => Err(FrameError::UnknownTag(other)),
    }?;
    if !c.data.is_empty() {
        return Err(FrameError::Truncated);
    }
    Ok(message)
}
