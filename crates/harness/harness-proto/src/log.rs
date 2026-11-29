//! A chat's log, `objects/<id>/chat`: [`MAGIC`], then one [`crate::frame::T_EVENT`] frame per event, exactly the bytes
//! the socket carried, appended and never rewritten. Reading it back ([`read`]) gives each record's number (from 1), its
//! frame's bytes and its event. A frame whose header is whole but whose payload is short is the torn write a crash
//! mid-append leaves: it can only be the last, [`Log::torn`] says where it starts, and the daemon cuts it off before it
//! appends again (so the next frame is reachable). A whole frame whose payload does not decode is reported and skipped;
//! the records after it stand.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::Vec;
use blaze_text::{Put, Show, Writes};

use crate::event::Event;
use crate::frame::{HEAD, T_EVENT};

/// The first bytes of every chat log: its format and the schema it holds.
pub const MAGIC: &[u8] = b"harness-chat/1\n";

/// One record of a log.
pub struct Record<'a, A: Allocator> {
    /// Its place in the log, from 1.
    pub n: usize,
    /// Its frame's bytes (header and payload), as written.
    pub frame: &'a [u8],
    /// Its event, or why its payload is not one.
    pub event: Result<Event<A>, crate::cbor::Error<A>>,
}

/// A log's records, and the torn tail if a crash left one.
pub struct Log<'a, A: Allocator> {
    pub records: Vec<Record<'a, A>, A>,
    /// Where a frame the log ends inside of starts, and how many bytes of it are there.
    pub torn: Option<(usize, usize)>,
    /// The log's length up to its last whole frame (where an append must start).
    pub end: usize,
}

/// How many of a foreign file's first bytes [`NotALog::Unknown`] keeps to name it.
pub const SHOWN: usize = 16;

/// Why bytes are not a chat log of this schema.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NotALog {
    /// The NDJSON log of before schema 1 (the daemon converts these at start: [`crate::migrate`]).
    Ndjson,
    /// Anything else: its first bytes (`len` of them, at most [`SHOWN`]), to name it.
    Unknown { head: [u8; SHOWN], len: u8 },
}

impl Show for NotALog {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Ndjson => {
                out.str("an NDJSON chat log from before harness schema 1 (the daemon converts these when it starts)");
            }
            Self::Unknown { head, len } => {
                out.str("not a harness chat log (it starts ");
                quoted(&head[..usize::from(*len)], out);
                out.str(", not ");
                quoted(MAGIC, out);
                out.str(")");
            }
        }
    }
}

/// `bytes` as a quoted literal, each run that is not UTF-8 as U+FFFD (as `String::from_utf8_lossy` read it before).
fn quoted<P: Put + ?Sized>(bytes: &[u8], out: &mut P) {
    out.byte(b'"');
    for chunk in bytes.utf8_chunks() {
        // `{:?}`'s escapes for what a file's first bytes hold (quotes, backslashes, controls).
        for c in chunk.valid().chars() {
            match c {
                '"' => _ = out.str("\\\""),
                '\\' => _ = out.str("\\\\"),
                '\n' => _ = out.str("\\n"),
                '\r' => _ = out.str("\\r"),
                '\t' => _ = out.str("\\t"),
                c if c.is_control() => _ = out.str("\\u{").hex(u32::from(c)).str("}"),
                c => _ = out.char(c),
            }
        }
        if !chunk.invalid().is_empty() {
            out.char('\u{FFFD}');
        }
    }
    out.byte(b'"');
}

/// The bridge `{}` needs; the text is [`Show`]'s.
impl core::fmt::Display for NotALog {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap_err` in tests: the same text.
impl core::fmt::Debug for NotALog {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl core::error::Error for NotALog {}

/// Whether a log needs its [`MAGIC`] written: it is empty, or a crash cut it inside the magic.
#[must_use]
pub fn unstarted(bytes: &[u8]) -> bool {
    bytes.len() < MAGIC.len() && MAGIC.starts_with(bytes)
}

/// A log's records, each event read into `alloc`.
///
/// # Errors
/// Bytes that do not start with [`MAGIC`] (an empty or [`unstarted`] log is an empty one).
pub fn read<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<Log<'_, A>, NotALog> {
    if unstarted(bytes) {
        return Ok(Log { records: Vec::new_in(alloc), torn: None, end: bytes.len() });
    }
    let Some(mut rest) = bytes.strip_prefix(MAGIC) else {
        let first = bytes.iter().copied().find(|b| !b.is_ascii_whitespace());
        return Err(if first == Some(b'{') {
            NotALog::Ndjson
        } else {
            let len = bytes.len().min(SHOWN);
            let mut head = [0u8; SHOWN];
            head[..len].copy_from_slice(&bytes[..len]);
            // At most SHOWN (16), so it fits.
            NotALog::Unknown { head, len: len as u8 }
        });
    };
    let mut at = MAGIC.len();
    let mut records = Vec::new_in(alloc);
    let mut torn = None;
    while !rest.is_empty() {
        let n = records.len() + 1;
        let Some(h) = rest.first_chunk::<HEAD>() else {
            torn = Some((at, rest.len()));
            break;
        };
        let len = u32::from_be_bytes([h[1], h[2], h[3], h[4]]) as usize;
        if h[0] != T_EVENT || len > crate::frame::MAX_FRAME {
            // Not a frame boundary: nothing after it can be found. Only a torn header can look like this (a crash
            // never writes bytes that are not a frame's), so it is the tail.
            torn = Some((at, rest.len()));
            break;
        }
        let Some(frame) = rest.get(..HEAD + len) else {
            torn = Some((at, rest.len()));
            break;
        };
        let event = crate::cbor::decode::<Event<A>, A>(&frame[HEAD..], alloc);
        records.push(Record { n, frame, event });
        at += frame.len();
        rest = &rest[frame.len()..];
    }
    Ok(Log { records, torn, end: at })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::event::Body;
    use blaze_own::String;
    use blaze_own::testing::TestHeap;

    #[test]
    fn records_and_a_torn_tail() {
        let h = TestHeap;
        let a = Event { ts: 1, body: Body::User { text: String::from_str_in("hi", h), images: Vec::new_in(h) } }.frame(h);
        let b = Event::<TestHeap> { ts: 2, body: Body::Busy { busy: true } }.frame(h);
        let mut log = Vec::new_in(h);
        log.extend_from_slice(MAGIC);
        log.extend_from_slice(&a);
        log.extend_from_slice(&b);
        let whole = read(&log, h).unwrap();
        assert_eq!((whole.records.len(), whole.torn, whole.end), (2, None, log.len()));
        assert_eq!(whole.records[1].frame, &b[..]);
        let cut = &log[..log.len() - 1];
        let torn = read(cut, h).unwrap();
        assert_eq!(
            (torn.records.len(), torn.torn, torn.end),
            (1, Some((MAGIC.len() + a.len(), b.len() - 1)), MAGIC.len() + a.len())
        );
        assert_eq!(read(b"{\"ev\":\"user\"}\n", h).err(), Some(NotALog::Ndjson));
        assert!(read(&MAGIC[..4], h).unwrap().records.is_empty());
    }
}
