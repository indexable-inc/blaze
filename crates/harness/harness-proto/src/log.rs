//! A chat's log, `objects/<id>/chat`: [`MAGIC`], then one [`crate::frame::T_EVENT`] frame per event, exactly the bytes
//! the socket carried, appended and never rewritten. Reading it back ([`read`]) gives each record's number (from 1), its
//! frame's bytes and its event. A frame whose header is whole but whose payload is short is the torn write a crash
//! mid-append leaves: it can only be the last, [`Log::torn`] says where it starts, and the daemon cuts it off before it
//! appends again (so the next frame is reachable). A whole frame whose payload does not decode is reported and skipped;
//! the records after it stand.
#![blaze::sans_io]

use core::alloc::Allocator;

use crate::OwnedVec;
use blaze_text::{Put, PutDisplay, Show, Writes};

use crate::event::Event;
use crate::frame::{self, T_EVENT};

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
    pub records: OwnedVec<Record<'a, A>, A>,
    /// Where a frame the log ends inside of starts, and how many bytes of it are there.
    pub torn: Option<(usize, usize)>,
    /// The log's length up to its last whole frame (where an append must start).
    pub end: usize,
}

/// How many of a foreign file's first bytes [`LogError::Unknown`] keeps to name it.
pub const SHOWN: usize = 16;

/// Why a log cannot be read or migrated.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LogError {
    /// A record list, migration plan or output buffer could not grow.
    Allocation(blaze_own::AllocFailure),
    /// A converted record could not be framed.
    Frame(frame::FrameError),
    /// The NDJSON log of before schema 1 (the daemon converts these at start: [`crate::migrate`]).
    Ndjson,
    /// Anything else: its first bytes (`len` of them, at most [`SHOWN`]), to name it.
    Unknown { head: [u8; SHOWN], len: u8 },
}

impl Show for LogError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Allocation(e) => _ = out.put_display(e),
            Self::Frame(e) => e.show(out),
            Self::Ndjson => {
                out.str("an NDJSON chat log from before harness schema 1 (the daemon converts these when it starts)");
            }
            Self::Unknown { head, len } => {
                out.str("not a harness chat log (it starts ");
                quoted(head.get(..usize::from(*len)).unwrap_or(head), out);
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
impl core::fmt::Display for LogError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap_err` in tests: the same text.
impl core::fmt::Debug for LogError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl core::error::Error for LogError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Allocation(e) => Some(e),
            Self::Frame(e) => Some(e),
            Self::Ndjson | Self::Unknown { .. } => None,
        }
    }
}

/// Whether a log needs its [`MAGIC`] written: it is empty, or a crash cut it inside the magic.
#[must_use]
pub fn unstarted(bytes: &[u8]) -> bool {
    bytes.len() < MAGIC.len() && MAGIC.starts_with(bytes)
}

/// A log's records, each event read into `alloc`.
///
/// # Errors
/// Bytes that do not start with [`MAGIC`] (an empty or [`unstarted`] log is an empty one), or record storage refused.
pub fn read<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<Log<'_, A>, LogError> {
    if unstarted(bytes) {
        return Ok(Log { records: OwnedVec::new_in(alloc), torn: None, end: bytes.len() });
    }
    let Some(mut rest) = bytes.strip_prefix(MAGIC) else {
        let first = bytes.iter().copied().find(|b| !b.is_ascii_whitespace());
        return Err(if first == Some(b'{') {
            LogError::Ndjson
        } else {
            let mut head = [0u8; SHOWN];
            let mut len = 0u8;
            for (slot, byte) in head.iter_mut().zip(bytes) {
                *slot = *byte;
                len = len.saturating_add(1);
            }
            LogError::Unknown { head, len }
        });
    };
    let mut at = MAGIC.len();
    let mut records = OwnedVec::new_in(alloc);
    let mut torn = None;
    while !rest.is_empty() {
        let Some(n) = records.len().checked_add(1) else {
            torn = Some((at, rest.len()));
            break;
        };
        // Recovery stops at the first incomplete or invalid event boundary.
        let Ok(Some((T_EVENT, payload, used))) = frame::split(rest) else {
            torn = Some((at, rest.len()));
            break;
        };
        let (Some(frame), Some(remaining)) = (rest.get(..used), rest.get(used..)) else {
            torn = Some((at, rest.len()));
            break;
        };
        let Some(next_at) = at.checked_add(used) else {
            torn = Some((at, rest.len()));
            break;
        };
        let event = crate::cbor::decode::<Event<A>, A>(payload, alloc);
        records.try_push(Record { n, frame, event }).map_err(|refused| LogError::Allocation(refused.why))?;
        at = next_at;
        rest = remaining;
    }
    Ok(Log { records, torn, end: at })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::event::Body;
    use blaze_own::testing::{TestHeap, heap};
    use blaze_own::{DropWith, LinearGuard, String, cap};

    #[test]
    fn records_and_a_torn_tail() -> Result<(), LogError> {
        let h = TestHeap;
        let a = Event { ts: 1, body: Body::User { text: String::from_str_in("hi", h), images: OwnedVec::new_in(h) } }.frame(h).map_err(LogError::Frame)?;
        let b = Event::<TestHeap> { ts: 2, body: Body::Busy { busy: true } }.frame(h).map_err(LogError::Frame)?;
        let alloc = heap().alloc();
        let mut log = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            log.extend_from_slice(MAGIC);
            log.extend_from_slice(a.as_slice());
            log.extend_from_slice(b.as_slice());
        };
        let log = log.as_slice();
        let whole = read(log, h)?;
        assert_eq!((whole.records.len(), whole.torn, whole.end), (2, None, log.len()));
        assert_eq!(whole.records.get(1).map(|r| r.frame), Some(b.as_slice()));
        let cut = &log[..log.len() - 1];
        let torn = read(cut, h)?;
        assert_eq!(
            (torn.records.len(), torn.torn, torn.end),
            (1, Some((MAGIC.len() + a.len(), b.len() - 1)), MAGIC.len() + a.len())
        );
        assert_eq!(read(b"{\"ev\":\"user\"}\n", h).err(), Some(LogError::Ndjson));
        assert!(read(&MAGIC[..4], h)?.records.is_empty());
        Ok(())
    }

    #[test]
    fn corrupt_frame_types_oversized_tail_and_bad_cbor_are_contained() -> Result<(), LogError> {
        let h = TestHeap;
        let ok = Event::<TestHeap> { ts: 1, body: Body::Busy { busy: true } }.frame(h).map_err(LogError::Frame)?;
        let bad_cbor = frame::frame(T_EVENT, &[0xff], h).map_err(LogError::Frame)?;
        let wrong_type = frame::frame(frame::T_DATA, b"raw", h).map_err(LogError::Frame)?;

        // Bad CBOR payload inside a valid T_EVENT frame is reported while the record after it stands.
        let mut with_bad_cbor = OwnedVec::new_in(h);
        with_bad_cbor.extend_from_slice(MAGIC);
        with_bad_cbor.extend_from_slice(bad_cbor.as_slice());
        with_bad_cbor.extend_from_slice(ok.as_slice());
        let parsed = read(with_bad_cbor.as_slice(), h)?;
        assert_eq!(parsed.records.len(), 2);
        assert!(parsed.records.first().is_some_and(|r| r.event.is_err()));
        assert!(parsed.records.get(1).is_some_and(|r| r.event.is_ok()));
        assert_eq!(parsed.torn, None);

        // Non-event frame type or oversized header stops recovery at that boundary as torn.
        let mut with_wrong_type = OwnedVec::new_in(h);
        with_wrong_type.extend_from_slice(MAGIC);
        with_wrong_type.extend_from_slice(ok.as_slice());
        with_wrong_type.extend_from_slice(wrong_type.as_slice());
        let parsed = read(with_wrong_type.as_slice(), h)?;
        assert_eq!(parsed.records.len(), 1);
        assert_eq!(parsed.torn, Some((MAGIC.len() + ok.len(), wrong_type.len())));

        let mut with_oversized = OwnedVec::new_in(h);
        with_oversized.extend_from_slice(MAGIC);
        with_oversized.extend_from_slice(ok.as_slice());
        with_oversized.extend_from_slice(&[T_EVENT, 0xff, 0xff, 0xff, 0xff]);
        let parsed = read(with_oversized.as_slice(), h)?;
        assert_eq!(parsed.records.len(), 1);
        assert_eq!(parsed.torn, Some((MAGIC.len() + ok.len(), frame::HEAD)));
        Ok(())
    }
}
