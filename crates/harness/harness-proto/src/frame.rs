//! The socket's frames: `[type u8][len u32 BE][payload]`. Three types, each refused anywhere it does not belong:
//!
//! | type | payload | direction |
//! | --- | --- | --- |
//! | [`T_DATA`] (2) | raw terminal bytes | PTY output to an attached client, keyboard input to the daemon |
//! | [`T_CBOR`] (6) | one [`crate::msg::Up`] or [`crate::msg::Down`] | both |
//! | [`T_EVENT`] (7) | one chat [`crate::event::Event`] | daemon to a chat attach; also every record of a chat log |
//!
//! The JSON protocol before schema 1 used types 1, 3 and 4; [`check`] refuses them by name.
//!
//! [`frame`] encodes a complete frame. A stream driver checks a header with [`check`] before reading the
//! payload. Buffered readers use [`split`] to consume one complete frame at a time.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::AllocFailure;
use blaze_text::{Put, PutDisplay, Show, Writes};

/// Owned wire data can cross a thread boundary or outlive a suspended write.
pub type Bytes<A> = crate::OwnedVec<u8, A>;

/// Raw terminal bytes.
pub const T_DATA: u8 = 2;
/// A deterministic-CBOR message: [`crate::msg::Up`] from a client, [`crate::msg::Down`] from the daemon.
pub const T_CBOR: u8 = 6;
/// A deterministic-CBOR chat event, the same bytes as its record in the chat's log.
pub const T_EVENT: u8 = 7;

/// A frame's header: its type and its payload's length.
pub const HEAD: usize = 5;

/// The largest payload either side accepts.
pub const MAX_FRAME: usize = 64 << 20;

/// Why a header is refused.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FrameError {
    /// A type of the JSON protocol harness spoke before schema 1 (1, 3 or 4): the other side is older.
    JsonProtocol { t: u8 },
    /// A type this schema does not have.
    UnknownType { t: u8 },
    /// A payload past [`MAX_FRAME`].
    TooLong { len: usize },
    /// The allocator refused an otherwise valid frame.
    Allocation(AllocFailure),
}

impl Show for FrameError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Self::Allocation(error) => _ = out.put_display(&error),
            Self::JsonProtocol { t } => {
                out.str("frame type ")
                    .int(t)
                    .str(" is the JSON protocol harness spoke before schema ")
                    .int(crate::SCHEMA)
                    .str("; this side speaks only deterministic CBOR (types ")
                    .int(T_CBOR)
                    .str(" and ")
                    .int(T_EVENT)
                    .str(", and ")
                    .int(T_DATA)
                    .str(" for terminal bytes): update the other side");
            }
            Self::UnknownType { t } => _ = out.str("frame type ").int(t).str(" is not in harness schema ").int(crate::SCHEMA),
            Self::TooLong { len } => {
                out.str("a frame of ").int(len).str(" bytes is past the ").int(MAX_FRAME).str("-byte limit");
            }
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl core::fmt::Display for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For test failures: the same text.
impl core::fmt::Debug for FrameError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl core::error::Error for FrameError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Allocation(error) => Some(error),
            Self::JsonProtocol { .. } | Self::UnknownType { .. } | Self::TooLong { .. } => None,
        }
    }
}

/// Encode a frame, checking the size before allocating.
///
/// # Errors
/// A header [`check`] refuses, or the allocator's failure to reserve the complete frame.
pub fn frame<A: Allocator>(t: u8, payload: &[u8], alloc: A) -> Result<Bytes<A>, FrameError> {
    let header = head(t, payload.len());
    if payload.len() > MAX_FRAME {
        return Err(FrameError::TooLong { len: payload.len() });
    }
    check(&header)?;
    let total = HEAD.checked_add(payload.len()).ok_or(FrameError::TooLong { len: payload.len() })?;
    let mut bytes = Bytes::try_with_capacity_in(total, alloc).map_err(FrameError::Allocation)?;
    bytes.try_extend_from_slice(&header).map_err(FrameError::Allocation)?;
    bytes.try_extend_from_slice(payload).map_err(FrameError::Allocation)?;
    Ok(bytes)
}

/// A frame's header. Saturate lengths wider than the wire field so [`check`] rejects every oversized frame.
#[must_use]
pub fn head(t: u8, len: usize) -> [u8; HEAD] {
    let [a, b, c, d] = u32::try_from(len).unwrap_or(u32::MAX).to_be_bytes();
    [t, a, b, c, d]
}

/// A header's type and payload length, or why it is refused.
///
/// # Errors
/// A type this schema does not have (naming the JSON protocol's), or a length past the limit.
pub fn check(h: &[u8; HEAD]) -> Result<(u8, usize), FrameError> {
    let [t, a, b, c, d] = *h;
    match t {
        T_DATA | T_CBOR | T_EVENT => {}
        t @ (1 | 3 | 4) => return Err(FrameError::JsonProtocol { t }),
        t => return Err(FrameError::UnknownType { t }),
    }
    let len = bstd::int::idx(u32::from_be_bytes([a, b, c, d]));
    if len > MAX_FRAME {
        return Err(FrameError::TooLong { len });
    }
    Ok((t, len))
}

/// The first whole frame in `buf`: its type, its payload, and how many bytes it took; `Ok(None)` while `buf` holds only
/// part of one (a driver reads more; a stream that ends here ended mid-frame unless `buf` is empty).
///
/// # Errors
/// A header [`check`] refuses.
pub fn split(buf: &[u8]) -> Result<Option<(u8, &[u8], usize)>, FrameError> {
    let Some(header) = buf.get(..HEAD) else { return Ok(None) };
    let mut h = [0; HEAD];
    h.copy_from_slice(header);
    let (t, len) = check(&h)?;
    let Some(end) = HEAD.checked_add(len) else {
        return Err(FrameError::TooLong { len });
    };
    Ok(buf.get(HEAD..end).map(|p| (t, p, end)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::{Counting, FailAt, TestHeap};

    #[test]
    fn validate_before_allocation_and_release_after_retry() -> Result<(), FrameError> {
        let counting = Counting::new(TestHeap);
        let failing = FailAt::at(&counting, 0);
        assert_eq!(frame(3, b"", &failing), Err(FrameError::JsonProtocol { t: 3 }));
        assert_eq!(failing.seen(), 0);
        assert!(matches!(frame(T_DATA, b"x", &failing), Err(FrameError::Allocation(AllocFailure::Refused { .. }))));
        let retry = frame(T_DATA, b"x", &failing)?;
        assert_eq!(split(retry.as_slice()), Ok(Some((T_DATA, &b"x"[..], HEAD + 1))));
        drop(retry);
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn a_frame_splits_back_and_old_types_are_named() -> Result<(), FrameError> {
        let frame = frame(T_CBOR, b"abc", TestHeap)?;
        let f = frame.as_slice();
        assert_eq!(f, [6, 0, 0, 0, 3, b'a', b'b', b'c']);
        assert_eq!(split(&f[..4]), Ok(None), "a header in part is not a frame yet");
        assert_eq!(split(&f[..7]), Ok(None), "a payload in part is not a frame yet");
        assert_eq!(split(f), Ok(Some((T_CBOR, &b"abc"[..], 8))));
        assert_eq!(split(&[3, 0, 0, 0, 0]), Err(FrameError::JsonProtocol { t: 3 }));
        assert_eq!(split(&[9, 0, 0, 0, 0]), Err(FrameError::UnknownType { t: 9 }));
        assert_eq!(split(&[2, 0xff, 0xff, 0xff, 0xff]), Err(FrameError::TooLong { len: 0xffff_ffff }));
        Ok(())
    }

    #[test]
    fn boundary_lengths_are_checked_without_allocating() {
        let max = head(T_CBOR, MAX_FRAME);
        assert_eq!(check(&max), Ok((T_CBOR, MAX_FRAME)));
        let over = head(T_CBOR, MAX_FRAME + 1);
        assert_eq!(check(&over), Err(FrameError::TooLong { len: MAX_FRAME + 1 }));
        assert_eq!(split(&over), Err(FrameError::TooLong { len: MAX_FRAME + 1 }));
        let huge = head(T_EVENT, usize::MAX);
        assert_eq!(check(&huge), Err(FrameError::TooLong { len: bstd::int::idx(u32::MAX) }));
        assert_eq!(split(&huge), Err(FrameError::TooLong { len: bstd::int::idx(u32::MAX) }));
    }
}
