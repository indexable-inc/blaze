//! The bytes of one message, sans IO: what [`encode`] lays out for `mach_msg` to send and what [`decode`] reads back
//! from a receive. Always a complex message (`MACH_MSGH_BITS_COMPLEX`, even with no ports), so one layout covers
//! every message:
//!
//! ```text
//! mach_msg_header_t      24 bytes  bits, size, remote (the destination, COPY_SEND), local 0, voucher 0, id
//! mach_msg_body_t         4 bytes  descriptor count n
//! mach_msg_port_desc_t   12 bytes  x n: name, pad, pad, disposition COPY_SEND, type PORT
//! u32 len                 4 bytes  the body's length
//! body                  len bytes, then zeros to a 4-byte boundary
//! ```
//!
//! A received message has the kernel's trailer after it, which [`decode`] ignores; port names in it are the
//! receiver's own, each one send right. [`decode`] borrows the body from the receive buffer and allocates nothing;
//! only a standalone receive copies it out.
#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, FixedVec, blaze_int::idx, cap::Vec};
use blaze_text::{Put, Show, Writes};

use crate::{MAX_BODY, MAX_PORTS, SendError};

/// The message id every harness message carries (`'hbrw'`), checked on receive.
pub const MSG_ID: i32 = 0x6862_7277;
const MSG_ID_WORD: u32 = u32::from_ne_bytes(MSG_ID.to_ne_bytes());

const HEADER: usize = 24;
const BODY_COUNT: usize = 4;
const PORT_DESC: usize = 12;
const LEN: usize = 4;
/// A receive's room for the kernel's trailer (the largest, mach_msg_mac_trailer_t, is 52 bytes).
const TRAILER: usize = 64;

const MACH_MSGH_BITS_COMPLEX: u32 = 0x8000_0000;
const MACH_MSG_TYPE_COPY_SEND: u8 = 19;
const MACH_MSG_TYPE_PORT_SEND: u8 = 17;
const MACH_MSG_PORT_DESCRIPTOR: u8 = 0;

fn pad4(n: usize) -> usize {
    (n + 3) & !3
}

/// The message to send to `dest` carrying `ports` (copied send rights) and `body`, as `u32`s so it is 4-aligned, in
/// `alloc` (one block, sized exactly; a refusal is the caller's to report).
pub fn encode(dest: u32, ports: &[u32], body: &[u8]) -> Result<Vec<u32>, SendError> using alloc: Alloc<'_> {
    let (words, _) = encode_for_send(dest, ports, body)?;
    Ok(words)
}

/// Give mach_msg the very same checked byte count written into the header.
pub(super) fn encode_for_send(dest: u32, ports: &[u32], body: &[u8]) -> Result<(Vec<u32>, u32), SendError>
using alloc: Alloc<'_> {
    // Public callers need not have gone through SendRight::send. Bound both
    // counts before padding, multiplying or narrowing to Mach's u32 fields.
    let too_big = SendError::TooBig { body: body.len(), ports: ports.len() };
    if ports.len() > MAX_PORTS || body.len() > MAX_BODY {
        return Err(too_big);
    }
    let size = HEADER + BODY_COUNT + PORT_DESC * ports.len() + LEN + pad4(body.len());
    let [Ok(wire_size), Ok(count), Ok(body_len)] = [size, ports.len(), body.len()].map(u32::try_from) else {
        return Err(too_big);
    };
    let mut words = Vec::try_with_capacity(size / 4).map_err(|why| SendError::NoMemory { why })?;
    let bits = u32::from(MACH_MSG_TYPE_COPY_SEND) | MACH_MSGH_BITS_COMPLEX;
    for w in [bits, wire_size, dest, 0, 0, MSG_ID_WORD, count] {
        words.push(w);
    }
    for &p in ports {
        words.push(p);
        words.push(0);
        // pad2 (u16), disposition (u8), type (u8), as the struct's bitfields lay out on a little-endian Mac.
        words.push(u32::from_ne_bytes([0, 0, MACH_MSG_TYPE_COPY_SEND, MACH_MSG_PORT_DESCRIPTOR]));
    }
    words.push(body_len);
    for chunk in body.chunks(4) {
        let mut bytes = [0u8; 4];
        for (dst, &src) in bytes.iter_mut().zip(chunk) {
            *dst = src;
        }
        words.push(u32::from_ne_bytes(bytes));
    }
    Ok((words, wire_size))
}

/// A decoded message: its body, borrowed from the bytes decoded, and the port names it carried (send rights the
/// caller now owns).
pub struct Decoded<'b> {
    pub body: &'b [u8],
    pub ports: FixedVec<u32, MAX_PORTS>,
}

/// Why received bytes are not a harness message, naming the field.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DecodeError {
    /// The bytes end before the word or byte at `at`.
    Short { at: usize },
    /// The header's id is `id`, not [`MSG_ID`].
    Id { id: u32 },
    /// The header lacks `MACH_MSGH_BITS_COMPLEX`.
    NotComplex,
    /// The receive header carries a reply or voucher right the protocol never uses.
    HeaderRights,
    /// The body count says `n` descriptors, over [`MAX_PORTS`].
    Descriptors { n: usize },
    /// Descriptor `i` is of type `kind`, not a port.
    NotPort { i: usize, kind: u8 },
    /// Descriptor `i` carries disposition `disposition`, not a send right.
    NotSend { i: usize, disposition: u8 },
    /// A null or dead port name cannot be adopted as a send right.
    InvalidName { i: usize, name: u32 },
    /// The body's length word says `len` bytes, past the message's `size` (or past [`MAX_BODY`]).
    BodyPast { len: usize, size: usize },
    /// The length word and alignment determine the entire message before the kernel trailer.
    Size { expected: usize, size: usize },
    /// The sender zeroes the final partial word.
    Padding { at: usize },
}

impl Show for DecodeError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Self::Short { at } => _ = out.str("cut short at byte ").int(at),
            Self::Id { id } => _ = out.str("its id is 0x").hex(id).str(", not harness's 0x").hex(MSG_ID_WORD),
            Self::NotComplex => _ = out.str("it is not a complex message"),
            Self::HeaderRights => _ = out.str("its header carries an unexpected reply or voucher right"),
            Self::Descriptors { n } => _ = out.str("it carries ").int(n).str(" descriptors, over ").int(MAX_PORTS),
            Self::NotPort { i, kind } => _ = out.str("descriptor ").int(i).str(" is of type ").int(kind).str(", not a port"),
            Self::NotSend { i, disposition } => {
                out.str("descriptor ").int(i).str(" carries disposition ").int(disposition).str(", not a send right");
            }
            Self::InvalidName { i, name } => _ = out.str("descriptor ").int(i).str(" has invalid port name ").int(name),
            Self::BodyPast { len, size } => {
                out.str("its body says ").int(len).str(" bytes, past the message's ").int(size);
            }
            Self::Size { expected, size } => _ = out.str("the padded message needs ").int(expected).str(" bytes, its header says ").int(size),
            Self::Padding { at } => _ = out.str("nonzero padding at byte ").int(at),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl core::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap` in tests: the same text.
impl core::fmt::Debug for DecodeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl core::error::Error for DecodeError {}

/// A buffer a receive fills: the largest message plus the trailer, 8-aligned, in the allocator it was made in.
pub struct RecvBuf(Vec<u64>);

impl<'a> DropWith<Alloc<'a>> for RecvBuf {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.0.drop_with(alloc);
    }
}

impl RecvBuf {
    pub const LEN: usize = HEADER + BODY_COUNT + PORT_DESC * MAX_PORTS + LEN + MAX_BODY + TRAILER;
    const WORDS: usize = (Self::LEN + 7) / 8;

    /// A zeroed buffer in `alloc` (one block of [`Self::LEN`] bytes, rounded up to words; a drain keeps one).
    pub fn new() -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self(Vec::try_from_elem(0, Self::WORDS)?))
    }

    pub fn as_mut_ptr(&mut self) -> *mut core::ffi::c_void {
        self.0.as_mut_ptr().cast()
    }

    fn bytes(&self) -> &[u8] {
        let words = self.0.as_slice();
        // SAFETY: this nonempty initialized slice has no padding. The byte
        // view spans exactly its allocation's live words and shares its borrow.
        unsafe { core::slice::from_raw_parts(words.as_ptr().cast(), core::mem::size_of_val(words)) }
    }

    /// The message the kernel wrote, or why it is not one of ours (naming the field). On an error the port names it
    /// carried are not handed back: the caller should treat the sender as broken.
    pub fn decode(&self) -> Result<Decoded<'_>, DecodeError> {
        let bytes = self.bytes();
        // After receive, only the local (destination) field may carry a disposition.
        // Check here because encode uses the remote field for the destination.
        let bits = word(bytes, 0)?;
        if bits & 0x001f_001f != 0 {
            return Err(DecodeError::HeaderRights);
        }
        decode(bytes)
    }
}

fn word(b: &[u8], at: usize) -> Result<u32, DecodeError> {
    let bytes = b.get(at..).and_then(|tail| tail.first_chunk::<4>()).ok_or(DecodeError::Short { at })?;
    Ok(u32::from_ne_bytes(*bytes))
}

fn byte(b: &[u8], at: usize) -> Result<u8, DecodeError> {
    b.get(at).copied().ok_or(DecodeError::Short { at })
}

/// Read a message laid out as [`encode`] does (the bytes from its header on). The body borrows from `b`.
pub fn decode(b: &[u8]) -> Result<Decoded<'_>, DecodeError> {
    let bits = word(b, 0)?;
    let size = idx(word(b, 4)?);
    let b = b.get(..size).ok_or(DecodeError::Short { at: size })?;
    let id = word(b, 20)?;
    if id != MSG_ID_WORD {
        return Err(DecodeError::Id { id });
    }
    if bits & MACH_MSGH_BITS_COMPLEX == 0 {
        return Err(DecodeError::NotComplex);
    }
    let n = idx(word(b, HEADER)?);
    if n > MAX_PORTS {
        return Err(DecodeError::Descriptors { n });
    }
    let mut ports = FixedVec::new();
    for i in 0..n {
        let at = HEADER + BODY_COUNT + PORT_DESC * i;
        let name = word(b, at)?;
        let kind = byte(b, at + 11)?;
        let disposition = byte(b, at + 10)?;
        if kind != MACH_MSG_PORT_DESCRIPTOR {
            return Err(DecodeError::NotPort { i, kind });
        }
        if disposition != MACH_MSG_TYPE_PORT_SEND {
            return Err(DecodeError::NotSend { i, disposition });
        }
        if name == crate::MACH_PORT_NULL || name == u32::MAX {
            return Err(DecodeError::InvalidName { i, name });
        }
        // n <= MAX_PORTS, the FixedVec's room, was checked above; a refusal would be that same count.
        if ports.try_push(name).is_err() {
            return Err(DecodeError::Descriptors { n });
        }
    }
    let at = HEADER + BODY_COUNT + PORT_DESC * n;
    let len = idx(word(b, at)?);
    if len > MAX_BODY || at + LEN + len > size {
        return Err(DecodeError::BodyPast { len, size });
    }
    let expected = at + LEN + pad4(len);
    if size != expected {
        return Err(DecodeError::Size { expected, size });
    }
    let end = at + LEN + len;
    let padding = b.get(end..).ok_or(DecodeError::BodyPast { len, size })?;
    if let Some(offset) = padding.iter().position(|&v| v != 0) {
        return Err(DecodeError::Padding { at: end + offset });
    }
    let body = b.get(at + LEN..end).ok_or(DecodeError::BodyPast { len, size })?;
    Ok(Decoded { body, ports })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::LinearGuard;

    /// What the kernel does to a sent message's descriptors on receive: COPY_SEND arrives as PORT_SEND, names renamed.
    fn as_received(sent: &[u32], names: &[u32]) -> Vec<u8> using alloc: Alloc<'_> {
        let mut b = Vec::with_capacity(sent.len() * 4);
        for w in sent {
            b.extend_from_slice(&w.to_ne_bytes());
        }
        for (i, &n) in names.iter().enumerate() {
            let at = HEADER + BODY_COUNT + PORT_DESC * i;
            b[at..at + 4].copy_from_slice(&n.to_ne_bytes());
            b[at + 10] = MACH_MSG_TYPE_PORT_SEND;
        }
        b
    }

    #[test]
    fn round_trips() -> Result<(), SendError> {
        let alloc = blaze_own::testing::heap().alloc();
        let long = [1u8; 1001];
        let cases: [(&[u32], &[u8]); 3] = [(&[], &[]), (&[5], b"x"), (&[7, 9, 11], &long)];
        for (ports, body) in cases {
            let (sent, size) = with alloc = alloc { encode_for_send(3, ports, body) }?;
            let sent = LinearGuard::new(sent, move |v: Vec<u32>| v.drop_with(alloc));
            let mut renamed: FixedVec<u32, MAX_PORTS> = FixedVec::new();
            for p in ports {
                assert!(renamed.push(p + 100).is_ok());
            }
            let received = with alloc = alloc { as_received(&sent, &renamed) };
            let received = LinearGuard::new(received, move |v: Vec<u8>| v.drop_with(alloc));
            assert_eq!(sent.len() * 4, idx(size));
            assert_eq!(word(&received, 4), Ok(size));
            assert_eq!(decode(&received).map(|d| (d.body, d.ports)), Ok((body, renamed)));
        }
        Ok(())
    }

    #[test]
    fn refuses_oversized_messages_before_allocating() {
        static LARGE: [u8; MAX_BODY + 1] = [0; MAX_BODY + 1];
        let alloc = blaze_own::testing::heap().alloc();
        let result = with alloc = alloc { encode(3, &[5; MAX_PORTS + 1], &[]) };
        let error = result.map(|words| words.drop_with(alloc));
        assert_eq!(error, Err(SendError::TooBig { body: 0, ports: MAX_PORTS + 1 }));
        let result = with alloc = alloc { encode(3, &[], &LARGE) };
        let error = result.map(|words| words.drop_with(alloc));
        assert_eq!(error, Err(SendError::TooBig { body: LARGE.len(), ports: 0 }));
    }

    #[test]
    fn refuses_null_and_dead_send_rights() -> Result<(), SendError> {
        let alloc = blaze_own::testing::heap().alloc();
        let sent = with alloc = alloc { encode(3, &[5], b"") }?;
        let sent = LinearGuard::new(sent, move |v: Vec<u32>| v.drop_with(alloc));
        for name in [crate::MACH_PORT_NULL, u32::MAX] {
            let bytes = with alloc = alloc { as_received(&sent, &[name]) };
            let bytes = LinearGuard::new(bytes, move |v: Vec<u8>| v.drop_with(alloc));
            assert_eq!(decode(&bytes).err(), Some(DecodeError::InvalidName { i: 0, name }));
        }
        Ok(())
    }

    #[test]
    fn padding_is_inside_the_message_and_the_trailer_is_outside() -> Result<(), SendError> {
        let alloc = blaze_own::testing::heap().alloc();
        let (sent, wire_size) = with alloc = alloc { encode_for_send(3, &[], b"hi") }?;
        let mut bytes = with alloc = alloc { as_received(&sent, &[]) };
        sent.drop_with(alloc);
        let expected = bytes.len();
        assert_eq!(idx(wire_size), expected);
        with alloc = alloc { bytes.extend_from_slice(&[0, 0, 0, 0, 8, 0, 0, 0]) };
        let mut b = LinearGuard::new(bytes, move |v: Vec<u8>| v.drop_with(alloc));
        assert_eq!(decode(&b).map(|d| d.body), Ok(b"hi".as_slice()));
        b[expected - 1] = 1;
        assert_eq!(decode(&b).err(), Some(DecodeError::Padding { at: expected - 1 }));
        b[expected - 1] = 0;
        for size in [wire_size - 1, wire_size + 4] {
            b[4..8].copy_from_slice(&size.to_ne_bytes());
            assert_eq!(decode(&b).err(), Some(DecodeError::Size { expected, size: idx(size) }));
        }
        Ok(())
    }

    #[test]
    fn refuses_what_is_not_ours() -> Result<(), SendError> {
        let alloc = blaze_own::testing::heap().alloc();
        let sent = with alloc = alloc { encode(3, &[], b"hi") }?;
        let bytes = with alloc = alloc { as_received(&sent, &[]) };
        let mut b = LinearGuard::new(bytes, move |v: Vec<u8>| v.drop_with(alloc));
        sent.drop_with(alloc);
        b[20] ^= 1;
        assert!(matches!(decode(&b), Err(DecodeError::Id { .. })));
        b[20] ^= 1;
        b[HEADER + BODY_COUNT] = 200;
        assert!(matches!(decode(&b), Err(DecodeError::BodyPast { len: 200, .. })));
        Ok(())
    }
}
