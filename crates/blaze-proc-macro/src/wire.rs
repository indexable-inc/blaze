//! The bytes of the pinned bridge's protocol (`library/proc_macro/src/bridge/rpc.rs`), read
//! and written by blaze's server as the client writes and reads them. Little-endian; a
//! `usize` is eight bytes on every target (a 64-bit client's `to_le_bytes`, a wasm32 module's
//! padded to `MAX_USIZE_SIZE`, of which it reads the first four); a handle is a nonzero `u32`; a string is its length then its bytes; `Option`'s
//! tag is `Some` 0 and `None` 1, `Result`'s `Ok` 0 and `Err` 1, `Bound`'s `Included` 0,
//! `Excluded` 1 and `Unbounded` 2, each a byte. [`protocol`](crate::protocol)'s tests hold
//! these to the pinned bridge's sources.

use core::ops::Bound;

use blaze_build_script::guarded::GuardedVec;
use blaze_format::cursor;

/// A request outside the bridge protocol supported by this server.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Malformed {
    /// A plain or raw name carrying the unsupported forced-keyword prefix.
    ForcedKeyword,
    /// Cut short in the named value.
    Short(&'static str),
    /// A malformed field, retaining its exact offset within the request.
    Field { what: &'static str, cause: cursor::Error },
    /// A count was not reserved in the reply at this offset.
    CountOffset { at: usize, len: usize },
    /// A tag the server cannot decode or represent.
    Tag(&'static str, u8),
    /// The handle 0, which no handle is.
    ZeroHandle,
    /// A string that is not UTF-8.
    NotUtf8,
}

impl core::fmt::Display for Malformed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Malformed::Short(what) => write!(f, "a request cut short in {what}, which the pinned bridge never sends"),
            Malformed::Field { what, cause } => write!(f, "{what} {cause}"),
            Malformed::CountOffset { at, len } => write!(f, "no eight-byte count at byte {at} in a {len}-byte reply"),
            Malformed::Tag(what, value) => write!(f, "{what} {value}, which the server does not support"),
            Malformed::ForcedKeyword => f.write_str("a forced keyword in a macro identifier"),
            Malformed::ZeroHandle => f.write_str("the handle 0, which no handle is"),
            Malformed::NotUtf8 => f.write_str("a string that is not UTF-8"),
        }
    }
}

/// A request, read from its start.
pub(crate) struct Reader<'a> {
    bytes: cursor::Reader<'a>,
}

impl<'a> Reader<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> Reader<'a> {
        Reader { bytes: cursor::Reader::new(bytes) }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.bytes.is_done()
    }

    pub(crate) fn u8(&mut self) -> Result<u8, Malformed> {
        self.bytes.u8().map_err(|cause| Malformed::Field { what: "a byte", cause })
    }

    fn flag(&mut self, what: &'static str) -> Result<bool, Malformed> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(Malformed::Tag(what, other)),
        }
    }

    pub(crate) fn bool(&mut self) -> Result<bool, Malformed> {
        self.flag("the bool")
    }

    pub(crate) fn u32(&mut self) -> Result<u32, Malformed> {
        self.bytes.u32().map_err(|cause| Malformed::Field { what: "a u32", cause })
    }

    pub(crate) fn usize(&mut self) -> Result<u64, Malformed> {
        self.bytes.u64().map_err(|cause| Malformed::Field { what: "a usize", cause })
    }

    pub(crate) fn handle(&mut self) -> Result<u32, Malformed> {
        match self.u32()? {
            0 => Err(Malformed::ZeroHandle),
            handle => Ok(handle),
        }
    }

    pub(crate) fn str(&mut self) -> Result<&'a str, Malformed> {
        self.bytes.str_u64().map_err(|cause| Malformed::Field { what: "a string", cause })
    }

    /// The tag of an `Option`: whether it is `Some`.
    pub(crate) fn some(&mut self) -> Result<bool, Malformed> {
        Ok(!self.flag("the Option tag")?)
    }

    pub(crate) fn bound(&mut self) -> Result<Bound<u64>, Malformed> {
        match self.u8()? {
            0 => Ok(Bound::Included(self.usize()?)),
            1 => Ok(Bound::Excluded(self.usize()?)),
            2 => Ok(Bound::Unbounded),
            other => Err(Malformed::Tag("the Bound tag", other)),
        }
    }

    /// The length of a `Vec`.
    pub(crate) fn count(&mut self) -> Result<usize, Malformed> {
        // Each element is at least a byte: a length past the bytes left is no request.
        self.bytes.count_u64(1).map_err(|cause| Malformed::Field { what: "a list", cause })
    }
}

/// A reply, written into a buffer the server reuses.
pub(crate) struct Writer<'s, 'a> {
    pub(crate) out: &'s mut GuardedVec<'a, u8>,
}

impl Writer<'_, '_> {
    /// Writes `value` over the `usize` written at `at`: a count known only once what it
    /// counts is written.
    pub(crate) fn set_usize(&mut self, at: usize, value: u64) -> Result<(), Malformed> {
        let len = self.out.len();
        let slot = self.out.get_mut(at..).and_then(|tail| tail.get_mut(..8))
            .ok_or(Malformed::CountOffset { at, len })?;
        slot.copy_from_slice(&value.to_le_bytes());
        Ok(())
    }

    pub(crate) fn u8(&mut self, value: u8) {
        self.out.push(value);
    }

    pub(crate) fn bool(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    pub(crate) fn u32(&mut self, value: u32) {
        self.out.extend_from_slice(&value.to_le_bytes());
    }

    /// `value` in eight bytes; a wasm32 client reads the low four, and the server never writes
    /// it a length past them (each is of what the client sent or a stream in its memory).
    pub(crate) fn usize(&mut self, value: u64) {
        self.out.extend_from_slice(&value.to_le_bytes());
    }

    pub(crate) fn handle(&mut self, handle: u32) {
        self.u32(handle);
    }

    pub(crate) fn str(&mut self, value: &str) {
        self.usize(crate::wire_len(value.len()));
        self.out.extend_from_slice(value.as_bytes());
    }

    pub(crate) fn some(&mut self, some: bool) {
        self.bool(!some);
    }

    pub(crate) fn ok(&mut self, ok: bool) {
        self.bool(!ok);
    }
}

#[cfg(test)]
mod tests {
    use super::{Bound, GuardedVec, Reader, Writer};

    #[test]
    fn what_is_written_is_read_back_in_the_bridges_encoding() {
        let mut out = GuardedVec::new_in(blaze_own::Alloc::global());
        let mut w = Writer { out: &mut out };
        w.u8(7);
        w.bool(true);
        w.handle(3);
        w.usize(1 << 40);
        w.str("héllo");
        w.some(false);
        w.some(true);
        w.ok(false);
        // `Option::Some` is tag 0, as `compound_traits!(enum Option<T> { Some(t), None })` makes it.
        assert_eq!(&out[out.len() - 3..], &[1, 0, 1]);
        let mut r = Reader::new(&out);
        assert_eq!(r.u8(), Ok(7));
        assert_eq!(r.bool(), Ok(true));
        assert_eq!(r.handle(), Ok(3));
        assert_eq!(r.usize(), Ok(1 << 40));
        assert_eq!(r.str(), Ok("héllo"));
        assert_eq!(r.some(), Ok(false));
        assert_eq!(r.some(), Ok(true));
        assert_eq!(r.u8(), Ok(1));
        assert!(r.is_empty());
    }

    #[test]
    fn a_request_cut_short_or_out_of_range_is_refused() {
        assert!(Reader::new(&[1, 2]).u32().is_err());
        assert!(Reader::new(&[0, 0, 0, 0]).handle().is_err());
        assert!(Reader::new(&[2]).bool().is_err());
        assert!(Reader::new(&[3]).bound().is_err());
        let mut long = 100u64.to_le_bytes().to_vec();
        long.push(0);
        assert!(Reader::new(&long).count().is_err());
        assert!(Reader::new(&long).str().is_err());
    }

    #[test]
    fn bounds_are_read_in_the_bridges_order() {
        let mut out = vec![0];
        out.extend_from_slice(&5u64.to_le_bytes());
        out.push(1);
        out.extend_from_slice(&9u64.to_le_bytes());
        out.push(2);
        let mut r = Reader::new(&out);
        assert_eq!(r.bound(), Ok(Bound::Included(5)));
        assert_eq!(r.bound(), Ok(Bound::Excluded(9)));
        assert_eq!(r.bound(), Ok(Bound::Unbounded));
    }

    /// Every client writes a `usize`, and so a string's length, in eight bytes: the pinned
    /// bridge pads a wasm32 one (`MAX_USIZE_SIZE`), as the request a wasm32 module sent for
    /// `TokenStream::from_str("42")` shows.
    #[test]
    fn a_usize_is_eight_bytes_from_every_client_and_a_count_is_patched_in_place() {
        let mut out = GuardedVec::new_in(blaze_own::Alloc::global());
        let mut w = Writer { out: &mut out };
        w.usize(0);
        w.str("42");
        assert_eq!(w.set_usize(0, 9), Ok(()));
        assert_eq!(out.as_slice(), &[9, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, b'4', b'2']);
        let mut r = Reader::new(&[2, 0, 0, 0, 0, 0, 0, 0, 0x34, 0x32]);
        assert_eq!(r.str(), Ok("42"));
        assert!(r.is_empty());
    }
}
