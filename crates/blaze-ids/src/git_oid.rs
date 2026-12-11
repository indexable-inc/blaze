//! Git's object id: the SHA-1 of an object's kind, length and bytes. A name, never a proof
//! (see blaze-sha1's crate doc).

use core::fmt;

/// An object id.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Oid(pub [u8; 20]);

impl Oid {
    /// Forty lower- or upper-case hex digits.
    pub fn parse_hex(hex: &[u8]) -> Option<Oid> {
        blaze_hex::decode_array(hex).ok().map(Oid)
    }

    /// Its forty lower-case hex digits.
    pub fn hex(&self) -> [u8; 40] {
        blaze_hex::encode_array(&self.0)
    }
}

impl fmt::Display for Oid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_hex::Hex(&self.0), f)
    }
}

impl fmt::Debug for Oid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Oid({self})")
    }
}
