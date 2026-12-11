//! Git's object id: the SHA-1 of an object's kind, length and bytes. A name, never a proof
//! (see blaze-sha1's crate doc).

#![blaze::sans_io]

use core::fmt;

#[cfg(feature = "fetch")]
use blaze_sha1::Sha1;

/// An object id.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Oid(pub [u8; 20]);

/// An object's kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Commit,
    Tree,
    Blob,
    Tag,
}

impl Kind {
    pub const fn name(self) -> &'static str {
        match self {
            Kind::Commit => "commit",
            Kind::Tree => "tree",
            Kind::Blob => "blob",
            Kind::Tag => "tag",
        }
    }

    /// The kind of a pack entry's type number, if it is one of the four.
    #[cfg(feature = "fetch")]
    pub(crate) const fn of_pack(number: u8) -> Option<Kind> {
        match number {
            1 => Some(Kind::Commit),
            2 => Some(Kind::Tree),
            3 => Some(Kind::Blob),
            4 => Some(Kind::Tag),
            _ => None,
        }
    }
}

impl Oid {
    /// The id of an object of `kind` holding `bytes`.
    #[cfg(feature = "fetch")]
    pub fn of(kind: Kind, bytes: &[u8]) -> Oid {
        let mut h = Sha1::new();
        h.update(kind.name().as_bytes());
        h.update(b" ");
        let mut digits = [0u8; 20];
        let mut at = digits.len();
        let mut n = bytes.len();
        loop {
            at -= 1;
            digits[at] = b'0' + (n % 10) as u8;
            n /= 10;
            if n == 0 {
                break;
            }
        }
        h.update(&digits[at..]);
        h.update(b"\0");
        h.update(bytes);
        Oid(h.finish())
    }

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
