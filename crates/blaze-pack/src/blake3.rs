//! Plain BLAKE3 digest for files, tree listings, and pack records.

#![blaze::sans_io]

use core::fmt;

use blaze_own::FixedString;

/// `bytes` as lower-case hex in an inline string of `N` digits.
fn hex_inline<const N: usize>(bytes: &[u8]) -> FixedString<N> {
    let mut digits = [0u8; N];
    let mut out = FixedString::new();
    match blaze_hex::encode_into(bytes, &mut digits) {
        Ok(text) => {
            if out.try_push_str(text).is_err() {
                unreachable!("{} digits fit the {N} a digest's hex holds", text.len());
            }
        }
        Err(_) => unreachable!("{} bytes of digest are at most {N} hex digits", bytes.len()),
    }
    out
}

/// Plain BLAKE3 of some bytes, as `b3sum` prints it: what the store files an object by.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Blake3(pub [u8; 32]);

impl Blake3 {
    pub fn of(bytes: &[u8]) -> Blake3 {
        Blake3(blaze_ids::b3::hash(bytes))
    }

    /// As a store key's input. A plain BLAKE3, not a derive-key one: only a key built in this
    /// crate's own schema reads it.
    pub fn id(&self) -> blaze_ids::ContentId {
        blaze_ids::ContentId(self.0)
    }

    /// The 64 hex digits, lower case, inline.
    pub fn hex(&self) -> FixedString<64> {
        hex_inline(&self.0)
    }
}

impl fmt::Display for Blake3 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "blake3:{}", blaze_hex::Hex(&self.0))
    }
}
