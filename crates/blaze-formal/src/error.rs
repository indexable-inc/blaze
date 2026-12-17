//! Shared digest and error types for `blaze-formal` (formatted via `blaze-text::Show`, zero `core::fmt`).

#![blaze::sans_io]

use blaze_own::{Alloc, cap::CompactVec};
use blaze_text::{Put, Show, Writes};

/// Reserves a compact scratch buffer, translating allocator errors for the solver.
pub(crate) fn alloc_vec<T>(cap: usize) -> Result<CompactVec<T>, FormalError> using alloc: Alloc<'_> {
    // Reserve at most one maximum-size octagon matrix. Larger worklists grow fallibly.
    CompactVec::try_with_capacity(cap.min(1 << 20)).map_err(|_| FormalError::AllocFailure)
}

/// Content-addressed 32-byte BLAKE3 seal attached to every Rule-74 proof token.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ProofDigest(pub [u8; 32]);

impl ProofDigest {
    /// All-zero sentinel digest.
    pub const ZERO: ProofDigest = ProofDigest([0u8; 32]);

    /// Constructs a [`ProofDigest`] from raw BLAKE3 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> ProofDigest {
        ProofDigest(bytes)
    }

    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl Show for ProofDigest {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        for &byte in &self.0 {
            let hi = hex_nibble(byte >> 4);
            let lo = hex_nibble(byte & 0x0f);
            out.byte(hi).byte(lo);
        }
    }
}

#[inline]
const fn hex_nibble(n: u8) -> u8 {
    match n {
        0 => b'0',
        1 => b'1',
        2 => b'2',
        3 => b'3',
        4 => b'4',
        5 => b'5',
        6 => b'6',
        7 => b'7',
        8 => b'8',
        9 => b'9',
        10 => b'a',
        11 => b'b',
        12 => b'c',
        13 => b'd',
        14 => b'e',
        _ => b'f',
    }
}

/// Shared allocation / limit / structural errors across `blaze-formal` engines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FormalError {
    /// The caller's allocator refused memory.
    AllocFailure,
    /// A variable index was out of range for the domain dimension.
    VarOutOfRange { var: u16, count: u16 },
    /// Two abstract values had mismatched variable counts.
    DimensionMismatch { lhs: u16, rhs: u16 },
    /// A bounded table, closure, or iteration limit was exceeded (rule 18).
    LimitExceeded { limit: u32 },
    /// An arithmetic overflow occurred while sizing internal tables.
    SizeOverflow,
}

impl Show for FormalError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            FormalError::AllocFailure => {
                out.str("allocator refused memory");
            }
            FormalError::VarOutOfRange { var, count } => {
                out.str("variable v").int(var).str(" out of range (count=").int(count).byte(b')');
            }
            FormalError::DimensionMismatch { lhs, rhs } => {
                out.str("dimension mismatch (").int(lhs).str(" vs ").int(rhs).byte(b')');
            }
            FormalError::LimitExceeded { limit } => {
                out.str("bounded-progress limit exceeded (limit=").int(limit).byte(b')');
            }
            FormalError::SizeOverflow => {
                out.str("internal table size overflow");
            }
        }
    }
}
