//! Bounded integer reads and writes backed by the shared LEB128 codec.
#![forbid(unsafe_code)]

use blaze_leb128::LebError;

/// Each operation uses at most ten bytes. Reads accept padded encodings and
/// return `None` on truncation or overflow. Short outputs remain untouched.
#[derive(Debug, Clone, Copy)]
pub struct CheckedLeb128;

impl CheckedLeb128 {
    /// Read one unsigned value and its byte count. Only 0 and 1 fit in byte ten.
    #[blaze::pure]
    pub fn decode_uleb128(bytes: &[u8]) -> Option<(u64, usize)> {
        checked(blaze_leb128::decode_u64(bytes))
    }

    /// Read one signed value and its byte count. Byte ten must be 0 or 0x7f.
    #[blaze::pure]
    pub fn decode_sleb128(bytes: &[u8]) -> Option<(i64, usize)> {
        checked(blaze_leb128::decode_i64(bytes))
    }

    /// Write the shortest unsigned encoding and return its byte count.
    pub fn encode_uleb128(val: u64, out: &mut [u8]) -> Option<usize> {
        checked(blaze_leb128::put_u64(out, val))
    }

    /// Write the shortest signed encoding and return its byte count.
    pub fn encode_sleb128(val: i64, out: &mut [u8]) -> Option<usize> {
        checked(blaze_leb128::put_i64(out, val))
    }
}

#[blaze::pure]
fn checked<T>(result: Result<T, LebError>) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(LebError::Truncated | LebError::Overflow | LebError::NotShortest { .. }
            | LebError::PlaceTooSmall { .. }) => None,
    }
}

/// See [`CheckedLeb128::decode_uleb128`].
#[blaze::pure]
pub fn decode_uleb128(bytes: &[u8]) -> Option<(u64, usize)> {
    CheckedLeb128::decode_uleb128(bytes)
}

/// See [`CheckedLeb128::decode_sleb128`].
#[blaze::pure]
pub fn decode_sleb128(bytes: &[u8]) -> Option<(i64, usize)> {
    CheckedLeb128::decode_sleb128(bytes)
}

/// See [`CheckedLeb128::encode_uleb128`].
pub fn encode_uleb128(val: u64, out: &mut [u8]) -> Option<usize> {
    CheckedLeb128::encode_uleb128(val, out)
}

/// See [`CheckedLeb128::encode_sleb128`].
pub fn encode_sleb128(val: i64, out: &mut [u8]) -> Option<usize> {
    CheckedLeb128::encode_sleb128(val, out)
}
