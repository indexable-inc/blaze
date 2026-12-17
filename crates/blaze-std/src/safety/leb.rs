//! Bounded integer reads and writes backed by the shared LEB128 codec.
#![forbid(unsafe_code)]

use blaze_leb128::LebError;

/// Each operation uses at most ten bytes. Reads return `None` on truncation
/// or overflow. Use the `_shortest` readers for canonical keys and records.
/// Ordinary reads allow padded relocations. Short outputs remain untouched.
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

    /// Reject redundant high zero groups.
    #[blaze::pure]
    pub fn decode_uleb128_shortest(bytes: &[u8]) -> Option<(u64, usize)> {
        let mut len = 0;
        let value = checked(blaze_leb128::read_u64_shortest(bytes, &mut len))?;
        Some((value, len))
    }

    /// Reject redundant sign extension, retaining a required sign group.
    #[blaze::pure]
    pub fn decode_sleb128_shortest(bytes: &[u8]) -> Option<(i64, usize)> {
        let mut len = 0;
        let value = checked(blaze_leb128::read_i64_shortest(bytes, &mut len))?;
        Some((value, len))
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

#[cfg(test)]
mod tests {
    use super::CheckedLeb128 as Leb;

    #[test]
    fn shortest_reads_distinguish_padding_from_required_sign_bits() {
        assert_eq!(Leb::decode_uleb128_shortest(&[0x81, 0]), None);
        assert_eq!(Leb::decode_sleb128_shortest(&[0x80, 0]), None);
        assert_eq!(Leb::decode_sleb128_shortest(&[0xff, 0x7f]), None);
        assert_eq!(Leb::decode_sleb128_shortest(&[0xc0, 0, 42]), Some((64, 2)));
        assert_eq!(Leb::decode_sleb128_shortest(&[0xbf, 0x7f, 42]), Some((-65, 2)));
        assert_eq!(Leb::decode_uleb128_shortest(&[0xff, 0xff, 0xff, 0xff, 15]), Some((u64::from(u32::MAX), 5)));
        assert_eq!(Leb::decode_sleb128_shortest(&[0x80, 0x80, 0x80, 0x80, 0x78]), Some((i64::from(i32::MIN), 5)));
    }

    #[test]
    fn shortest_reads_stop_at_the_64_bit_boundary() {
        let mut input = [0x80; 19];
        *input.last_mut().expect("nineteen bytes") = 1;
        for len in 0..=input.len() {
            let prefix = input.get(..len).expect("bounded prefix");
            assert_eq!(Leb::decode_uleb128_shortest(prefix), None);
            assert_eq!(Leb::decode_sleb128_shortest(prefix), None);
        }
        let mut ten = [0xff; 10];
        *ten.last_mut().expect("ten bytes") = 1;
        assert_eq!(Leb::decode_uleb128_shortest(&ten), Some((u64::MAX, 10)));
        assert_eq!(Leb::decode_sleb128_shortest(&ten), None);
        *ten.last_mut().expect("ten bytes") = 0;
        assert_eq!(Leb::decode_uleb128_shortest(&ten), None);
        assert_eq!(Leb::decode_sleb128_shortest(&ten), Some((i64::MAX, 10)));
    }
}
