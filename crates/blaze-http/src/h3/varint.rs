//! QUIC's variable-length integers (RFC 9000, 16), which HTTP/3 frames, stream headers,
//! settings and capsules are written in.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_quic::VarInt;
use crate::Scratch;

/// The largest value a variable-length integer holds.
pub(crate) const MAX: u64 = VarInt::MAX.into_inner();

/// How many bytes `value` takes.
pub(crate) fn len(value: u64) -> usize {
    match value {
        0..=63 => 1,
        64..=16_383 => 2,
        16_384..=1_073_741_823 => 4,
        _ => 8,
    }
}

/// Appends `value`, which is at most [`MAX`]: every value the core writes is a `u32`, a stream
/// ID or a length, all below it.
pub(crate) fn put(out: &mut Scratch<'_, u8>, value: u64) {
    // Stream IDs have passed QUIC's VarInt check, and lengths are bounded by
    // the frame and datagram limits. Select whole bytes without narrowing.
    let [a, b, c, d, e, f, g, h] = value.to_be_bytes();
    match len(value) {
        1 => out.push(h),
        2 => out.extend_from_slice(&[0x40 | g, h]),
        4 => out.extend_from_slice(&[0x80 | e, f, g, h]),
        _ => out.extend_from_slice(&[0xc0 | a, b, c, d, e, f, g, h]),
    }
}

/// The integer at the start of `bytes` and how many bytes it took; `None` while it is not all
/// there.
pub(crate) fn get(bytes: &[u8]) -> Option<(u64, usize)> {
    VarInt::decode(bytes).map(|(value, n)| (value.into_inner(), n))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing;

    use super::{MAX, Scratch, get, put};

    /// RFC 9000, appendix A.1's examples.
    #[test]
    fn the_rfc_examples_round_trip() {
        let cases: [(&[u8], u64); 5] = [
            (&[0xff; 8], MAX),
            (&[0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c], 151_288_809_941_952_652),
            (&[0x9d, 0x7f, 0x3e, 0x7d], 494_878_333),
            (&[0x7b, 0xbd], 15_293),
            (&[0x25], 37),
        ];
        for (bytes, value) in cases {
            assert_eq!(get(bytes), Some((value, bytes.len())));
            for end in 0..bytes.len() {
                assert_eq!(get(&bytes[..end]), None);
            }
            let mut out = Scratch::new(testing::heap().shared());
            put(&mut out, value);
            assert_eq!(out.as_slice(), bytes);
            out.push(0);
            assert_eq!(get(out.as_slice()), Some((value, bytes.len())));
        }
        assert_eq!(get(&[0x40, 0x25]), Some((37, 2)), "a longer encoding than needed still reads");
        assert_eq!(get(&[0x9d, 0x7f]), None, "a cut integer waits for the rest");
        assert_eq!(get(&[]), None);
    }
}
