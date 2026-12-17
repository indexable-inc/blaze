//! QUIC's variable-length integers (RFC 9000, 16), which HTTP/3 frames, stream headers,
//! settings and capsules are written in.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;

use blaze_own::Vec;

/// The largest value a variable-length integer holds.
pub(crate) const MAX: u64 = (1 << 62) - 1;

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
pub(crate) fn put<A: Allocator>(out: &mut Vec<u8, A>, value: u64) {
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
    let first = *bytes.first()?;
    let n = 1usize.checked_shl(u32::from(first.checked_shr(6)?))?;
    let tail = bytes.get(1..n)?;
    let mut value = u64::from(first & 0x3f);
    for byte in tail {
        value = value.checked_mul(256)?.checked_add(u64::from(*byte))?;
    }
    Some((value, n))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing;

    use super::*;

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
            let mut out = Vec::new_in(testing::heap().alloc());
            put(&mut out, value);
            assert_eq!(out, bytes);
        }
        assert_eq!(get(&[0x40, 0x25]), Some((37, 2)), "a longer encoding than needed still reads");
        assert_eq!(get(&[0x9d, 0x7f]), None, "a cut integer waits for the rest");
        assert_eq!(get(&[]), None);
    }
}
