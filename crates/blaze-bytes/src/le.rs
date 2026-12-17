//! Little-endian integers at a byte offset: the one copy of the `u32_at`/`u64_at` helpers that
//! read fixed-layout records and headers in place (a store's records, an image's tables, an
//! object file's headers). It is here so the crates below
//! `blaze-format` (`blaze-core`, the runtimes linked into a patched program, the syntax tree)
//! read with it too; a sequence of fields is `blaze_format::cursor::Reader`'s.
//!
//! [`get_u32`] and its kin are checked: `None` when the bytes end first, at any offset (no
//! overflow).

#[inline]
const fn word<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    if at > bytes.len() || bytes.len() - at < N {
        return None;
    }
    // Both splits are in bounds, and the prefix has exactly N bytes.
    let (_, tail) = bytes.split_at(at);
    let (prefix, _) = tail.split_at(N);
    let mut value = [0; N];
    value.copy_from_slice(prefix);
    Some(value)
}

/// The little-endian `u16` at `at`, or `None` when fewer than 2 bytes start there.
#[inline]
pub const fn get_u16(bytes: &[u8], at: usize) -> Option<u16> {
    match word::<2>(bytes, at) {
        Some(value) => Some(u16::from_le_bytes(value)),
        None => None,
    }
}

/// The little-endian `u32` at `at`, or `None` when fewer than 4 bytes start there.
#[inline]
pub const fn get_u32(bytes: &[u8], at: usize) -> Option<u32> {
    match word::<4>(bytes, at) {
        Some(value) => Some(u32::from_le_bytes(value)),
        None => None,
    }
}

/// The little-endian `u64` at `at`, or `None` when fewer than 8 bytes start there.
#[inline]
pub const fn get_u64(bytes: &[u8], at: usize) -> Option<u64> {
    match word::<8>(bytes, at) {
        Some(value) => Some(u64::from_le_bytes(value)),
        None => None,
    }
}

/// The little-endian `u128` at `at`, or `None` when fewer than 16 bytes start there.
#[inline]
pub const fn get_u128(bytes: &[u8], at: usize) -> Option<u128> {
    match word::<16>(bytes, at) {
        Some(value) => Some(u128::from_le_bytes(value)),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
        let slice = bytes.get(at..at.checked_add(N)?)?;
        Some(slice.try_into().expect("the checked range has exactly N bytes"))
    }

    #[test]
    fn every_width_matches_checked_slices_at_every_offset() {
        let mut bytes = [0; 40];
        for (slot, it) in bytes.iter_mut().zip(0..40u8) {
            *slot = it.wrapping_mul(37) ^ 0xa5;
        }
        for len in 0..=bytes.len() {
            let bytes = &bytes[..len];
            for at in (0..len + 10).chain([usize::MAX - 3, usize::MAX]) {
                assert_eq!(get_u16(bytes, at), reference(bytes, at).map(u16::from_le_bytes), "u16 at {at} of {len}");
                assert_eq!(get_u32(bytes, at), reference(bytes, at).map(u32::from_le_bytes), "u32 at {at} of {len}");
                assert_eq!(get_u64(bytes, at), reference(bytes, at).map(u64::from_le_bytes), "u64 at {at} of {len}");
                assert_eq!(get_u128(bytes, at), reference(bytes, at).map(u128::from_le_bytes), "u128 at {at} of {len}");
            }
        }
    }

    #[test]
    fn a_u128_is_two_u64s() {
        let bytes = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        let low = get_u64(&bytes, 0).expect("low half");
        let high = get_u64(&bytes, 8).expect("high half");
        assert_eq!(get_u128(&bytes, 0), Some(u128::from(low) | u128::from(high) << 64));
        assert_eq!(get_u128(&bytes, 1), None);
        assert_eq!(get_u128(&bytes, usize::MAX), None);
    }

    #[test]
    fn a_read_past_the_end_returns_none() {
        assert_eq!(get_u32(&[0; 5], 2), None);
    }

    #[test]
    fn reads_are_const() {
        const HEADER: Option<u32> = get_u32(b"\x01\x00\x00\x00rest", 0);
        assert_eq!(HEADER, Some(1));
    }
}
