//! Little- and big-endian fields appended to a file being written, and set at an offset once
//! their value is known. The file formats' fields are little-endian except the code signature's,
//! which `<kern/cs_blobs.h>` defines big-endian.

use blaze_own::{Alloc, cap::Vec};

pub fn u8(out: &mut Vec<u8>, value: u8) using alloc: Alloc<'_> {
    out.push(value);
}

pub fn u16(out: &mut Vec<u8>, value: u16) using alloc: Alloc<'_> {
    out.extend_from_slice(&value.to_le_bytes());
}

pub fn u32(out: &mut Vec<u8>, value: u32) using alloc: Alloc<'_> {
    out.extend_from_slice(&value.to_le_bytes());
}

pub fn u64(out: &mut Vec<u8>, value: u64) using alloc: Alloc<'_> {
    out.extend_from_slice(&value.to_le_bytes());
}

pub fn uleb(out: &mut Vec<u8>, value: u64) using alloc: Alloc<'_> {
    if let Ok(byte) = u8::try_from(value) {
        if byte < 0x80 {
            out.push(byte);
            return;
        }
    }
    let (bytes, len) = blaze_leb128::encode_u64(value);
    out.extend_from_iter(bytes.iter().copied().take(len));
}

pub fn sleb(out: &mut Vec<u8>, value: i64) using alloc: Alloc<'_> {
    if let Ok(byte) = i8::try_from(value) {
        if (-64..64).contains(&byte) {
            let [bits] = byte.to_le_bytes();
            out.push(bits & 0x7f);
            return;
        }
    }
    let (bytes, len) = blaze_leb128::encode_i64(value);
    out.extend_from_iter(bytes.iter().copied().take(len));
}

/// Refuse invalid alignment and unrepresentable buffer lengths before resizing.
pub(crate) fn pad<E>(
    out: &mut Vec<u8>,
    align: usize,
    invalid: E,
    allocation: impl FnOnce(blaze_own::AllocFailure) -> E,
) -> Result<(), E> using alloc: Alloc<'_> {
    if !align.is_power_of_two() {
        return Err(invalid);
    }
    let mask = align - 1;
    let len = out.len().checked_add(mask).ok_or(invalid)? & !mask;
    out.try_resize(len, 0).map_err(allocation)
}

/// Stage-0 needs an explicit guard for disjoint mutable ranges.
pub(crate) fn split_mut<T>(#[blaze::consumes] bytes: &mut [T], at: usize) -> Option<(&mut [T], &mut [T])> {
    if at > bytes.len() {
        return None;
    }
    Some(bytes.split_at_mut(at))
}

#[inline]
pub fn put32(out: &mut [u8], at: usize, value: u32) -> Option<()> {
    let field: &mut [u8; 4] = out.get_mut(at..)?.get_mut(..4)?.try_into().ok()?;
    *field = value.to_le_bytes();
    Some(())
}

#[inline]
pub fn put64(out: &mut [u8], at: usize, value: u64) -> Option<()> {
    let field: &mut [u8; 8] = out.get_mut(at..)?.get_mut(..8)?.try_into().ok()?;
    *field = value.to_le_bytes();
    Some(())
}

#[inline]
pub fn rd_u16(bytes: &[u8], at: usize) -> Option<u16> {
    let field = <[u8; 2]>::try_from(bytes.get(at..)?.get(..2)?).ok()?;
    Some(u16::from_le_bytes(field))
}

#[inline]
pub fn rd_u32(bytes: &[u8], at: usize) -> Option<u32> {
    let field = <[u8; 4]>::try_from(bytes.get(at..)?.get(..4)?).ok()?;
    Some(u32::from_le_bytes(field))
}

#[inline]
pub fn rd_u64(bytes: &[u8], at: usize) -> Option<u64> {
    let field = <[u8; 8]>::try_from(bytes.get(at..)?.get(..8)?).ok()?;
    Some(u64::from_le_bytes(field))
}

#[inline]
pub fn rd_be32(bytes: &[u8], at: usize) -> Option<u32> {
    let field = <[u8; 4]>::try_from(bytes.get(at..)?.get(..4)?).ok()?;
    Some(u32::from_be_bytes(field))
}

#[inline]
pub fn rd_be64(bytes: &[u8], at: usize) -> Option<u64> {
    let field = <[u8; 8]>::try_from(bytes.get(at..)?.get(..8)?).ok()?;
    Some(u64::from_be_bytes(field))
}

#[inline]
pub fn eq_name16(field: &[u8], expected: &[u8]) -> bool {
    field.len() == 16 && field.strip_prefix(expected).map_or(false, |tail| tail.iter().all(|&b| b == 0))
}

#[cfg(test)]
#[track_caller]
fn complete_field<T>(field: Option<T>) -> T {
    let Some(value) = field else { panic!("complete test field") };
    value
}

#[cfg(test)]
pub fn set32(out: &mut [u8], at: usize, value: u32) {
    complete_field(put32(out, at, value));
}

#[cfg(test)]
pub fn set64(out: &mut [u8], at: usize, value: u64) {
    complete_field(put64(out, at, value));
}

#[cfg(test)]
pub fn get16(bytes: &[u8], at: usize) -> u16 {
    complete_field(rd_u16(bytes, at))
}

#[cfg(test)]
pub fn get32(bytes: &[u8], at: usize) -> u32 {
    complete_field(rd_u32(bytes, at))
}

#[cfg(test)]
pub fn get64(bytes: &[u8], at: usize) -> u64 {
    complete_field(rd_u64(bytes, at))
}

#[cfg(test)]
pub fn get_be32(bytes: &[u8], at: usize) -> u32 {
    complete_field(rd_be32(bytes, at))
}

#[cfg(test)]
pub fn get_be64(bytes: &[u8], at: usize) -> u64 {
    complete_field(rd_be64(bytes, at))
}

#[cfg(test)]
mod tests {
    use super::{Vec, pad, rd_u16, rd_u32, rd_u64};

    #[test]
    fn rejects_truncated_and_overflowing_fields() {
        let bytes = [0u8; 8];
        for start in [7, usize::MAX] {
            assert_eq!(rd_u16(&bytes, start), None);
            assert_eq!(rd_u32(&bytes, start), None);
            assert_eq!(rd_u64(&bytes, start), None);
        }
        assert_eq!(rd_u64(&bytes, 0), Some(0));
    }

    #[test]
    fn rejects_invalid_padding_before_growing() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut bytes = Vec::new();
            bytes.push(1);
            for align in [0, 3] {
                assert_eq!(pad(&mut bytes, align, None, Some), Err(None));
                assert_eq!(bytes.as_slice(), &[1]);
            }
            assert!(matches!(
                pad(&mut bytes, 1usize << (usize::BITS - 1), None, Some),
                Err(Some(blaze_own::AllocFailure::CapacityOverflow { .. }))
            ));
            assert_eq!(bytes.as_slice(), &[1]);
            assert_eq!(pad(&mut bytes, 4, None, Some), Ok(()));
            assert_eq!(bytes.as_slice(), &[1, 0, 0, 0]);
            bytes.free();
        }
    }
}
