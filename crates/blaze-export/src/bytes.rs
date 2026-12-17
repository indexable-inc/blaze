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
    out.extend_from_slice(&bytes[..len]);
}

pub fn sleb(out: &mut Vec<u8>, value: i64) using alloc: Alloc<'_> {
    if let Ok(byte) = i8::try_from(value) {
        if (-64..64).contains(&byte) {
            out.push(byte.to_le_bytes()[0] & 0x7f);
            return;
        }
    }
    let (bytes, len) = blaze_leb128::encode_i64(value);
    out.extend_from_slice(&bytes[..len]);
}

/// Refuse invalid alignment and unrepresentable buffer lengths before resizing.
pub fn pad(out: &mut Vec<u8>, align: usize) -> Option<()> using alloc: Alloc<'_> {
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    let len = out.len().checked_add(mask)? & !mask;
    out.try_resize(len, 0).ok()
}

// Only use fixed-field accesses below on rows whose full size was established
// by the enclosing parser or writer. For image-relative offsets use rd_u* below.
pub fn set32(out: &mut [u8], at: usize, value: u32) {
    out[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

pub fn set64(out: &mut [u8], at: usize, value: u64) {
    out[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

pub fn get16(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

pub fn get32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

pub fn get64(bytes: &[u8], at: usize) -> u64 {
    u64::from(get32(bytes, at)) | (u64::from(get32(bytes, at + 4)) << 32)
}

pub fn get_be32(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

pub fn get_be64(bytes: &[u8], at: usize) -> u64 {
    (u64::from(get_be32(bytes, at)) << 32) | u64::from(get_be32(bytes, at + 4))
}

/// Checked readers for offsets from an untrusted image.
#[inline]
pub fn rd_u16(bytes: &[u8], at: usize) -> Option<u16> {
    Some(get16(bytes.get(at..)?.get(..2)?, 0))
}

#[inline]
pub fn rd_u32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(get32(bytes.get(at..)?.get(..4)?, 0))
}

#[inline]
pub fn rd_u64(bytes: &[u8], at: usize) -> Option<u64> {
    Some(get64(bytes.get(at..)?.get(..8)?, 0))
}

#[inline]
pub fn eq_name16(field: &[u8], expected: &[u8]) -> bool {
    field.len() == 16 && field.strip_prefix(expected).is_some_and(|tail| tail.iter().all(|&b| b == 0))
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
            for align in [0, 3, 1usize << (usize::BITS - 1)] {
                assert_eq!(pad(&mut bytes, align), None);
                assert_eq!(bytes.as_slice(), &[1]);
            }
            assert_eq!(pad(&mut bytes, 4), Some(()));
            assert_eq!(bytes.as_slice(), &[1, 0, 0, 0]);
            bytes.free();
        }
    }
}
