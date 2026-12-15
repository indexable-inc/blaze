//! Little- and big-endian fields appended to a file being written, and set at an offset once
//! their value is known. The file formats' fields are little-endian except the code signature's,
//! which `<kern/cs_blobs.h>` defines big-endian.

use blaze_own::{Alloc, cap::Vec};

use crate::error::ExportError;

/// Round a bounded writer offset up without allowing wraparound into the header.
pub fn up(n: u64, to: u64) -> u64 {
    n.checked_next_multiple_of(to).expect("invalid or overflowing image alignment")
}

#[cfg(feature = "native")]
pub fn end_of(p: &blaze_native::image::Placed) -> u64 {
    p.at.checked_add(p.len).expect("native region end overflow")
}

pub fn u64_of(n: usize, what: &'static str) -> Result<u64, ExportError> {
    u64::try_from(n).map_err(|cause| ExportError::Integer { cause, what, len: u64::MAX })
}

pub fn usize_of(n: u64, what: &'static str) -> Result<usize, ExportError> {
    usize::try_from(n).map_err(|cause| ExportError::Integer { cause, what, len: n })
}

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
            out.push(byte.cast_unsigned() & 0x7f);
            return;
        }
    }
    let (bytes, len) = blaze_leb128::encode_i64(value);
    out.extend_from_slice(&bytes[..len]);
}

/// A fixed-length name field (a segment's or section's 16 bytes), zero-padded.
pub fn name16(out: &mut Vec<u8>, name: &str) using alloc: Alloc<'_> {
    let mut field = [0u8; 16];
    field[..name.len()].copy_from_slice(name.as_bytes());
    out.extend_from_slice(&field);
}

/// Zeros until `out.len()` is a multiple of `align` (a power of two).
pub fn pad(out: &mut Vec<u8>, align: usize) using alloc: Alloc<'_> {
    let len = out.len().checked_next_multiple_of(align).expect("invalid or overflowing buffer alignment");
    out.resize(len, 0);
}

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
