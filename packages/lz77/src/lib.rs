//! LZ77 match finding and decode buffer growth for LZ4 and Snappy.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(allocator_ext, custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

use core::alloc::Allocator;

use blaze_own::{Alloc, AllocFailure, ByteCursor, DropWith, LinearGuard, cap};

const HASH_LOG: u32 = 12;
/// Number of slots in a match table.
pub const HASH_SIZE: usize = 1 << HASH_LOG;
const HASH_SHIFT: u32 = 32 - HASH_LOG;

/// Allocate a zeroed table of match offsets in scratch space.
#[inline]
pub fn alloc_hash_table<'a>(
    scratch: Alloc<'a>,
) -> Result<impl core::ops::DerefMut<Target = cap::Vec<u32>> + 'a, AllocFailure> {
    let table = with alloc = scratch { cap::Vec::<u32>::try_from_elem(0, HASH_SIZE) }?;
    Ok(LinearGuard::new(table, move |v| v.drop_with(scratch)))
}

/// Read a little-endian pair at `offset` if both bytes are present.
#[inline]
pub fn read_u16_le_fast(bytes: &[u8], offset: usize) -> Option<u16> {
    let &[a, b, ..] = bytes.get(offset..)? else { return None };
    Some(u16::from_le_bytes([a, b]))
}

/// Read four little-endian bytes at `offset` if present.
#[inline]
pub fn read_u32_le_fast(bytes: &[u8], offset: usize) -> Option<u32> {
    let &[a, b, c, d, ..] = bytes.get(offset..)? else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

/// Map a four-byte sequence to a table slot with the codec’s multiplier.
#[inline]
pub fn match_hash(seq: u32, prime: u32) -> usize {
    let shifted = seq.wrapping_mul(prime) >> HASH_SHIFT;
    usize::try_from(shifted).unwrap_or(0) & (HASH_SIZE - 1)
}

/// Length of the common byte prefix.
#[inline]
pub fn count_match(a: &[u8], b: &[u8]) -> usize {
    let limit = a.len().min(b.len());
    let (Some(sa), Some(sb)) = (a.get(..limit), b.get(..limit)) else {
        return 0;
    };
    let mut matched: usize = 0;
    let chunks_a = sa.chunks_exact(8);
    let chunks_b = sb.chunks_exact(8);
    let rem_a = chunks_a.remainder();
    let rem_b = chunks_b.remainder();
    for (ca, cb) in chunks_a.zip(chunks_b) {
        let Ok(aa) = <[u8; 8]>::try_from(ca) else {
            break;
        };
        let Ok(bb) = <[u8; 8]>::try_from(cb) else {
            break;
        };
        let diff = u64::from_le_bytes(aa) ^ u64::from_le_bytes(bb);
        if diff != 0 {
            let tz = usize::try_from(diff.trailing_zeros() >> 3).unwrap_or(0);
            return matched + tz;
        }
        matched += 8;
    }
    for (&ba, &bb) in rem_a.iter().zip(rem_b.iter()) {
        if ba != bb {
            break;
        }
        matched += 1;
    }
    matched
}

/// Grow the output buffer for a checked match or literal, with 32 bytes of slack.
#[cold]
#[inline(never)]
pub fn reserve_for_decode<A: Allocator>(
    cur: &mut ByteCursor<'_, A>,
    block_start: usize,
    needed_end: usize,
    block_limit: usize,
) -> Result<(), AllocFailure> {
    let cur_len = cur.len();
    let block_written = cur_len.saturating_sub(block_start);
    let grow_to = needed_end
        .max(cur_len.saturating_add(block_written.max(4096)))
        .min(block_limit);
    let additional = grow_to.saturating_sub(cur_len).saturating_add(32);
    cur.try_reserve(additional)
}
