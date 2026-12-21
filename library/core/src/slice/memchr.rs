// Original implementation taken from rust-memchr.
// Copyright 2015 Andrew Gallant, bluss and Nicolas Koch

use crate::intrinsics::const_eval_select;

const LO_USIZE: usize = usize::repeat_u8(0x01);
const HI_USIZE: usize = usize::repeat_u8(0x80);
#[cfg(not(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")))]
const USIZE_BYTES: usize = size_of::<usize>();
#[cfg(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
const MIN_LEN: usize = 16;
#[cfg(not(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")))]
const MIN_LEN: usize = 2 * USIZE_BYTES;

/// Returns `true` if `x` contains any zero byte.
///
/// From *Matters Computational*, J. Arndt:
///
/// "The idea is to subtract one from each of the bytes and then look for
/// bytes where the borrow propagated all the way to the most significant
/// bit."
#[inline]
const fn contains_zero_byte(x: usize) -> bool {
    x.wrapping_sub(LO_USIZE) & !x & HI_USIZE != 0
}

/// Returns the first index matching the byte `x` in `text`.
#[inline]
#[must_use]
pub const fn memchr(x: u8, text: &[u8]) -> Option<usize> {
    // Fast path for small slices.
    let result =
        if text.len() < MIN_LEN { memchr_naive(x, text) } else { memchr_aligned(x, text) };
    if let Some(index) = result {
        // SAFETY: All implementations only return an index from within `text`.
        unsafe { crate::hint::assert_unchecked(index < text.len()) };
    }
    result
}

#[inline]
const fn memchr_naive(x: u8, text: &[u8]) -> Option<usize> {
    let mut i = 0;

    // FIXME(const-hack): Replace with `text.iter().pos(|c| *c == x)`.
    while i < text.len() {
        if text[i] == x {
            return Some(i);
        }

        i += 1;
    }

    None
}

#[rustc_allow_const_fn_unstable(const_eval_select)] // fallback impl has same behavior
const fn memchr_aligned(x: u8, text: &[u8]) -> Option<usize> {
    // The runtime version behaves the same as the compiletime version, it's
    // just more optimized.
    const_eval_select!(
        @capture { x: u8, text: &[u8] } -> Option<usize>:
        if const {
            memchr_naive(x, text)
        } else {
            #[cfg(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
            {
                neon::memchr_neon(x, text)
            }
            #[cfg(not(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")))]
            {
                // Scan for a single byte value by reading two `usize` words at a time.
                //
                // Split `text` in three parts
                // - unaligned initial part, before the first word aligned address in text
                // - body, scan by 2 words at a time
                // - the last remaining part, < 2 word size

                // search up to an aligned boundary
                let len = text.len();
                let ptr = text.as_ptr();
                let mut offset = ptr.align_offset(USIZE_BYTES);

                if offset > 0 {
                    offset = offset.min(len);
                    let slice = &text[..offset];
                    if let Some(index) = memchr_naive(x, slice) {
                        return Some(index);
                    }
                }

                // search the body of the text
                let repeated_x = usize::repeat_u8(x);
                while offset <= len - 2 * USIZE_BYTES {
                    // SAFETY: the while's predicate guarantees a distance of at least 2 * usize_bytes
                    // between the offset and the end of the slice.
                    unsafe {
                        let u = *(ptr.add(offset) as *const usize);
                        let v = *(ptr.add(offset + USIZE_BYTES) as *const usize);

                        // break if there is a matching byte
                        let zu = contains_zero_byte(u ^ repeated_x);
                        let zv = contains_zero_byte(v ^ repeated_x);
                        if zu || zv {
                            break;
                        }
                    }
                    offset += USIZE_BYTES * 2;
                }

                // Find the byte after the point the body loop stopped.
                // FIXME(const-hack): Use `?` instead.
                // FIXME(const-hack, fee1-dead): use range slicing
                let slice =
                // SAFETY: offset is within bounds
                    unsafe { super::from_raw_parts(text.as_ptr().add(offset), text.len() - offset) };
                if let Some(i) = memchr_naive(x, slice) { Some(offset + i) } else { None }
            }
        }
    )
}

/// Returns the last index matching the byte `x` in `text`.
#[inline]
#[must_use]
pub fn memrchr(x: u8, text: &[u8]) -> Option<usize> {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
    let result = if text.len() >= 16 { neon::memrchr_neon(x, text) } else { memrchr_aligned(x, text) };
    #[cfg(not(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")))]
    let result = memrchr_aligned(x, text);
    if let Some(index) = result {
        // SAFETY: Both implementations only return the index of a matching byte in `text`.
        unsafe { crate::hint::assert_unchecked(index < text.len()) };
    }
    result
}

fn memrchr_aligned(x: u8, text: &[u8]) -> Option<usize> {
    // Scan for a single byte value by reading two `usize` words at a time.
    //
    // Split `text` in three parts:
    // - unaligned tail, after the last word aligned address in text,
    // - body, scanned by 2 words at a time,
    // - the first remaining bytes, < 2 word size.
    let len = text.len();
    let ptr = text.as_ptr();
    type Chunk = usize;

    let (min_aligned_offset, max_aligned_offset) = {
        // We call this just to obtain the length of the prefix and suffix.
        // In the middle we always process two chunks at once.
        // SAFETY: transmuting `[u8]` to `[usize]` is safe except for size differences
        // which are handled by `align_to`.
        let (prefix, _, suffix) = unsafe { text.align_to::<(Chunk, Chunk)>() };
        (prefix.len(), len - suffix.len())
    };

    let mut offset = max_aligned_offset;
    if let Some(index) = text[offset..].iter().rposition(|elt| *elt == x) {
        return Some(offset + index);
    }

    // Search the body of the text, make sure we don't cross min_aligned_offset.
    // offset is always aligned, so just testing `>` is sufficient and avoids possible
    // overflow.
    let repeated_x = usize::repeat_u8(x);
    let chunk_bytes = size_of::<Chunk>();

    while offset > min_aligned_offset {
        // SAFETY: offset starts at len - suffix.len(), as long as it is greater than
        // min_aligned_offset (prefix.len()) the remaining distance is at least 2 * chunk_bytes.
        unsafe {
            let u = *(ptr.add(offset - 2 * chunk_bytes) as *const Chunk);
            let v = *(ptr.add(offset - chunk_bytes) as *const Chunk);

            // Break if there is a matching byte.
            let zu = contains_zero_byte(u ^ repeated_x);
            let zv = contains_zero_byte(v ^ repeated_x);
            if zu || zv {
                break;
            }
        }
        offset -= 2 * chunk_bytes;
    }

    // Find the byte before the point the body loop stopped.
    text[..offset].iter().rposition(|elt| *elt == x)
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
pub(crate) use neon::movemask_neon;

#[cfg(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
mod neon {
    use crate::arch::aarch64::{
        uint8x16_t, vceqq_u8, vdupq_n_u8, vget_lane_u64, vld1q_u8, vmaxvq_u8, vorrq_u8,
        vreinterpret_u64_u8, vreinterpretq_u16_u8, vshrn_n_u16,
    };

    // Each comparison byte is either 0xff or 0. Keep four bits per lane,
    // with the first byte in the least significant nibble on little endian.
    #[inline]
    pub(crate) fn movemask_neon(eq: uint8x16_t) -> u64 {
        // SAFETY: This module is only compiled with NEON enabled.
        unsafe {
            let packed = vshrn_n_u16::<4>(vreinterpretq_u16_u8(eq));
            vget_lane_u64::<0>(vreinterpret_u64_u8(packed))
        }
    }

    #[inline]
    fn locate<const REVERSE: bool>(eq: uint8x16_t, base: usize) -> Option<usize> {
        let mask = movemask_neon(eq);
        if mask == 0 {
            return None;
        }
        let lane = if REVERSE {
            15 - (mask.leading_zeros() >> 2) as usize
        } else {
            (mask.trailing_zeros() >> 2) as usize
        };
        Some(base + lane)
    }

    #[inline]
    pub(super) fn memchr_neon(x: u8, text: &[u8]) -> Option<usize> {
        search::<false>(x, text)
    }

    #[inline]
    pub(super) fn memrchr_neon(x: u8, text: &[u8]) -> Option<usize> {
        search::<true>(x, text)
    }

    fn search<const REVERSE: bool>(x: u8, text: &[u8]) -> Option<usize> {
        let len = text.len();
        assert!(len >= 16);
        let ptr = text.as_ptr();
        // SAFETY: This module requires NEON.
        let needle = unsafe { vdupq_n_u8(x) };
        // The unsearched region is always start..end.
        let mut start = 0;
        let mut end = len;
        while end - start >= 64 {
            let base = if REVERSE { end - 64 } else { start };
            // SAFETY: base..base + 64 is contained in start..end.
            let (e0, e1, e2, e3) = unsafe {
                (
                    vceqq_u8(vld1q_u8(ptr.add(base)), needle),
                    vceqq_u8(vld1q_u8(ptr.add(base + 16)), needle),
                    vceqq_u8(vld1q_u8(ptr.add(base + 32)), needle),
                    vceqq_u8(vld1q_u8(ptr.add(base + 48)), needle),
                )
            };
            // SAFETY: This module requires NEON.
            if unsafe { vmaxvq_u8(vorrq_u8(vorrq_u8(e0, e1), vorrq_u8(e2, e3))) } != 0 {
                return if REVERSE {
                    locate::<true>(e3, base + 48)
                        .or_else(|| locate::<true>(e2, base + 32))
                        .or_else(|| locate::<true>(e1, base + 16))
                        .or_else(|| locate::<true>(e0, base))
                } else {
                    locate::<false>(e0, base)
                        .or_else(|| locate::<false>(e1, base + 16))
                        .or_else(|| locate::<false>(e2, base + 32))
                        .or_else(|| locate::<false>(e3, base + 48))
                };
            }
            if REVERSE {
                end -= 64;
            } else {
                start += 64;
            }
        }

        while end - start >= 16 {
            let base = if REVERSE { end - 16 } else { start };
            // SAFETY: base..base + 16 is contained in start..end.
            let eq = unsafe { vceqq_u8(vld1q_u8(ptr.add(base)), needle) };
            if let Some(index) = locate::<REVERSE>(eq, base) {
                return Some(index);
            }
            if REVERSE {
                end -= 16;
            } else {
                start += 16;
            }
        }

        if start == end {
            return None;
        }
        // The overlap with the searched region is known to have no matches.
        let base = if REVERSE { 0 } else { len - 16 };
        // SAFETY: len >= 16, so the first and last vectors both fit.
        let eq = unsafe { vceqq_u8(vld1q_u8(ptr.add(base)), needle) };
        locate::<REVERSE>(eq, base)
    }
}
