//! Searching: [`lower_bound`] and [`binary_search`] on a sorted slice of [`RadixKey`]s by
//! their images, with no unpredictable branch; [`position`] and [`contains`], by vector compare
//! for plain keys of 1, 2, 4 and 8 bytes.

#![blaze::sans_io]

use core::simd::{Mask, Simd, SimdElement, cmp::SimdPartialEq};

use blaze_hash::PlainKey;

use crate::key::RadixKey;
use crate::plant::{self, Plant};
use crate::radix::{Word, image};

/// The first index of the sorted `v` whose key is not below `probe` (`v.len()` when none):
/// core's `partition_point(|x| x < probe)` by the keys' order. A halving that always runs
/// `ceil(log2 n)` steps, each advancing by zero or half the range without a data branch.
pub fn lower_bound<T: RadixKey>(v: &[T], probe: &T) -> usize {
    if const { T::BYTES <= 4 } {
        lower_bound_word::<T, u32>(v, image(probe))
    } else if const { T::BYTES <= 8 } {
        lower_bound_word::<T, u64>(v, image(probe))
    } else if const { T::BYTES <= 16 } {
        lower_bound_word::<T, u128>(v, image(probe))
    } else {
        v.partition_point(|x| x.cmp_image(probe).is_lt())
    }
}

#[inline]
fn lower_bound_word<T: RadixKey, W: Word>(v: &[T], probe: W) -> usize {
    let mut size = v.len();
    if size == 0 {
        return 0;
    }
    let mut base = 0usize;
    let short = plant::on(Plant::LowerBoundShort) && size > 8;
    while size > 1 {
        let half = size / 2;
        let mid = base + half;
        // SAFETY: `mid = base + half < base + size <= v.len()`: the range `[base, base +
        // size)` stays inside `v`, and `half < size`.
        let below = image::<T, W>(unsafe { v.get_unchecked(mid) }) < probe;
        base += half * usize::from(below);
        size -= half;
        if short && size <= 2 {
            break;
        }
    }
    // SAFETY: `base < v.len()`: it is 0 or a `mid` above.
    let below = image::<T, W>(unsafe { v.get_unchecked(base) }) < probe;
    base + usize::from(below)
}

/// `Ok` of the first index of the sorted `v` holding `probe`, or `Err` of where it would go:
/// one of the answers core's `binary_search` may give (it may give any index of a run of equal
/// keys; this gives the first, which for a `RadixKey`, whose equal keys are one value, holds
/// the same value).
pub fn binary_search<T: RadixKey>(v: &[T], probe: &T) -> Result<usize, usize> {
    let at = lower_bound(v, probe);
    match v.get(at) {
        Some(found) if found.cmp_image(probe).is_eq() => Ok(at),
        Some(_) | None => Err(at),
    }
}

/// The first index of `v` holding a value equal to `needle`. For a [`PlainKey`] of 1, 2, 4 or
/// 8 bytes, aligned to its size (integers, `char`, `bool`, arrays of bytes), a vector compare
/// of 64 bytes a step; for any other type `==` value by value, as core's `position` does.
pub fn position<T: PartialEq>(v: &[T], needle: &T) -> Option<usize> {
    <T as Find>::find(v, needle)
}

/// Whether `v` holds a value equal to `needle`: core's `contains`, which the compiler already
/// turns into a vector loop with no early exit. The lane search of [`position`] only tied it
/// for plain keys and lost below a few vectors and for other types (best of 5, ns a key: u32
/// 0.12 against core's 0.05 at 16, 0.03 against 0.03 at 4096; f64 0.26 against 0.07 at 4096).
pub fn contains<T: PartialEq>(v: &[T], needle: &T) -> bool {
    v.contains(needle)
}

trait Find: PartialEq + Sized {
    fn find(v: &[Self], needle: &Self) -> Option<usize>;
}

impl<T: PartialEq> Find for T {
    #[inline]
    default fn find(v: &[T], needle: &T) -> Option<usize> {
        v.iter().position(|x| x == needle)
    }
}

// Sound under `min_specialization`: the one added bound is `PlainKey`, a specialization trait.
// Its third promise, `==` exactly when the bytes are equal, makes the lane compare `==`.
impl<T: PlainKey> Find for T {
    #[inline]
    fn find(v: &[T], needle: &T) -> Option<usize> {
        let (size, align) = (size_of::<T>(), align_of::<T>());
        if size == 1 {
            // SAFETY: the layout above matches u8, which accepts every bit pattern.
            unsafe { lanes(v, needle, find_u8) }
        } else if size == 2 && align == 2 {
            // SAFETY: the layout above matches u16, which accepts every bit pattern.
            unsafe { lanes(v, needle, find_lanes::<u16, 8>) }
        } else if size == 4 && align == 4 {
            // SAFETY: the layout above matches u32, which accepts every bit pattern.
            unsafe { lanes(v, needle, find_lanes::<u32, 4>) }
        } else if size == 8 && align == 8 {
            // SAFETY: the layout above matches u64, which accepts every bit pattern.
            unsafe { lanes(v, needle, find_lanes::<u64, 2>) }
        } else {
            v.iter().position(|x| x == needle)
        }
    }
}

/// # Safety
///
/// `U` accepts every bit pattern and has the same size as `T`, with no stricter alignment.
#[inline]
unsafe fn lanes<T: PlainKey, U: Copy>(
    v: &[T],
    needle: &T,
    find: impl FnOnce(&[U], U) -> Option<usize>,
) -> Option<usize> {
    // SAFETY: PlainKey has initialized bytes and byte equality. The caller guarantees
    // that each element can be read as a U, with the same stride and alignment.
    let hay = unsafe { core::slice::from_raw_parts(v.as_ptr().cast::<U>(), v.len()) };
    // SAFETY: the same layout and validity guarantees apply to the needle.
    let needle = unsafe { *core::ptr::from_ref(needle).cast::<U>() };
    find(hay, needle)
}

#[inline]
fn find_u8(hay: &[u8], needle: u8) -> Option<usize> {
    blaze_memchr::memchr(needle, hay)
}

/// The vector search over lanes of one width: four vectors (64 bytes) a step while they last,
/// then one at a time, then the rest one by one. Each has a scalar twin, [`scalar`], which
/// the tests hold it to at every length and alignment.
pub(crate) fn find_lanes<T: SimdElement + PartialEq, const N: usize>(
    hay: &[T],
    needle: T,
) -> Option<usize>
where
    Simd<T, N>: SimdPartialEq<Mask = Mask<T::Mask, N>>,
{
    let splat = Simd::<T, N>::splat(needle);
    let blocks = hay.chunks_exact(4 * N);
    let rest = blocks.remainder();
    for (b, block) in blocks.enumerate() {
        // chunks_exact guarantees four complete vectors. Both search
        // orders below are permutations of their four valid indices.
        let hits = [
            Simd::<T, N>::from_slice(block).simd_eq(splat),
            Simd::<T, N>::from_slice(&block[N..]).simd_eq(splat),
            Simd::<T, N>::from_slice(&block[2 * N..]).simd_eq(splat),
            Simd::<T, N>::from_slice(&block[3 * N..]).simd_eq(splat),
        ];
        if (hits[0] | hits[1] | hits[2] | hits[3]).any() {
            let order: [usize; 4] =
                if plant::on(Plant::FindSecondVectorFirst) { [1, 0, 2, 3] } else { [0, 1, 2, 3] };
            for k in order {
                if let Some(lane) = hits[k].first_set() {
                    return Some(b * 4 * N + k * N + lane);
                }
            }
        }
    }
    let done = hay.len() - rest.len();
    let vectors = rest.chunks_exact(N);
    let tail = vectors.remainder();
    for (k, vector) in vectors.enumerate() {
        if let Some(lane) = Simd::<T, N>::from_slice(vector).simd_eq(splat).first_set() {
            return Some(done + k * N + lane);
        }
    }
    let done = hay.len() - tail.len();
    tail.iter().position(|&x| x == needle).map(|at| done + at)
}

/// The scalar twins of the vector searches.
#[cfg(test)]
pub(crate) mod scalar {
    pub(crate) fn find<T: PartialEq + Copy>(hay: &[T], needle: T) -> Option<usize> {
        hay.iter().position(|&x| x == needle)
    }
}
