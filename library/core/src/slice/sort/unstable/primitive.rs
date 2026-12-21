//! Natural-order integer sorting on AArch64.

use crate::hint::select_unpredictable;
use crate::intrinsics::reflection::{type_id, type_id_eq};
use crate::mem::MaybeUninit;
use crate::ptr;

#[inline(always)]
pub(super) fn try_sort_primitive<T, F: FnMut(&T, &T) -> bool>(v: &mut [T], less: &mut F) -> bool {
    T::try_sort_primitive(v, less)
}

trait PrimitiveUnstableSort: Sized {
    fn try_sort_primitive<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], less: &mut F) -> bool;
}

impl<T> PrimitiveUnstableSort for T {
    #[inline(always)]
    default fn try_sort_primitive<F: FnMut(&T, &T) -> bool>(_: &mut [T], _: &mut F) -> bool {
        false
    }
}

// Match the function item itself. Even a zero-sized closure can impose a different order.
#[inline(always)]
fn is_default_lt<T: PartialOrd, F>() -> bool {
    const fn id_of_val<X>(_: &X) -> crate::any::TypeId {
        const { type_id::<X>() }
    }
    const { type_id_eq(type_id::<F>(), id_of_val(&<T as PartialOrd>::lt)) }
}

// Private so only the four integer implementations below can supply radix keys.
trait RadixInt: Copy + Ord {
    type Key: Copy;
    const BYTES: usize;
    const STACK_LSD_MAX: usize;
    fn to_key(self) -> Self::Key;
    fn byte_at(self, byte_idx: usize) -> usize;
    fn xor_diff_mask(v: &[Self]) -> Self::Key;
    fn varying_bytes_and_top(v: &[Self]) -> (usize, usize);
    fn lsd_radix_stack(v: &mut [Self], bytes: usize);
}

macro_rules! radix_int {
    ($ty:ty, $key:ty, $x:ident => $key_expr:expr) => {
        impl PrimitiveUnstableSort for $ty {
            #[inline(always)]
            fn try_sort_primitive<F: FnMut(&Self, &Self) -> bool>(
                v: &mut [Self],
                _: &mut F,
            ) -> bool {
                if !is_default_lt::<Self, F>() {
                    return false;
                }
                match v.len() {
                    0..=32 => {
                        sort_small_le32(v);
                        true
                    }
                    33..=127 => false,
                    _ => sort_large(v),
                }
            }
        }

        impl RadixInt for $ty {
            type Key = $key;
            const BYTES: usize = crate::mem::size_of::<Self>();
            const STACK_LSD_MAX: usize = 8192 / Self::BYTES;

            #[inline(always)]
            fn to_key(self) -> Self::Key {
                let $x = self;
                $key_expr
            }

            #[inline(always)]
            fn byte_at(self, byte_idx: usize) -> usize {
                ((self.to_key() >> (8 * byte_idx)) & 255) as usize
            }

            fn xor_diff_mask(v: &[Self]) -> Self::Key {
                let Some(first) = v.first() else { return 0 };
                let first = first.to_key();
                v.iter().fold(0, |bits, x| bits | (x.to_key() ^ first))
            }

            fn varying_bytes_and_top(v: &[Self]) -> (usize, usize) {
                let mut diff = Self::xor_diff_mask(v);
                if diff == 0 {
                    return (0, 0);
                }
                let top = diff.ilog2() as usize / 8;
                let mut count = 0usize;
                for _ in 0..Self::BYTES {
                    if (diff & 0xff) != 0 {
                        count += 1;
                    }
                    diff >>= 8;
                }
                (count, top)
            }

            // Keep the scratch frame out of the recursive MSD path.
            #[inline(never)]
            fn lsd_radix_stack(v: &mut [Self], bytes: usize) {
                let mut tmp = [MaybeUninit::uninit(); Self::STACK_LSD_MAX];
                let mut hist = [[0u16; 256]; Self::BYTES];
                lsd(v, &mut tmp, &mut hist[..bytes]);
            }
        }
    };
}

radix_int!(u32, u32, x => x);
radix_int!(i32, u32, x => x.cast_unsigned() ^ (1 << (i32::BITS - 1)));
radix_int!(u64, u64, x => x);
radix_int!(i64, u64, x => x.cast_unsigned() ^ (1 << (i64::BITS - 1)));

fn sort_large<T: RadixInt>(v: &mut [T]) -> bool {
    if v.len() > T::STACK_LSD_MAX {
        return false;
    }
    let (run, descending) = super::find_existing_run(v, &mut T::lt);
    if run == v.len() {
        if descending {
            v.reverse();
        }
        return true;
    }
    let (varying, top_byte) = T::varying_bytes_and_top(v);
    if varying == 0 {
        return true;
    }
    // Each LSD pass is O(n) vs O(n log n) ipnsort. Only take stack LSD when
    // the number of varying bytes pays off for this length (64 * d^2 crossover).
    let min_len = 64usize.saturating_mul(varying).saturating_mul(varying);
    if v.len() < min_len {
        return false;
    }
    T::lsd_radix_stack(v, top_byte + 1);
    true
}

fn lsd<T: RadixInt>(v: &mut [T], tmp: &mut [MaybeUninit<T>], hist: &mut [[u16; 256]]) {
    let len = v.len();
    assert!(len <= tmp.len() && len <= u16::MAX as usize);
    for &x in v.iter() {
        for (byte, counts) in hist.iter_mut().enumerate() {
            counts[x.byte_at(byte)] += 1;
        }
    }

    let base = v.as_mut_ptr();
    let mut src = base;
    let mut dst = tmp.as_mut_ptr().cast::<T>();
    for (byte, counts) in hist.iter_mut().enumerate() {
        if counts.contains(&(len as u16)) {
            continue;
        }
        let mut start = 0;
        for count in counts.iter_mut() {
            let n = *count;
            *count = start;
            start += n;
        }
        for i in 0..len {
            // SAFETY: src starts at v. Each scatter fills the entire other buffer
            // once, preserving the multiset and thus every later histogram.
            unsafe {
                let x = src.add(i).read();
                // byte_at masks to 0..256. Each cursor advances exactly its
                // original count, so its writes stay in its disjoint prefix range.
                let next = counts.get_unchecked_mut(x.byte_at(byte));
                dst.add(usize::from(*next)).write(x);
                *next += 1;
            }
        }
        crate::mem::swap(&mut src, &mut dst);
    }
    if src != base {
        // SAFETY: The final scatter initialized len elements in disjoint scratch.
        unsafe { ptr::copy_nonoverlapping(src, base, len) };
    }
}

#[inline(always)]
fn cswap<T: Copy + Ord>(a: &mut T, b: &mut T) {
    let lt = *b < *a;
    let lo = select_unpredictable(lt, *b, *a);
    let hi = select_unpredictable(lt, *a, *b);
    *a = lo;
    *b = hi;
}

fn sort_small_le32<T: Copy + Ord>(v: &mut [T]) {
    if v.len() <= 16 {
        sort_small_le16(v);
    } else {
        sort_halves(v);
    }
}

fn sort_halves<T: Copy + Ord>(v: &mut [T]) {
    let (left, right) = v.split_at_mut(v.len() / 2);
    sort_small_le16(left);
    sort_small_le16(right);
    // The minimum of a bitonic run with a central peak is always at an
    // endpoint, even after one half is exhausted. Leave the final item alone.
    right.reverse();
    let mut tmp = [MaybeUninit::uninit(); 32];
    let len = v.len();
    let (mut lo, mut hi) = (0, len - 1);
    for slot in &mut tmp[..len - 1] {
        let take_right = v[hi] < v[lo];
        slot.write(select_unpredictable(take_right, v[hi], v[lo]));
        lo += usize::from(!take_right);
        hi -= usize::from(take_right);
    }
    tmp[len - 1].write(v[lo]);
    // SAFETY: The loop and final write initialized len slots in separate scratch.
    unsafe { ptr::copy_nonoverlapping(tmp.as_ptr().cast::<T>(), v.as_mut_ptr(), len) };
}

// In multiline networks each line is one independent layer. See Bert Dobbelaere's catalog:
// https://bertdobbelaere.github.io/sorting_networks.html#N16L60D10
fn sort_small_le16<T: Copy + Ord>(v: &mut [T]) {
    macro_rules! network {
        ($($a:literal $b:literal),+ $(,)?) => {{
            $(
                let (left, right) = v.split_at_mut($b);
                cswap(&mut left[$a], &mut right[0]);
            )+
        }};
    }

    match v.len() {
        0 | 1 => {}
        2 => network!(0 1),
        3 => network!(0 1, 0 2, 1 2),
        4 => network!(0 2, 1 3, 0 1, 2 3, 1 2),
        5 => network!(
            0 3, 1 4,
            0 2, 1 3,
            0 1, 2 4,
            1 2, 3 4,
            2 3,
        ),
        6 => network!(
            0 5, 1 3, 2 4,
            1 2, 3 4,
            0 3, 2 5,
            0 1, 2 3, 4 5,
            1 2, 3 4,
        ),
        7 => network!(
            0 6, 2 3, 4 5,
            0 2, 1 4, 3 6,
            0 1, 2 5, 3 4,
            1 2, 4 6,
            2 3, 4 5,
            1 2, 3 4, 5 6,
        ),
        8 => network!(
            0 2, 1 3, 4 6, 5 7,
            0 4, 1 5, 2 6, 3 7,
            0 1, 2 3, 4 5, 6 7,
            2 4, 3 5,
            1 4, 3 6,
            1 2, 3 4, 5 6,
        ),
        16 => network!(
            0 13, 1 12, 2 15, 3 14, 4 8, 5 6, 7 11, 9 10,
            0 5, 1 7, 2 9, 3 4, 6 13, 8 14, 10 15, 11 12,
            0 1, 2 3, 4 5, 6 8, 7 9, 10 11, 12 13, 14 15,
            0 2, 1 3, 4 10, 5 11, 6 7, 8 9, 12 14, 13 15,
            1 2, 3 12, 4 6, 5 7, 8 10, 9 11, 13 14,
            1 4, 2 6, 5 8, 7 10, 9 13, 11 14,
            2 4, 3 6, 9 12, 11 13,
            3 5, 6 8, 7 9, 10 12,
            3 4, 5 6, 7 8, 9 10, 11 12,
            6 7, 8 9,
        ),
        _ => sort_halves(v),
    }
}
