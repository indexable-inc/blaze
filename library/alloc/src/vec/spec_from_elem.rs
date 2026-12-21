use core::ptr;

use super::{IsZero, Vec};
use crate::alloc::Allocator;
use crate::raw_vec::RawVec;

// Specialization trait used for Vec::from_elem
pub(super) trait SpecFromElem: Sized {
    fn from_elem<A: Allocator>(elem: Self, n: usize, alloc: A) -> Vec<Self, A>;
}

impl<T: Clone> SpecFromElem for T {
    default fn from_elem<A: Allocator>(elem: Self, n: usize, alloc: A) -> Vec<Self, A> {
        let mut v = Vec::with_capacity_in(n, alloc);
        v.extend_with(n, elem);
        v
    }
}

impl<T: Clone + IsZero> SpecFromElem for T {
    #[inline]
    default fn from_elem<A: Allocator>(elem: T, n: usize, alloc: A) -> Vec<T, A> {
        if elem.is_zero() {
            return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        }
        let mut v = Vec::with_capacity_in(n, alloc);
        v.extend_with(n, elem);
        v
    }
}

impl SpecFromElem for i8 {
    #[inline]
    fn from_elem<A: Allocator>(elem: i8, n: usize, alloc: A) -> Vec<i8, A> {
        if elem == 0 {
            return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        }
        let mut v = Vec::with_capacity_in(n, alloc);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::write_bytes(v.as_mut_ptr(), elem as u8, n);
            v.set_len(n);
        }
        v
    }
}

impl SpecFromElem for u8 {
    #[inline]
    fn from_elem<A: Allocator>(elem: u8, n: usize, alloc: A) -> Vec<u8, A> {
        if elem == 0 {
            return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        }
        let mut v = Vec::with_capacity_in(n, alloc);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::write_bytes(v.as_mut_ptr(), elem, n);
            v.set_len(n);
        }
        v
    }
}

// A better way would be to implement this for all ZSTs which are `Copy` and have trivial `Clone`
// but the latter cannot be detected currently
impl SpecFromElem for () {
    #[inline]
    fn from_elem<A: Allocator>(_elem: (), n: usize, alloc: A) -> Vec<(), A> {
        let mut v = Vec::with_capacity_in(n, alloc);
        // SAFETY: the capacity has just been set to `n`
        // and `()` is a ZST with trivial `Clone` implementation
        unsafe {
            v.set_len(n);
        }
        v
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
mod neon {
    use core::arch::aarch64::{
        vdupq_n_u16, vdupq_n_u32, vdupq_n_u64, vst1q_u16, vst1q_u32, vst1q_u64,
    };

    use super::{Allocator, IsZero, RawVec, SpecFromElem, Vec};

    macro_rules! impl_fill {
        ($bits:ty, $dup:ident, $store:ident, $($ty:ty),+) => {$(
            impl SpecFromElem for $ty {
                #[inline]
                fn from_elem<A: Allocator>(elem: Self, n: usize, alloc: A) -> Vec<Self, A> {
                    if elem.is_zero() {
                        return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
                    }
                    let mut v = Vec::with_capacity_in(n, alloc);
                    if n < 16 {
                        v.extend_with(n, elem);
                        return v;
                    }

                    // Preserve the exact bits of negative zero and NaNs.
                    const LANES: usize = 16 / core::mem::size_of::<$bits>();
                    let dst = v.as_mut_ptr().cast::<$bits>();
                    let mut i = 0;
                    // SAFETY: The allocation holds n elements of the same size and alignment
                    // as $bits. Each store fits in that range. The last vector may overlap
                    // earlier stores, but writes the same bits and n >= 16 >= LANES.
                    unsafe {
                        let value = $dup(<$bits>::from_ne_bytes(elem.to_ne_bytes()));
                        while n - i >= 4 * LANES {
                            $store(dst.add(i), value);
                            $store(dst.add(i + LANES), value);
                            $store(dst.add(i + 2 * LANES), value);
                            $store(dst.add(i + 3 * LANES), value);
                            i += 4 * LANES;
                        }
                        while n - i >= LANES {
                            $store(dst.add(i), value);
                            i += LANES;
                        }
                        if i != n {
                            $store(dst.add(n - LANES), value);
                        }
                        v.set_len(n);
                    }
                    v
                }
            }
        )+};
    }

    impl_fill!(u16, vdupq_n_u16, vst1q_u16, u16, i16);
    impl_fill!(u32, vdupq_n_u32, vst1q_u32, u32, i32, f32);
    impl_fill!(u64, vdupq_n_u64, vst1q_u64, u64, i64, f64);
}
