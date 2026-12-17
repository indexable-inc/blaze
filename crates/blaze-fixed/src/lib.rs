//! Zero-dependency, `#![no_std]` `core`-only primitives shared across `blaze-machine` and
//! `blaze-own` (Rule 30: one concept, one home):
//!
//! - [`FixedVec<T, N>`], [`Full<T>`], [`IntoIter<T, N>`] (aliased as [`FixedIntoIter`]), and
//!   [`FixedIter`]: inline fixed-capacity vector with zero heap allocation.
//! - [`Brand<'id>`] and [`with_brand`]: zero-sized invariant lifetime branding.
//! - [`Planted`], [`Plants`], [`NoPlant`], and [`Plant`]: the zero-overhead planted-bug seam
//!   (D165, rule 78).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![deny(unsafe_code)]
#![blaze::trust(
    unsafe,
    reason = "FixedVec and IntoIter track initialized slots explicitly; Brand::of_arena_borrow requires a live arena"
)]

pub mod brand;
pub mod fixed;
pub mod planted;

pub use brand::{Brand, with_brand};
pub use fixed::{FixedIntoIter, FixedIter, FixedVec, Full, IntoIter};
pub use planted::{NoPlant, Plant, Planted, Plants};

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum SamplePlant {
        None,
        Flip,
    }
    impl Plants for SamplePlant {}

    #[test]
    fn zero_sized_values_still_use_one_slot_each() {
        let mut empty = FixedVec::<(), 0>::new();
        assert!(empty.is_empty() && empty.is_full());
        assert_eq!(empty.push(()), Err(Full { value: (), cap: 0 }));
        assert_eq!(empty.pop(), None);

        let mut one = FixedVec::<(), 1>::new();
        assert_eq!(one.push(()), Ok(()));
        assert_eq!(one.try_push(()), Err(()));
        let mut iter = one.into_iter();
        assert_eq!(iter.next_back(), Some(()));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn rejected_insertions_and_oversized_truncation_preserve_live_slots() {
        let mut v = FixedVec::<u32, 2>::new();
        assert_eq!(v.insert_shift(0, 10), Ok(()));
        for index in [2, usize::MAX] {
            assert_eq!(v.insert_shift(index, 20), Err(Full { value: 20, cap: 2 }));
            assert_eq!(v.as_slice(), &[10]);
        }
        assert_eq!(v.insert_shift(1, 20), Ok(()));
        assert_eq!(v.insert_shift(0, 30), Err(Full { value: 30, cap: 2 }));
        v.truncate(usize::MAX);
        assert_eq!(v.as_slice(), &[10, 20]);
    }

    #[test]
    fn fixed_vec_push_pop_shift_swap_retain_and_iter() {
        let mut v: FixedVec<u32, 4> = FixedVec::new();
        assert!(v.is_empty());
        assert_eq!(v.capacity(), 4);
        assert_eq!(v.push(10), Ok(()));
        assert_eq!(v.try_push(20), Ok(()));
        assert_eq!(v.try_extend([30, 40]), Ok(()));
        assert!(v.is_full());
        assert_eq!(v.push(50), Err(Full { value: 50, cap: 4 }));
        assert_eq!(v.try_push(50), Err(50));
        assert_eq!(v.as_slice(), &[10, 20, 30, 40]);
        assert_eq!(v.first(), Some(&10));
        assert_eq!(v.last(), Some(&40));
        assert_eq!(v.remove_shift(1), 20);
        assert_eq!(v.as_slice(), &[10, 30, 40]);
        assert_eq!(v.insert_shift(1, 25), Ok(()));
        assert_eq!(v.as_slice(), &[10, 25, 30, 40]);
        assert_eq!(v.remove_swap(0), 10);
        assert_eq!(v.as_slice(), &[40, 25, 30]);
        v.retain(|x| *x >= 30);
        assert_eq!(v.as_slice(), &[40, 30]);
        let cloned = v.clone();
        assert_eq!(cloned, v);
        let mut iter = cloned.into_iter();
        assert_eq!(iter.next(), Some(40));
        assert_eq!(iter.next_back(), Some(30));
        assert_eq!(iter.next(), None);
        assert_eq!(v.pop(), Some(30));
        v.clear();
        assert!(v.is_empty());
    }

    #[test]
    fn brand_and_planted_seam() {
        let ok = with_brand(|b| {
            let b2 = b;
            b == b2
        });
        assert!(ok);
        assert!(!NoPlant.has(SamplePlant::Flip));
        assert!(!SamplePlant::None.has(SamplePlant::Flip));
        assert!(SamplePlant::Flip.has(SamplePlant::Flip));
        assert!(Plant(SamplePlant::Flip).has(SamplePlant::Flip));
        assert!(!Plant(SamplePlant::None).has(SamplePlant::Flip));
    }
}
