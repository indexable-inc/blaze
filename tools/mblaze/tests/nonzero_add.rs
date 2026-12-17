use core::num::NonZeroU8 as Nz;
use core::num::{NonZero, NonZeroI8, NonZeroI32, NonZeroI128, NonZeroIsize, NonZeroUsize, NonZeroU128};

const ALIASED_MAX: u8 = Nz::MAX.get();
const NEGATIVE: NonZeroI32 = NonZeroI32::new(-1i32).unwrap();
const CANCELLED: bool = NEGATIVE.checked_add(1).is_none();
const SUM: NonZeroI32 = NEGATIVE.checked_add(3).unwrap();
const SUM_OVERFLOW: bool = NonZeroI8::MAX.checked_add(1).is_none();
const SIGNED_MAX: isize = NonZeroIsize::MAX.get();
const UNSIGNED_MAX: usize = NonZeroUsize::MAX.get();
const WIDE: u128 = NonZeroU128::new(18446744073709551615u128).unwrap().checked_add(1).unwrap().get();

fn increment(depth: &NonZeroUsize) -> Option<NonZeroUsize> {
    depth.checked_add(1)
}

fn main() {
    assert_eq!(ALIASED_MAX, u8::MAX);
    assert!(CANCELLED);
    assert_eq!(SUM.get(), 2i32);
    assert!(SUM_OVERFLOW);
    assert_eq!(WIDE, 18446744073709551616u128);
    assert_eq!(increment(&NonZeroUsize::MIN).unwrap().get(), 2usize);
    assert!(increment(&NonZeroUsize::MAX).is_none());
    assert_eq!(NonZeroIsize::MAX.get(), SIGNED_MAX);
    assert_eq!(NonZeroUsize::MAX.get(), UNSIGNED_MAX);
    assert_eq!(SIGNED_MAX, isize::MAX);
    assert_eq!(UNSIGNED_MAX, usize::MAX);
    assert!(NonZeroIsize::MAX.checked_add(1).is_none());

    let signed = NonZeroI8::new(-3i8).unwrap();
    assert!(signed.checked_add(3).is_none());
    assert_eq!(signed.checked_add(4).unwrap().get(), 1i8);
    assert!(signed.checked_add(-126i8).is_none());

    let unsigned = NonZero::<u16>::new(65534u16).unwrap();
    assert_eq!(unsigned.checked_add(1).unwrap().get(), 65535u16);
    assert!(unsigned.checked_add(2).is_none());
    let negative = NonZero::<i32>::new(-1i32).unwrap();
    assert!(negative.checked_add(1).is_none());
    assert_eq!(negative.checked_add(0).unwrap().get(), -1i32);

    let wide = NonZeroU128::new(18446744073709551615u128).unwrap();
    assert_eq!(wide.checked_add(1).unwrap().get(), 18446744073709551616u128);
    assert!(wide.checked_add(u128::MAX).is_none());
    assert!(NonZeroU128::MAX.checked_add(1).is_none());
    assert_eq!(NonZeroU128::MIN.checked_add(1).unwrap().get(), 2u128);
    assert!(NonZeroI128::MIN.checked_add(-1).is_none());
    let high = NonZero::<i128>::new(18446744073709551616i128).unwrap();
    assert!(high.checked_add(-18446744073709551616i128).is_none());
    assert!(high.checked_add(i128::MAX).is_none());
}
