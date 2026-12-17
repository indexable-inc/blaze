// Carry propagation, radix multiplication and power-of-two capacity rounding.
const CARRY: bool = 255u8.overflowing_add(1).1;
const LOW: u8 = 255u8.overflowing_add(1).0;
const BORROW: bool = 0u16.overflowing_sub(1).1;
const DIFFERENCE: i8 = (-128i8).overflowing_sub(1).0;
const PRODUCT: u128 = (1u128 << 127).overflowing_mul(2).0;
const HIGH: bool = (1u128 << 127).overflowing_mul(2).1;
const FITS: bool = 15u128.overflowing_mul(16).1;
const EMPTY: usize = 0usize.checked_next_power_of_two().unwrap();
const ROUNDED: u8 = 127u8.checked_next_power_of_two().unwrap();
const TOO_LARGE: bool = 129u8.checked_next_power_of_two().is_none();
const NEGATIVE_DELTA: u8 = 128u8.checked_add_signed(i8::MIN).unwrap();
const CLAMPED: u32 = 1u32.saturating_add_signed(-2i32);

fn main() {
    assert!(CARRY);
    assert_eq!(LOW, 0u8);
    assert!(BORROW);
    assert_eq!(DIFFERENCE, 127i8);
    assert_eq!(PRODUCT, 0u128);
    assert!(HIGH);
    assert!(!FITS);
    assert_eq!(EMPTY, 1usize);
    assert_eq!(ROUNDED, 128u8);
    assert!(TOO_LARGE);
    assert_eq!(NEGATIVE_DELTA, 0u8);
    assert_eq!(CLAMPED, 0u32);
    assert_eq!(128u8.checked_add_signed(i8::MIN).unwrap(), 0u8);
    assert!(127u8.checked_add_signed(i8::MIN).is_none());
    assert!(usize::MAX.checked_add_signed(1isize).is_none());
    assert_eq!(9u64.checked_add_signed(-4i64).unwrap(), 5u64);
    assert_eq!(0u32.saturating_add_signed(-1i32), 0u32);
    assert_eq!(u32::MAX.saturating_add_signed(1i32), u32::MAX);
    assert_eq!(u128::MAX.saturating_add_signed(i128::MIN), (1u128 << 127) - 1);
}
