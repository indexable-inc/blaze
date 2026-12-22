//! num-traits = "=0.2.19"
use num_traits::{Bounded, CheckedAdd, CheckedMul, Float, FromPrimitive, Num, One, PrimInt, Saturating, Signed, ToPrimitive, WrappingMul, Zero, clamp, pow};
fn sum<T: Num + Copy>(v: &[T]) -> T { v.iter().fold(T::zero(), |a, &b| a + b * b) }
fn bits<T: PrimInt + std::fmt::Debug>(x: T) -> String { format!("{} {} {} {:?} {:?}", x.count_ones(), x.leading_zeros(), x.trailing_zeros(), x.swap_bytes(), x.rotate_left(3)) }
fn main() {
    println!("{} {} {}", sum(&[1u8, 2, 3]), sum(&[1.5f32, -2.25]), sum(&[-7i64, 9]));
    println!("{} | {} | {}", bits(0x1234u16), bits(-5i32), bits(u128::MAX / 3));
    println!("{:?} {:?} {:?}", CheckedAdd::checked_add(&200u8, &60), CheckedAdd::checked_add(&200u8, &50), CheckedMul::checked_mul(&i64::MAX, &2));
    println!("{:?} {:?} {:?} {:?}", 300i32.to_u8(), (-1i32).to_u64(), 3.99f64.to_i8(), f64::NAN.to_i32());
    println!("{:?} {:?} {:?}", u8::from_f64(255.9), i16::from_i64(40000), char::from_u32(0x41));
    println!("{} {} {}", pow(3u64, 13), clamp(9, 1, 5), Signed::signum(&-4i8));
    for x in [0.1f64, -0.0, 1e300, 5e-324, f64::INFINITY] { println!("{:?} {:?} {:?}", x.integer_decode(), Float::sqrt(x), x.classify()); }
    println!("{:?} {:?}", i32::from_str_radix("-7f", 16), <f64 as Num>::from_str_radix("101.01", 2).unwrap());
    println!("{} {} {}", i8::min_value(), Saturating::saturating_add(120i8, 20), WrappingMul::wrapping_mul(&200u8, &3));
    println!("{} {}", u32::one().is_one(), f32::zero().is_zero());
}
