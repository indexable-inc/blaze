//! funty = "=2.0.0"
use funty::{Floating, Integral, Unsigned};
fn f<T: Integral>(x: T) -> String { format!("{} {} {:?} {:?} {}", T::BITS, x.count_ones(), x.checked_add(T::MAX), x.to_string(), x.wrapping_neg()) }
fn g<T: Floating>(x: T) -> String { format!("{} {} {}", x.sqrt(), x.floor(), T::EPSILON) }
fn main() { println!("{} | {} | {}", f(9u8), f(-3i32), f(1u128 << 90)); println!("{} | {}", g(2.25f32), g(6.25f64)); fn p<T: Unsigned>(x: T) -> bool { x.is_power_of_two() } println!("{} {}", p(64u16), p(65u64)); }
