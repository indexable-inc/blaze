//! num-bigint = "=0.4.8"
//! num-integer = "=0.1.47"
//! num-rational = "=0.4.2"
//! num-complex = "=0.4.6"
//! num-traits = "=0.2.19"
//! ordered-float = "=5.5.1"
//! half = "=2.7.1"
use {num_bigint::{BigInt, BigUint, Sign}, num_complex::Complex, num_integer::{Integer, Roots}, num_rational::Ratio, num_traits::*};
fn power<T: One + Copy + CheckedMul>(x: T, n: usize) -> Option<T> { checked_pow(x, n) }
fn main() {
    let f = (1..=60u32).fold(BigUint::one(), |a, x| a * x); println!("{f} {f:x} {}", f.bits()); let (q, r) = f.div_rem(&BigUint::from(10u8).pow(41u32)); println!("{q} {r} {}", f.sqrt());
    let a: BigInt = "-123456789012345678901234567890".parse().unwrap(); println!("{} {} {:?} {}", &a % 97, a.mod_floor(&97.into()), a.sign() == Sign::Minus, (&a >> 65u32) ^ BigInt::from(5)); println!("{:?} {}", a.to_i64(), a.to_f64().unwrap()); println!("{}", BigUint::from(3u8).modpow(&f, &BigUint::from(1_000_000_007u32)));
    println!("{:?} {:?}", power(3u8, 5), power(3u8, 6)); println!("{:?}", 240i64.extended_gcd(&46)); println!("{} {} {}", (-7i32).div_floor(&2), 1000u32.cbrt(), 12u8.lcm(&18)); println!("{:?} {:?} {:?}", 300i32.to_u8(), u8::from_f32(255.9), <i8 as NumCast>::from(-129i64)); println!("{} {}", f64::from_str_radix("-ff.8", 16).unwrap(), Saturating::saturating_add(250u8, 10));
    let r = Ratio::new(-6i32, 8); println!("{r} {} {} {}", r + Ratio::new(1, 3), Ratio::pow(&r, -3), r.round()); println!("{:?}", Ratio::<i64>::approximate_float(3.14159265f64)); let c = Complex::new(1.0f64, -2.0); println!("{c} {} {} {:.6}", c * c, c.norm_sqr(), (c / Complex::i()).exp()); println!("{:?}", "3-4i".parse::<Complex<i32>>());
    let mut v = [2.5, f64::NAN, -0.0, 0.0, f64::NEG_INFINITY].map(ordered_float::OrderedFloat); v.sort(); println!("{v:?}"); println!("{:?}", ordered_float::NotNan::new(f32::NAN)); let h = half::f16::from_f32(0.1); println!("{h} {:#x} {} {}", h.to_bits(), half::bf16::from_f32(3.14159), half::f16::MAX.to_f32() + (h * h).to_f32());
}
