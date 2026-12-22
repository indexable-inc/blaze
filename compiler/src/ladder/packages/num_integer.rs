//! num-integer = "=0.1.47"
use num_integer::{Average, ExtendedGcd, Integer, Roots, binomial, div_ceil, div_floor, gcd, lcm, multinomial, sqrt};
fn main() {
    for (a, b) in [(12i32, 18), (-12, 18), (7, -3), (-7, 3), (-7, -3), (0, 5)] {
        let ExtendedGcd { gcd: g, x, y, .. } = a.extended_gcd(&b);
        println!("{a} {b}: {} {} {:?} {:?} {} {} {g} {x} {y}", gcd(a, b), lcm(a, b), a.div_rem(&b), a.div_mod_floor(&b), div_floor(a, b), div_ceil(a, b));
    }
    for n in [0u64, 1, 2, 24, 25, 26, 1 << 40, u64::MAX] { println!("{n}: {} {} {}", sqrt(n), n.cbrt(), n.nth_root(5)); }
    println!("{} {} {}", (-1000i64).cbrt(), (-32i32).nth_root(5), u128::MAX.sqrt());
    println!("{} {}", binomial(60u64, 30), multinomial(&[3u32, 4, 5]));
    println!("{} {} {}", i32::MAX.average_floor(&(i32::MAX - 1)), (-3i8).average_ceil(&-8), Integer::next_multiple_of(&7u8, &4));
    println!("{:?}", num_integer::IterBinomial::new(10u32).collect::<Vec<_>>());
    println!("{} {} {}", 9i128.is_multiple_of(&3), 9.is_even(), 14u32.prev_multiple_of(&4));
}
