//! num-bigint = "=0.5.1"
use num_bigint::{BigInt, BigUint, Sign};
fn main() {
    let mut f = BigUint::from(1u32);
    for i in 1..=60u32 { f *= i; }
    println!("{f}\n{f:x}\n{:?}", f.to_bytes_le());
    let a: BigInt = "-123456789012345678901234567890123456789".parse().unwrap();
    let b = BigInt::from(987654321987654321i64);
    println!("{} {} {} {}", &a + &b, &a - &b, &a * &b, &a / &b);
    println!("{} {} {}", &a % &b, -(&a), a.pow(3));
    println!("{:?} {:?}", a.sign(), BigInt::from_bytes_be(Sign::Minus, &[1, 2, 3, 4, 5, 6, 7, 8, 9]));
    println!("{} {}", &a >> 13, BigInt::from(-5) << 70);
    println!("{} {} {}", &a & &b, &a | &b, &a ^ &b);
    let p = (BigUint::from(1u8) << 127u32) - 1u8;
    println!("{} {}", BigUint::from(3u8).modpow(&(&p - 1u8), &p), f.modpow(&BigUint::from(65537u32), &p));
    println!("{} {} {}", f.sqrt(), f.cbrt(), f.nth_root(7));
    println!("{} {:?}", f.to_str_radix(36), BigUint::parse_bytes(b"zz_9", 36));
    let big = BigUint::parse_bytes("9".repeat(400).as_bytes(), 10).unwrap();
    let sq = &big * &big;
    println!("{} {}", sq.bits(), &sq / &big == big);
    println!("{:?} {:?} {:?}", u64::try_from(&f), i32::try_from(BigInt::from(-7)), "12x".parse::<BigInt>().map_err(|e| e.to_string()));
    println!("{:?} {:?}", f.trailing_zeros(), a.modinv(&BigInt::from(1000003)));
}
