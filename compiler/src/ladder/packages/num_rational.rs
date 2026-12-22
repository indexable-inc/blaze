//! num-rational = "=0.4.2"
use num_rational::{Ratio, Rational64};
fn main() {
    let a = Rational64::new(6, -8); let b: Rational64 = "5/12".parse().unwrap();
    println!("{a} {b} {} {} {} {} {}", a + b, a - b, a * b, a / b, a % b);
    for r in [a, b, Ratio::new(7, 2), Ratio::new(-7, 2), Ratio::from_integer(3)] { println!("{} {} {} {} {} {:?}", r.floor(), r.ceil(), r.round(), r.trunc(), r.fract(), r); }
    println!("{} {} {:?}", a.pow(-3), a.recip(), a.partial_cmp(&b));
    println!("{:?} {:?}", Rational64::approximate_float(3.14159265358979), Ratio::<i32>::approximate_float(0.333f32));
    println!("{:?}", "1/0".parse::<Rational64>().map_err(|e| e.to_string()));
    let mut h = Rational64::from_integer(0); for i in 1..=20 { h += Ratio::new(1, i); } println!("{h} {:>12}|{:<12}|", b, a);
}
