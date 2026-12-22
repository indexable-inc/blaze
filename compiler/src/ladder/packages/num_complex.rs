//! num-complex = "=0.4.6"
use num_complex::{Complex, Complex64, c64};
fn show(z: Complex64) -> String { format!("{:.9} {:.9}", z.re, z.im) }
fn main() {
    let a = c64(1.5, -2.0); let b: Complex64 = "3-4i".parse().unwrap();
    println!("{} {} {} {} {}", a + b, a * b, a / b, -a, a.conj());
    println!("{} {} {}", b.norm(), b.norm_sqr(), b.l1_norm());
    for z in [a, b, c64(-1.0, 0.0), c64(0.0, 1.0)] { println!("{} | {} | {} | {} | {}", show(z.sqrt()), show(z.exp()), show(z.ln()), show(z.powi(5)), show(z.sinh())); }
    let (r, t) = b.to_polar(); println!("{r:.6} {t:.6} {}", show(Complex::from_polar(r, t)));
    println!("{:?} {:.2} {:e}", Complex::new(3i32, -4).powu(4), b, a);
    println!("{:?} {:?}", "1+2j".parse::<Complex<i32>>(), "x".parse::<Complex64>().is_err());
    println!("{}", (0..8).map(|k| Complex64::cis(k as f64)).sum::<Complex64>().re.to_bits() != 0);
}
