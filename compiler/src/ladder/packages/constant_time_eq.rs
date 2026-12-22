//! constant_time_eq = "=0.6.2"
fn main() {
    let a: Vec<u8> = (0..100).collect(); let mut b = a.clone(); println!("{}", constant_time_eq::constant_time_eq(&a, &b)); for i in [0, 15, 16, 63, 99] { b[i] ^= 128; print!("{} ", constant_time_eq::constant_time_eq(&a, &b)); b[i] ^= 128; } println!("{}", constant_time_eq::constant_time_eq(&a[1..], &b));
    println!("{} {} {}", constant_time_eq::constant_time_eq_16(&[1; 16], &[1; 16]), constant_time_eq::constant_time_eq_32(&[1; 32], &[2; 32]), constant_time_eq::constant_time_eq_n(&[1u8, 2, 3], &[1, 2, 3]));
}
