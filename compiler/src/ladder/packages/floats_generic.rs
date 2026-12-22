use std::hint::black_box as bb;
#[inline(never)] fn one<T: Clone + std::ops::Mul<Output = T>>(a: T, b: T) -> T { a.clone() * b.clone() }
#[inline(never)] fn oneb<T: Clone + std::ops::Mul<Output = T>>(a: T, b: T) -> T { a.clone() * b }
#[inline(never)] fn two<T: std::ops::Mul<Output = T>>(a: T, b: T) -> T { a * b }
#[inline(never)] fn three<T: Clone>(a: T) -> T { a.clone() }
#[inline(never)] fn four(a: f64, b: f64) -> f64 { a.clone() * b }
#[inline(never)] fn five<T: std::ops::Mul<Output = T> + Copy>(a: &T, b: &T) -> T { *a * *b }
#[inline(never)] fn six<T: std::ops::Mul<Output = T> + Clone>(a: &T, b: &T) -> T { a.clone() * b.clone() }
fn main() { let z = bb(1.5f64); println!("{:e} {:e} {:e} {:e} {:e} {:e} {:e}", one(z, z), oneb(z, z), two(z, z), three(z), four(z, z), five(&z, &z), six(&z, &z)); println!("{:e}", one(bb(1.5f32), 2.0));  }
