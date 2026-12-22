//! fastrand = { version = "=2.5.0", default-features = false, features = ["alloc"] }
use fastrand::Rng;
fn main() {
    let mut r = Rng::with_seed(7);
    println!("{} {} {} {}", r.u32(..), r.u64(10..20), r.i8(-5..=5), r.i128(..));
    println!("{} {} {} {:?}", r.f64(), r.f32(), r.bool(), r.char('a'..'€'));
    println!("{}{}{}", r.alphanumeric(), r.digit(16), r.lowercase());
    let mut v: Vec<u8> = (0..20).collect();
    r.shuffle(&mut v);
    println!("{v:?} {:?} {:?}", r.choice(&v), r.choose_multiple(0..100, 5));
    let mut bytes = [0; 13];
    r.fill(&mut bytes);
    println!("{bytes:?} {} {}", r.fork().u16(..), r.get_seed());
    println!("{}", std::panic::catch_unwind(|| Rng::with_seed(1).u8(5..5)).is_err());
}
