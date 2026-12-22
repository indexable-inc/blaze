//! bumpalo = { version = "=3.20.4", features = ["collections", "boxed"] }
use bumpalo::{collections::{String, Vec}, Bump};
struct D(u8);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); } }
fn main() {
    let mut b = Bump::with_capacity(64);
    {
        let x = b.alloc(41u64); *x += 1; let s = b.alloc_str("héllo"); let t = b.alloc_slice_fill_with(10, |i| i * i); println!("{x} {s} {t:?} {:?}", b.alloc_slice_copy(&[1u8, 2, 3]));
        let mut v = Vec::new_in(&b); v.extend(0..300u32); v.retain(|x| x % 7 == 0); v.insert(2, 1000); v.swap_remove(0); v.dedup(); println!("{v:?}"); let d: std::vec::Vec<_> = v.drain(1..4).collect(); println!("{d:?} {}", v.len());
        let mut s = String::new_in(&b); s.push_str("ab日"); s.insert(1, 'é'); println!("{s}"); println!("{:?} {}", s.pop(), bumpalo::format!(in &b, "{}-{:03}", s, 7)); println!("{:?}", bumpalo::vec![in &b; "x".to_string(); 3]);
        { let _b = bumpalo::boxed::Box::new_in(D(1), &b); b.alloc(D(2)); println!("end"); } println!("{} {:?}", b.allocated_bytes() > 0, b.alloc_try_with(|| if s.len() > 100 { Ok(1) } else { Err("no") }));
    }
    b.reset(); println!("{}", *b.alloc_with(|| 5i8)); b.set_allocation_limit(Some(0)); println!("{:?}", b.try_alloc([0u8; 9000]).is_err());
}
