//! arrayvec = "=0.7.9"
use arrayvec::{ArrayString, ArrayVec};
use std::fmt::Write;
struct Noisy(u32);
impl Drop for Noisy { fn drop(&mut self) { print!("-{} ", self.0); } }
fn main() {
    let mut v: ArrayVec<u32, 6> = (1..5).collect();
    v.insert(1, 9);
    println!("{v:?} {:?} {:?} {}", v.try_push(7), v.try_push(8), v.remaining_capacity());
    println!("{:?} {:?} {v:?}", v.swap_remove(0), v.pop_at(9));
    println!("{:?} {v:?}", v.drain(1..3).collect::<Vec<_>>());
    v.retain(|x| *x != 7);
    println!("{v:?} {:?} {:?}", v.try_extend_from_slice(&[1, 2, 3, 4, 5]), v.clone().into_inner());
    let mut n: ArrayVec<Noisy, 4> = (0..4).map(Noisy).collect();
    drop(n.remove(1)); n.truncate(2);
    println!("| {}", n.len());
    let mut it = n.into_iter();
    println!("{}", it.next().unwrap().0);
    drop(it);
    println!("|");
    let mut s = ArrayString::<8>::from("né").unwrap();
    println!("{s} {:?} {:?} {:?}", s.try_push_str("123456"), write!(s, "{}", 42), s.pop());
    s.push('ß');
    println!("{s:?} {} {:?}", s.len(), s.char_indices().collect::<Vec<_>>());
    println!("{:?}", std::panic::catch_unwind(move || { let mut v = v; loop { v.push(0) } }).unwrap_err().downcast_ref::<String>());
}
