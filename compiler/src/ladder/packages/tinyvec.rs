//! tinyvec = { version = "=1.13.3", features = ["alloc"] }
use tinyvec::{ArrayVec, SliceVec, TinyVec, array_vec, tiny_vec};
fn main() {
    let mut a: ArrayVec<[i32; 5]> = array_vec!(1, 2, 3);
    a.insert(1, 9); a.push(4);
    println!("{a:?} {:?} {:?} {}", a.try_push(5), a.drain(1..3).collect::<Vec<_>>(), a.len());
    println!("{:?} {:?}", a.splice(0..1, [7, 8]).collect::<Vec<_>>(), a);
    let mut t: TinyVec<[String; 2]> = tiny_vec!("a".to_string());
    for n in 0..3 { t.push(n.to_string()); println!("{} {}", t.is_heap(), t.len()); }
    t.retain(|s| s != "1"); t.shrink_to_fit(); println!("{t:?} {}", t.is_heap());
    let mut store = [0u8; 4]; let mut s = SliceVec::from_slice_len(&mut store, 1); s.extend([5, 6]); s.swap_remove(0);
    println!("{s:?} {:?}", std::cmp::Ord::cmp(&a, &array_vec!(7, 8)));
    a.push(0); a.push(0); a.push(0);
}
