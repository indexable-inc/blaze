//! zeroize = "=1.9.2"
use zeroize::*;
struct Key([u8; 4], Vec<u16>);
impl Zeroize for Key { fn zeroize(&mut self) { self.0.zeroize(); self.1.zeroize(); } }
fn main() {
    let mut k = Key([1, 2, 3, 4], vec![5; 9]); k.zeroize(); println!("{:?} {:?} {}", k.0, k.1, k.1.capacity() >= 9); let mut s = String::from("secret"); s.zeroize(); println!("{s:?}");
    let mut o = Some(7u64); o.zeroize(); let mut a = [[1.5f32; 3]; 2]; a.zeroize(); let mut t = (1u8, 'x', true, -3i128); t.zeroize(); println!("{o:?} {a:?} {t:?}");
    let mut z = Zeroizing::new(vec![1, 2, 3]); z.push(4); println!("{z:?} {}", z.iter().sum::<i32>());
    let mut v = [9u8; 33]; v[1..30].zeroize(); println!("{v:?}"); let mut b: Box<[u32]> = vec![3; 5].into(); b.zeroize(); println!("{b:?}"); let mut n = std::num::NonZeroU8::new(200).unwrap(); n.zeroize(); println!("{n}");
}
