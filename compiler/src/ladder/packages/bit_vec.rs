//! bit-vec = "=0.10.2"
use bit_vec::BitVec;
fn main() {
    let mut a = BitVec::from_elem(70, false); for i in (0..70).step_by(3) { a.set(i, true); } let mut b = BitVec::from_bytes(&[0b1010_0000, 0xff, 1, 2, 3, 4, 5, 6]); b.grow(6, true);
    println!("{a:?}\n{b:?} {} {}", b.len(), b.all()); let mut c = a.clone(); println!("{}", c.and(&b)); println!("{c:?}"); c.or(&a); println!("{c:?}"); c.difference(&b); println!("{:?}", c.to_bytes());
    c.negate(); c.truncate(40); println!("{c:?} {:?} {:?}", c.pop(), c.get(38)); let d = c.split_off(33); println!("{d:?} {:?}", c.iter().filter(|x| *x).count()); a.push(true); println!("{} {}", a > b, a.blocks().map(|x| x.count_ones()).sum::<u32>());
}
