//! bit-set = "=0.11.1"
//! bit-vec = "=0.10.2"
use bit_set::BitSet; use bit_vec::BitVec;
fn main() {
    let a: BitSet = [1, 5, 31, 32, 64, 100].into_iter().collect(); let b: BitSet = [5, 32, 99].into_iter().collect();
    println!("{a:?} {:?} {:?}", a.union(&b).collect::<Vec<_>>(), a.intersection(&b).collect::<Vec<_>>());
    println!("{:?} {:?} {} {}", a.difference(&b).collect::<Vec<_>>(), a.symmetric_difference(&b).collect::<Vec<_>>(), a.is_subset(&b), a.contains(64));
    let mut c = a.clone(); println!("{} {}", c.insert(3), c.remove(1)); c.union_with(&b); println!("{c:?} {}", c > a);
    let mut v = BitVec::from_bytes(&[0b1010_0101, 0xf0]); println!("{v:?} {} {} {:?}", v.count_ones(), v.len(), v.to_bytes());
    v.push(true); v.set(1, true); v.negate(); v.grow(20, false); println!("{v:?} {:?} {:?} {} {}", v.get(3), v.get(99), v.any(), v.all());
    println!("{:?}", v.split_off(9)); println!("{v:?}"); println!("{:?} {}", v.pop(), v.remove(0)); println!("{:?} {}", v, BitVec::from_fn(70, |i| i % 3 == 0));
    let mut w = BitVec::from_elem(9, true); w.truncate(v.len()); println!("{:?} {}", w.xor(&v), v.eq_vec(&[true; 7]));
}
