//! roaring = "=0.12.0"
use roaring::{RoaringBitmap, RoaringTreemap};
fn main() {
    let a: RoaringBitmap = (0..200000).step_by(3).chain(1 << 20..(1 << 20) + 70000).collect(); let b: RoaringBitmap = (0..100000).step_by(2).chain([7, u32::MAX]).collect(); for x in [&a | &b, &a & &b, &a - &b, &a ^ &b] { println!("{} {:?} {:?} {:?} {}", x.len(), x.min(), x.max(), x.select(1000), x.rank(77777)); println!("{:x}", x.iter().fold(7u32, |h, v| h.wrapping_mul(31) ^ v)); }
    let mut v = vec![]; a.serialize_into(&mut v).unwrap(); println!("{} {} {:?}", v.len(), v.len() == a.serialized_size(), RoaringBitmap::deserialize_from(&v[..]).map(|x| x == a).unwrap()); let mut c = a.clone(); println!("{} {} {}", c.remove_range(5..1 << 20), c.insert(4), c.insert(4)); println!("{} {} {:?}", c.is_subset(&a), a.is_disjoint(&b), c.iter().rev().take(3).collect::<Vec<_>>()); println!("{:?}", RoaringBitmap::from([1, 5, 9])); let t: RoaringTreemap = [1, 1 << 40, u64::MAX].into_iter().collect(); println!("{t:?} {} {:?}", t.len(), t.rank(1 << 41)); println!("{} {}", a.intersection_len(&b), a.union_len(&b));
}
