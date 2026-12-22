//! fixedbitset = "=0.5.9"
use fixedbitset::FixedBitSet;
fn main() {
    let mut a = FixedBitSet::with_capacity(200); let mut b: FixedBitSet = (0..150).step_by(7).collect();
    a.insert_range(60..135); a.set(199, true); a.toggle(64);
    println!("{} {} {:?}", a.count_ones(..), b.count_ones(10..100), a.intersection(&b).collect::<Vec<_>>());
    println!("{:?} {:?}", a.difference(&b).take(9).collect::<Vec<_>>(), b.zeroes().take(9).collect::<Vec<_>>());
    b.grow(210); b.union_with(&a); println!("{} {} {:?}", b.len(), b.is_superset(&a), b.maximum());
    b ^= &a; println!("{:?} {}", b.ones().rev().take(5).collect::<Vec<_>>(), a.is_disjoint(&b));
    println!("{:?} {:b}", (&a & &b).minimum(), [1, 3].into_iter().collect::<FixedBitSet>());
    a.insert(200);
}
