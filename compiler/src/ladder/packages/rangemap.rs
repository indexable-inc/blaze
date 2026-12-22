//! rangemap = "=1.10.0"
use rangemap::*;
fn main() {
    let mut m = RangeMap::new(); m.insert(0..10, 'a'); m.insert(5..7, 'b'); m.insert(10..12, 'a'); m.insert(7..10, 'a'); m.remove(1..2); println!("{m:?} {:?} {:?} {:?}", m.get(&6), m.get_key_value(&11), m.gaps(&(0..20)).collect::<Vec<_>>()); println!("{:?} {}", m.overlapping(&(1..6)).collect::<Vec<_>>(), m.overlaps(&(12..13)));
    let mut s = RangeInclusiveSet::<u8>::new(); s.insert(250..=255); s.insert(0..=3); s.insert(4..=9); println!("{s:?} {:?} {:?}", s.gaps(&(0..=255)).collect::<Vec<_>>(), s.contains(&255)); let a: RangeSet<i32> = [0..5, 8..12].into(); let b: RangeSet<i32> = [3..9].into(); println!("{:?} {:?}", a.intersection(&b).collect::<Vec<_>>(), a.union(&b).collect::<Vec<_>>());
}
