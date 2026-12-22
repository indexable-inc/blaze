//! hashlink = "=0.12.3"
use hashlink::{linked_hash_map::Entry, *};
fn main() {
    let mut m = LinkedHashMap::new(); for i in 0..100u32 { m.insert(i * 7 % 101, i); } m.insert(7, 1000); m.to_front(&14); m.to_back(&21); println!("{:?} {:?} {}", m.front(), m.back(), m.len());
    m.retain(|k, _| k % 9 == 0); println!("{m:?}"); println!("{:?}", m.pop_front()); println!("{:?}", m.pop_back()); println!("{:?}", m.remove(&99));
    match m.entry(500) { Entry::Vacant(v) => { v.insert(1); } Entry::Occupied(_) => unreachable!() } *m.entry(500).or_insert(0) += 5; println!("{:?} {:?}", m.keys().rev().collect::<Vec<_>>(), m.get(&500)); let n = m.clone(); println!("{} {:?}", m == n, m.drain().map(|(a, b)| a + b).sum::<u32>());
    let mut c = LruCache::new(3); for i in 0..5 { c.insert(i, i * i); c.get(&2); } println!("{c:?}"); println!("{:?} {:?}", c.remove_lru(), c.peek(&4));
    let mut s: LinkedHashSet<_> = "hello world".chars().collect(); println!("{s:?}"); println!("{}", s.replace('h').is_some()); let t: LinkedHashSet<_> = "low".chars().collect(); println!("{:?} {:?} {s:?}", s.intersection(&t).collect::<String>(), s.difference(&t).collect::<String>());
}
