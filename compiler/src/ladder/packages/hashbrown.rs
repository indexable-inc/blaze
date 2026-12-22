//! hashbrown = "=0.17.1"
use hashbrown::{HashMap, HashSet, hash_map::Entry};
fn main() {
    let mut count: HashMap<&str, usize> = HashMap::new();
    for word in "to be or not to be that is the question whether tis nobler".split(' ') { *count.entry(word).or_insert(0) += 1; }
    let mut rows: Vec<_> = count.iter().map(|(k, v)| (*v, *k)).collect();
    rows.sort();
    println!("{rows:?}");
    let mut map = HashMap::with_capacity(4);
    for i in 0u64..5000 { map.insert(i.wrapping_mul(0x9e3779b97f4a7c15), i); }
    for i in (0u64..5000).step_by(3) { assert_eq!(map.remove(&i.wrapping_mul(0x9e3779b97f4a7c15)), Some(i)); }
    println!("{} {}", map.len(), map.values().sum::<u64>());
    map.retain(|_, v| *v % 5 == 0);
    println!("{} {:?}", map.len(), map.get(&5u64.wrapping_mul(0x9e3779b97f4a7c15)));
    match map.entry(1) { Entry::Occupied(_) => println!("there"), Entry::Vacant(e) => { e.insert(77); } }
    println!("{}", map[&1]);
    let a: HashSet<i32> = (0..20).collect();
    let b: HashSet<i32> = (0..40).step_by(4).collect();
    let mut both: Vec<_> = a.intersection(&b).copied().collect();
    both.sort();
    println!("{both:?} {}", a.union(&b).count());
}
