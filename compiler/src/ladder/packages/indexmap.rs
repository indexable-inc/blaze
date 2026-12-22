//! indexmap = "=2.15.0"
use indexmap::{IndexMap, IndexSet, indexmap};
fn main() {
    let mut map = IndexMap::new();
    for (i, city) in ["Oslo", "Lima", "Cairo", "Quito", "Hanoi", "Lima"].into_iter().enumerate() { map.insert(city, i); }
    println!("{map:?} {:?}", map.get_index(1));
    println!("{:?} {:?}", map.shift_remove("Oslo"), map.keys().collect::<Vec<_>>());
    println!("{:?} {:?}", map.swap_remove("Lima"), map);
    map.sort_keys();
    println!("{map:?} {:?}", map.get_full("Quito"));
    *map.entry("Accra").or_insert(10) += 5;
    println!("{:?} {:?}", map.first(), map.last());
    let same = indexmap! { "Quito" => 3, "Accra" => 15, "Hanoi" => 4, "Cairo" => 2 };
    println!("{}", map == same);
    let set: IndexSet<u32> = (0..2000).map(|x| x * 7919 % 1009).collect();
    println!("{} {:?} {:?}", set.len(), set.iter().take(5).collect::<Vec<_>>(), set.get_index_of(&500));
}
