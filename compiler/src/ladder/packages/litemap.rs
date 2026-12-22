//! litemap = "=0.8.3"
use litemap::LiteMap;
fn main() {
    let mut m = LiteMap::new_vec(); for (i, k) in ["pear", "apple", "fig", "apple", "zed"].into_iter().enumerate() { print!("{:?} ", m.insert(k, i)); } println!("{m:?}");
    println!("{:?} {:?}", m.get("fig"), m.get("x")); println!("{:?} {:?}", m.try_append("zzz", 9), m.try_append("a", 1)); println!("{:?} {:?}", m.first(), m.last()); println!("{:?}", m.remove("fig"));
    *m.get_mut("pear").unwrap() += 10; println!("{:?} {:?}", m.iter().collect::<Vec<_>>(), m.keys().rev().collect::<Vec<_>>());
    let n: LiteMap<u8, char> = [(3, 'c'), (1, 'a'), (2, 'b'), (1, 'z')].into_iter().collect(); println!("{n:?} {:?}", n.get_by(|k| k.cmp(&2)));
    println!("{:?}", m.into_iter().map(|(k, v)| k.len() + v).sum::<usize>());
}
