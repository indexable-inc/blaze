//! multimap = "=0.10.1"
use multimap::{MultiMap, multimap};
fn main() { let mut m = multimap!("a" => 1, "b" => 2, "a" => 3); m.insert_many("b", [5, 6]); println!("{:?} {:?} {:?} {}", m.get("a"), m.get_vec("b"), m.get("z"), m.len()); m.retain(|_, v| v % 2 == 0); println!("{:?} {:?}", m.get_vec("a"), m.get_vec("b")); let mut v: Vec<_> = MultiMap::<i32, char>::from_iter([(1, 'x'), (1, 'y'), (0, 'z')]).into_iter().collect(); v.sort(); println!("{v:?} {:?}", m.remove(&"b")); }
