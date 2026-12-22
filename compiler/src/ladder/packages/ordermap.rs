//! ordermap = "=1.3.0"
use ordermap::{OrderMap, OrderSet};
fn main() {
    let mut m: OrderMap<String, i32> = (0..30).map(|i| (format!("k{}", i * 7 % 30), i)).collect(); println!("{:?} {:?} {:?}", m.get_full("k3"), m.get_index(5), m.first()); println!("{:?}", m.remove("k7")); println!("{:?}", m.swap_remove("k0")); println!("{:?}", m.insert("k1".into(), 99)); m.retain(|_, v| *v % 3 == 0); m.sort_keys(); println!("{m:?}");
    m.insert_before(0, "z".into(), -1); m.move_index(0, 2); m.reverse(); println!("{m:?}"); println!("{:?}", m.drain(1..3).collect::<Vec<_>>()); println!("{:?} {:?}", m.binary_search_keys(&"k9".to_string()).is_ok(), m.split_off(2)); *m.entry("n".into()).or_insert(1) += 4; println!("{m:?} {}", m == m.clone());
    let a: OrderSet<u8> = [3, 1, 2].into(); let b: OrderSet<u8> = [1, 2, 3].into(); println!("{} {} {:?} {:?}", a == b, a.set_eq(&b), a.cmp(&b), a.symmetric_difference(&OrderSet::from([9, 3])).collect::<Vec<_>>()); println!("{:?}", &a | &OrderSet::from([7]));
}
