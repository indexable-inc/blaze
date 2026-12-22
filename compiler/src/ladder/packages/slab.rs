//! slab = "=0.4.12"
use slab::Slab;
fn main() {
    let mut s = Slab::with_capacity(2);
    let keys: Vec<usize> = ["a", "b", "c", "d"].iter().map(|x| s.insert(x.to_string())).collect();
    println!("{keys:?} {} {:?}", s.len(), s);
    println!("{} {:?} {:?}", s.remove(1), s.try_remove(1), s.get(2));
    let e = s.vacant_entry(); let k = e.key(); e.insert(format!("at {k}"));
    println!("{:?} {}", s.iter().collect::<Vec<_>>(), s.contains(3));
    s.retain(|k, v| { v.push('!'); k % 2 == 0 });
    let k = s.insert("next".into()); println!("{s:?} {k}");
    s.compact(|v, from, to| { println!("{v} {from} {to}"); true });
    if let Some((a, b)) = s.get2_mut(0, 1) { std::mem::swap(a, b); }
    println!("{:?} {:?}", s.drain().collect::<Vec<_>>(), s.is_empty());
    println!("{:?}", [(3, 'x'), (1, 'y')].into_iter().collect::<Slab<_>>());
    println!("{}", s[9]);
}
