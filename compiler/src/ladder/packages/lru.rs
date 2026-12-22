//! lru = "=0.19.2"
use lru::LruCache;
use std::num::NonZeroUsize;
fn main() {
    let mut c = LruCache::new(NonZeroUsize::new(3).unwrap()); for i in 0..5 { print!("{:?} ", c.push(i, format!("v{i}"))); } println!("{:?}", c.iter().collect::<Vec<_>>());
    println!("{:?}", c.get(&2)); println!("{:?} {:?}", c.peek_lru(), c.peek_mru()); println!("{:?}", c.put(3, "new".into())); println!("{:?}", c.get(&0)); println!("{}", c.contains(&4)); c.promote(&4); c.demote(&3); println!("{:?}", c.iter().rev().map(|(k, _)| *k).collect::<Vec<_>>());
    c.get_or_insert(9, || "nine".into()); c.get_mut(&9).unwrap().push('!'); c.resize(NonZeroUsize::new(2).unwrap()); println!("{:?} {} {}", c.iter().collect::<Vec<_>>(), c.len(), c.cap()); println!("{:?}", c.pop_lru()); println!("{:?}", c.pop(&9)); println!("{:?} {}", c.pop_mru(), c.is_empty());
    let mut u = LruCache::unbounded(); for w in "a b c a d b".split(' ') { *u.get_or_insert_mut(w.to_owned(), || 0) += 1; } println!("{:?}", u.into_iter().collect::<Vec<_>>());
}
