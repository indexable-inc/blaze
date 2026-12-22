//! thread_local = "=1.1.10"
use std::cell::Cell; use thread_local::ThreadLocal;
fn main() { let t: ThreadLocal<Cell<u32>> = ThreadLocal::new(); println!("{:?}", t.get()); std::thread::scope(|s| for i in 1..5 { let t = &t; s.spawn(move || { let c = t.get_or(|| Cell::new(0)); for _ in 0..i { c.set(c.get() + 1); } }); }); let mut t = t; let mut v: Vec<_> = t.iter_mut().map(|c| c.get()).collect(); println!("{}", v.len() <= 4); v.sort(); println!("{}", v.iter().sum::<u32>()); println!("{}", t.into_iter().map(|c| c.get()).sum::<u32>()); }
