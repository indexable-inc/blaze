//! dashmap = "=6.2.1"
//! arc-swap = "=1.9.5"
//! crossbeam-utils = "=0.8.23"
//! crossbeam-queue = "=0.3.14"
//! thread_local = "=1.1.10"
use std::{cell::Cell, panic::{catch_unwind, resume_unwind, AssertUnwindSafe}, sync::{atomic::{AtomicUsize, Ordering::*}, Arc, Condvar, Mutex}};
static LIVE: AtomicUsize = AtomicUsize::new(0);
struct Counted(u64); impl Counted { fn new(n: u64) -> Self { LIVE.fetch_add(1, SeqCst); Counted(n) } } impl Drop for Counted { fn drop(&mut self) { LIVE.fetch_sub(1, SeqCst); } }
fn live(what: &str) { println!("{what}: {} live", LIVE.load(SeqCst)); }
fn main() {
    std::panic::set_hook(Box::new(|_| ()));
    let map = dashmap::DashMap::with_shard_amount(8);
    crossbeam_utils::thread::scope(|s| { for t in 0..6u64 { let map = &map; s.spawn(move |_| for i in 0..300u64 { *map.entry(i % 50).or_insert(0u64) += t * i; if i % 60 == t { map.insert(1000 + t * 100 + i, i); } }); } }).unwrap();
    let mut all: Vec<_> = map.iter().map(|e| (*e.key(), *e.value())).collect(); all.sort(); println!("{} {} {:?}", all.len(), all.iter().map(|x| x.0 * 31 + x.1).sum::<u64>(), &all[..4]); map.retain(|k, v| k % 2 == 0 && *v > 100); println!("{} {:?}", map.len(), map.remove(&2)); println!("{:?}", map.get(&4).map(|r| *r));
    let r = catch_unwind(AssertUnwindSafe(|| { map.alter(&4, |_, v| if v > 0 { panic!("alter {v}") } else { v }) })); println!("{:?}", r.unwrap_err().downcast_ref::<String>());
    let now = arc_swap::ArcSwap::from_pointee(Counted::new(1)); let old = now.load_full(); std::thread::scope(|s| { for t in 0..4 { let now = &now; s.spawn(move || for i in 0..200 { let g = now.load(); assert!(g.0 > 0); if i % 40 == 0 { now.store(Arc::new(Counted::new(t * 1000 + i + 1))); } drop(g); now.rcu(|c| Counted::new(c.0 + 1)); }); } }); println!("{} {}", old.0, Arc::strong_count(&old)); live("two"); drop(old); drop(now); live("none");
    let scope = crossbeam_utils::thread::scope(|s| { let a = s.spawn(|_| { let _c = Counted::new(5); if true { panic!("first") } 1 }); let b = s.spawn(|s| { let c = Counted::new(6); s.spawn(move |_| c.0 * 7).join().unwrap() }); (a.join().map_err(|e| *e.downcast::<&str>().unwrap()), b.join().unwrap()) }); println!("{:?}", scope.unwrap()); live("after a panic");
    let lost = crossbeam_utils::thread::scope(|s| { s.spawn(|_| { let _c = Counted::new(1); resume_unwind(Box::new(77u8)) }); 3 }); println!("{}", lost.is_err()); live("after a lost one");
    let q = crossbeam_queue::ArrayQueue::new(16); let seg = crossbeam_queue::SegQueue::new(); std::thread::scope(|s| { for t in 0..3u64 { let (q, seg) = (&q, &seg); s.spawn(move || for i in 0..500 { let mut c = Counted::new(t * 500 + i); while let Err(back) = q.push(c) { c = back; std::thread::yield_now(); } }); s.spawn(move || for _ in 0..500 { loop { if let Some(c) = q.pop() { seg.push(c); break } std::thread::yield_now(); } }); } }); println!("{} {}", q.len(), seg.len()); live("queued"); let mut sum = 0; for _ in 0..1000 { sum += seg.pop().unwrap().0.min(1); } println!("{sum}"); drop(seg); live("dropped");
    let tl: thread_local::ThreadLocal<Cell<u64>> = thread_local::ThreadLocal::new(); std::thread::scope(|s| for t in 0..5 { let tl = &tl; s.spawn(move || for i in 0..100 { let c = tl.get_or_default(); c.set(c.get() + i * t); }); }); println!("{}", tl.into_iter().map(|c| c.get()).sum::<u64>());
    let m = Arc::new((Mutex::new(vec![Counted::new(1)]), Condvar::new())); let n = m.clone(); let t = std::thread::spawn(move || { let mut g = n.0.lock().unwrap(); while g.len() < 3 { g = n.1.wait(g).unwrap(); } g.push(Counted::new(9)); panic!("held {}", g.len()) }); for i in 0..2 { m.0.lock().unwrap().push(Counted::new(i)); m.1.notify_all(); } println!("{:?}", t.join().unwrap_err().downcast_ref::<String>()); println!("{}", m.0.is_poisoned()); let g = m.0.lock().unwrap_or_else(|e| e.into_inner()); println!("{}", g.iter().map(|c| c.0).sum::<u64>()); drop(g); drop(m); live("end");
    let p = crossbeam_utils::CachePadded::new(3u8); println!("{} {}", std::mem::align_of_val(&p), *p); let wg = crossbeam_utils::sync::WaitGroup::new(); let done = Arc::new(AtomicUsize::new(0)); for i in 0..4 { let (wg, done) = (wg.clone(), done.clone()); std::thread::spawn(move || { done.fetch_add(i, SeqCst); drop(done); drop(wg); }); } wg.wait(); println!("{}", done.load(SeqCst));
}
