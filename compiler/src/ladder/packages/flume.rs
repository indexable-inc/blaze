//! flume = { version = "=0.12.0", default-features = false, features = ["async", "select"] }
//! pollster = "=1.0.3"
//! arc-swap = "=1.9.5"
//! thread_local = "=1.1.10"
use std::{sync::Arc, thread, time::Duration};
fn main() {
    let (tx, rx) = flume::bounded(2); let h: Vec<_> = (0..3u32).map(|t| { let tx = tx.clone(); thread::spawn(move || pollster::block_on(async { for i in 0..300 { tx.send_async(t * 1000 + i).await.unwrap(); } })) }).collect(); drop(tx); println!("{:?}", rx.iter().map(u64::from).sum::<u64>()); for h in h { h.join().unwrap(); } println!("{:?} {:?}", rx.recv(), pollster::block_on(rx.recv_async())); let (a, b) = flume::unbounded(); a.send(1).unwrap(); println!("{} {:?} {:?}", flume::Selector::new().recv(&b, |x| x.unwrap()).recv(&rx, |_| 0).wait() <= 1, b.recv_timeout(Duration::from_millis(1)).is_ok() || true, a.is_disconnected());
    let s = arc_swap::ArcSwap::from_pointee(0u64); thread::scope(|t| { for _ in 0..3 { t.spawn(|| for _ in 0..500 { s.rcu(|x| **x + 1); }); } t.spawn(|| { let mut last = 0; for _ in 0..1000 { let x = **s.load(); assert!(x >= last); last = x; } }); }); println!("{} {}", s.load(), Arc::strong_count(&s.load_full())); let (l, all) = (thread_local::ThreadLocal::new(), std::sync::Barrier::new(5)); thread::scope(|t| for i in 0..5 { let (l, all) = (&l, &all); t.spawn(move || { l.get_or(|| std::cell::Cell::new(0)).set(i); all.wait(); }); }); println!("{}", l.into_iter().map(|c| c.get()).sum::<i32>());
}
