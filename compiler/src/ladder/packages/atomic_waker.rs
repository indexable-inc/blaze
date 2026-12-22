//! atomic-waker = "=1.1.2"
use atomic_waker::AtomicWaker; use std::{sync::{Arc, atomic::{AtomicUsize, Ordering}}, task::{Wake, Waker}};
struct W(AtomicUsize); impl Wake for W { fn wake(self: Arc<Self>) { self.0.fetch_add(1, Ordering::SeqCst); } }
fn main() { let w = Arc::new(W(AtomicUsize::new(0))); let k = Waker::from(w.clone()); let a = AtomicWaker::new(); a.wake(); a.register(&k); a.register(&k); println!("{}", Arc::strong_count(&w)); a.wake(); a.wake(); println!("{} {:?} {}", w.0.load(Ordering::SeqCst), a.take().is_none(), Arc::strong_count(&w)); a.register(&k); drop(a); println!("{}", Arc::strong_count(&w)); }
