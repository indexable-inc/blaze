//! lock_api = "=0.5.0"
use lock_api::{Mutex, MutexGuard, RawMutex}; use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::*};
struct Spin(AtomicBool); static TAKEN: AtomicU32 = AtomicU32::new(0);
unsafe impl RawMutex for Spin { const INIT: Spin = Spin(AtomicBool::new(false)); type Guard = u32; fn lock(&self) -> u32 { loop { if let Some(n) = self.try_lock() { return n } std::hint::spin_loop() } } fn try_lock(&self) -> Option<u32> { let ok = self.0.compare_exchange(false, true, Acquire, Relaxed).is_ok(); ok.then(|| TAKEN.fetch_add(1, Relaxed)) } unsafe fn unlock(&self, n: u32) { assert!(n < TAKEN.load(Relaxed)); self.0.store(false, Release) } fn is_locked(&self) -> bool { self.0.load(Relaxed) } }
static M: Mutex<Spin, [u64; 3]> = Mutex::new([1, 2, 3]);
fn main() { std::thread::scope(|s| for t in 0..4 { s.spawn(move || for i in 0..1000 { M.lock()[(t + i) % 3] += 1 }); }); let g = M.lock(); println!("{:?} {} {}", *g, g.iter().sum::<u64>(), M.try_lock().is_none()); let mut one = MutexGuard::map(g, |x| &mut x[1]); *one = 5; drop(one); println!("{:?} {:?} {}", M, M.is_locked(), TAKEN.load(Relaxed)); }
