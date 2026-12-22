//! try-lock = "=0.2.5"
fn main() { let l = try_lock::TryLock::new(vec![1]); { let mut g = l.try_lock().unwrap(); g.push(2); println!("{}", l.try_lock().is_none()); } println!("{:?}", l.try_lock().as_deref()); println!("{:?}", l.into_inner()); }
