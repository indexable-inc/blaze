//! sync_wrapper = "=1.0.3"
use std::cell::Cell; use sync_wrapper::SyncWrapper;
fn sync<T: Sync>(_: &T) {}
fn main() { let mut w = SyncWrapper::new(Cell::new(3)); sync(&w); w.get_mut().set(9); println!("{:?}", w); println!("{}", w.get_mut().get()); println!("{}", w.into_inner().into_inner() + 1); }
