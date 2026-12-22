//! want = "=0.3.2"
use std::{future::Future, pin::pin, task::{Context, Waker}};
fn main() { let mut c = Context::from_waker(Waker::noop()); let (mut g, mut t) = want::new(); println!("{:?} {}", g.poll_want(&mut c), g.is_canceled()); t.want(); println!("{:?} {} {}", g.poll_want(&mut c), g.give(), g.give()); { let mut w = pin!(g.want()); println!("{:?}", w.as_mut().poll(&mut c).is_pending()); } t.cancel(); println!("{:?} {}", g.poll_want(&mut c), g.is_canceled()); }
