//! event-listener = "=5.4.2"
use event_listener::{Event, Listener}; use std::time::Duration;
fn main() { let e = Event::new(); let a = e.listen(); let b = e.listen(); let c = e.listen(); println!("{} {}", e.notify(1), e.total_listeners()); a.wait(); println!("{:?}", b.wait_timeout(Duration::from_millis(2)).is_none()); e.notify_additional(1); c.wait(); println!("{}", e.is_notified()); let h = e.listen(); std::thread::scope(|s| { s.spawn(|| e.notify(usize::MAX)); h.wait(); }); println!("done {e:?}"); }
