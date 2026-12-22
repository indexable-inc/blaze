//! parking = "=2.2.1"
use std::time::Duration;
fn main() { let (p, u) = parking::pair(); println!("{} {}", u.unpark(), u.unpark()); p.park(); println!("{}", p.park_timeout(Duration::from_millis(2))); std::thread::scope(|s| { s.spawn(|| { std::thread::sleep(Duration::from_millis(3)); u.unpark() }); p.park(); println!("woke {}", u.will_unpark(&p)); }); }
