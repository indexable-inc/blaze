//! lazy_static = "=1.5.1"
use lazy_static::lazy_static;
use std::{collections::BTreeMap, sync::Mutex};
lazy_static! {
    /// Shared.
    static ref MAP: BTreeMap<u32, String> = { println!("made"); (0..3).map(|n| (n, n.to_string())).collect() };
    pub static ref COUNT: Mutex<usize> = Mutex::new(MAP.len());
    static ref BAD: u8 = panic!("no value");
}
fn main() {
    println!("start");
    lazy_static::initialize(&COUNT);
    let t: Vec<_> = (0..4).map(|n| std::thread::spawn(move || *COUNT.lock().unwrap() += n)).collect();
    for t in t { t.join().unwrap(); }
    println!("{} {:?}", COUNT.lock().unwrap(), *MAP);
    println!("{}", std::panic::catch_unwind(|| *BAD).is_err());
}
