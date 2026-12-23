#![feature(random, thread_sleep_until)]
use std::random::{Rng, SystemRng};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};
fn add(a: i32, b: i32) -> i32 { a + b }
fn word() -> &'static str { "word" }
static TABLE: [u8; 4] = [1, 2, 3, 4];
static NAMES: [&str; 2] = ["ab", "cd"];
static OPS: [fn(i32, i32) -> i32; 1] = [add];
trait Shape { fn area(&self) -> i32; }
struct Sq(i32);
impl Shape for Sq { fn area(&self) -> i32 { self.0 * self.0 } }
fn all(x: &[Box<dyn Shape>]) -> i32 { x.iter().map(|s| s.area()).sum() }
fn largest<T: Ord + Copy>(x: &[T]) -> T { *x.iter().max().unwrap() }
fn boom(x: i32) { if x > 2 { panic!("too big: {x}") } }
static COUNT: AtomicU32 = AtomicU32::new(0);
static SEEN: AtomicU32 = AtomicU32::new(0);
fn step() -> u32 { 1 }
static ONCE: OnceLock<i32> = OnceLock::new();
thread_local! { static MINE: std::cell::Cell<i32> = const { std::cell::Cell::new(5) }; }
pub const K: i32 = 7;
#[track_caller] fn at() -> u32 { std::panic::Location::caller().line() }
#[test] fn t_add() { assert_eq!(add(1, 2), 3); }
#[test] fn t_word() { assert_eq!(word(), "word"); }
#[test] fn t_table() { assert_eq!(TABLE.iter().map(|x| *x as i32).sum::<i32>(), 10); }
#[test] fn t_names() { assert_eq!(NAMES.concat(), "abcd"); }
#[test] fn t_dyn() { assert_eq!(all(&[Box::new(Sq(2)), Box::new(Sq(3))]), 13); }
#[test] fn t_generic() { assert_eq!(largest(&[3, 9, 2]), 9); }
#[test] fn t_const() { assert_eq!(K, 7); }
#[test] fn t_fnptr() { assert_eq!(OPS[0](2, 2), 4); }
#[test] fn t_format() { println!("said"); assert_eq!(format!("{:?} {:.1}", vec![Some(1)], 1.5f64), "[Some(1)] 1.5"); }
#[test] fn t_tls() { MINE.with(|m| { m.set(m.get() + 1); assert_eq!(m.get(), 6) }); }
#[test] fn t_caller() { assert_eq!(at(), line!()); }
#[test] #[should_panic(expected = "too big")] fn t_panics() { boom(3); }
#[test] fn t_result() -> Result<(), String> { "12".parse::<i32>().map(|_| ()).map_err(|e| e.to_string()) }
#[test] #[ignore] fn ignored() {}
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
#[test] fn t_map() {
    let m: std::collections::HashMap<i32, i32> = (0..32).map(|i| (i, i + 1)).collect();
    assert_eq!(m[&1], 2);
    // The seed is the name of the test, on every system.
    let mut bytes = [0; 9];
    SystemRng.fill_bytes(&mut bytes);
    let hash = std::hash::BuildHasher::hash_one(m.hasher(), 1);
    assert_eq!((bytes, hash), ([187, 45, 62, 50, 216, 69, 19, 90, 68], 12652353143926943852));
}
const START: Duration = Duration::from_secs(1_767_225_600);
#[test] fn t_clock() {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START + Duration::from_micros(1));
    let start = Instant::now();
    assert_eq!(start.elapsed(), Duration::from_micros(1));
    std::thread::sleep(Duration::from_secs(3600));
    assert_eq!(start.elapsed(), Duration::from_micros(3_600_000_002));
    std::thread::sleep_until(start + Duration::from_secs(7200));
    assert_eq!(start.elapsed(), Duration::from_secs(7200));
}
const VAR: &str = "BLAZE_TEST_LOCAL";
#[test] fn t_env_set() {
    unsafe { std::env::set_var(VAR, "mine") }
    assert_eq!(std::env::var_os(VAR).unwrap(), "mine");
    assert!(std::env::vars_os().any(|(k, v)| k == VAR && v == "mine"));
    unsafe { std::env::remove_var(VAR) }
    assert!(std::env::var_os(VAR).is_none());
    unsafe { std::env::set_var(VAR, "left behind") }
}
#[test] fn t_env_view() {
    assert!(std::env::var_os(VAR).is_none());
    assert!(std::env::vars_os().all(|(k, _)| k.as_encoded_bytes().starts_with(b"CARGO_")));
}
use std::fs;
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::MetadataExt;
#[test] fn t_file() { assert_eq!(fs::read("input").unwrap().len(), 3); }
#[test] fn t_missing() { let _ = fs::exists("missing").unwrap(); }
#[test] fn t_dir() {
    let names: Vec<_> = fs::read_dir("entries").unwrap().map(|e| e.unwrap().file_name()).collect();
    assert!(names.is_sorted());
}
#[test] fn t_canonical() {
    assert_eq!(fs::canonicalize("entries").unwrap(), std::env::current_dir().unwrap().join("entries"));
}
#[test] fn t_temp() {
    let dir = std::env::temp_dir();
    assert!(fs::read_dir(&dir).unwrap().next().is_none());
    fs::write(dir.join("a"), b"mine").unwrap();
    fs::rename(dir.join("a"), dir.join("b")).unwrap();
    assert_eq!(fs::read(dir.join("b")).unwrap(), b"mine");
}
fn record_temp(name: &str) {
    let dir = std::env::temp_dir();
    fs::create_dir(dir.join("mine")).unwrap();
    fs::write(name, dir.as_os_str().as_encoded_bytes()).unwrap();
}
#[test] fn x_write_one() { record_temp("one"); }
#[test] fn x_write_two() { record_temp("two"); }
#[test] fn x_modified() { fs::metadata("input").unwrap().modified().unwrap(); }
#[test] fn x_inode() { let _ = fs::metadata("input").unwrap().ino(); }
#[test] fn x_fd() { let _ = fs::File::open("input").unwrap().as_raw_fd(); }
#[test] fn x_from() { drop(fs::File::from(OwnedFd::from(fs::File::open("input").unwrap()))); }
#[test] fn g_one() { SEEN.fetch_add(step(), Ordering::SeqCst); }
#[test] fn g_two() { assert!(SEEN.load(Ordering::SeqCst) < 100); }
#[test] fn t_count() { COUNT.fetch_add(1, Ordering::SeqCst); assert!(COUNT.load(Ordering::SeqCst) > 0); }
#[test] fn t_once() { assert_eq!(*ONCE.get_or_init(|| 4), 4); }
#[test] fn x_thread() {
    let before = SystemTime::now();
    let child = std::thread::spawn(|| SystemTime::now()).join().unwrap();
    assert!(before > UNIX_EPOCH + START + Duration::from_secs(3600));
    assert!(child > UNIX_EPOCH + START + Duration::from_secs(3600));
}
#[test] fn x_command() { let _ = std::process::Command::new("cat"); }
