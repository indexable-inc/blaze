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
    // Or they name the folders that this test has for itself.
    let own = std::env::temp_dir().parent().unwrap().to_owned();
    assert!(std::env::vars_os().all(|(k, v)| k.as_encoded_bytes().starts_with(b"CARGO_") || std::path::Path::new(&v).starts_with(&own)));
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
    #[cfg(target_os = "macos")]
    let before = fs::metadata(dir.join("a")).unwrap();
    fs::rename(dir.join("a"), dir.join("b")).unwrap();
    #[cfg(target_os = "macos")]
    {
        let after = fs::metadata(dir.join("b")).unwrap();
        assert_eq!(before.modified().unwrap(), after.modified().unwrap());
        assert!(after.modified().unwrap() <= std::time::SystemTime::now());
    }
    assert_eq!(fs::read(dir.join("b")).unwrap(), b"mine");
}
fn record_temp(name: &str) {
    let dir = std::env::temp_dir();
    fs::create_dir(dir.join("mine")).unwrap();
    fs::write(name, dir.as_os_str().as_encoded_bytes()).unwrap();
}
#[test] fn x_write_one() { record_temp("one"); }
#[test] fn x_write_two() { record_temp("two"); }
#[test] fn x_modified() { fs::metadata("stamp").unwrap().modified().unwrap(); }
#[test] fn x_inode() { let m = fs::File::open("stamp").unwrap().metadata().unwrap(); let _ = (m.ino(), m.dev()); }
#[test] fn x_fd() { let _ = fs::File::open("input").unwrap().as_raw_fd(); }
#[test] fn x_from() { drop(fs::File::from(OwnedFd::from(fs::File::open("input").unwrap()))); }
// These share a group. The other world must not try to park on this OnceLock.
static INIT: OnceLock<i32> = OnceLock::new();
#[test] fn g_one() {
    INIT.get_or_init(|| thread::spawn(|| 7).join().unwrap());
    SEEN.fetch_add(step(), Ordering::SeqCst);
}
#[test] fn g_two() {
    assert_eq!(*INIT.get_or_init(|| 8), 7);
    assert!(SEEN.load(Ordering::SeqCst) < 100);
}
#[test] fn t_count() { COUNT.fetch_add(1, Ordering::SeqCst); assert!(COUNT.load(Ordering::SeqCst) > 0); }
#[test] fn t_once() { assert_eq!(*ONCE.get_or_init(|| 4), 4); }
#[test] fn x_command() { let _ = std::process::Command::new("cat").status(); }
use std::thread;
use std::sync::{Barrier, Condvar, Mutex, mpsc};
#[test] fn x_pthread() {
    thread::spawn(|| {
        unsafe extern "C" { fn pthread_self() -> usize; }
        assert_ne!(unsafe { pthread_self() }, 0);
        assert!(SystemTime::now() > UNIX_EPOCH + START + Duration::from_secs(3600));
    }).join().unwrap();
}
#[test] fn t_join() {
    let child = thread::spawn(|| {
        assert_eq!(thread::available_parallelism().unwrap().get(), 4);
        assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
        fs::read("input").unwrap()
    });
    assert_eq!(child.join().unwrap().len(), 3);
}
#[test] fn t_counter() {
    let counter = Mutex::new(0);
    thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| for _ in 0..32 { *counter.lock().unwrap() += 1; });
        }
    });
    assert_eq!(counter.into_inner().unwrap(), 128);
}
#[test] fn t_channel() {
    let (tx, rx) = mpsc::sync_channel(0);
    let send = thread::spawn(move || tx.send(17).unwrap());
    assert_eq!(rx.recv().unwrap(), 17);
    send.join().unwrap();
}
#[test] fn t_condvar() {
    let ready = Mutex::new(false);
    let changed = Condvar::new();
    thread::scope(|s| {
        let mut guard = ready.lock().unwrap();
        s.spawn(|| {
            *ready.lock().unwrap() = true;
            changed.notify_one();
        });
        while !*guard { guard = changed.wait(guard).unwrap(); }
    });
}
#[test] fn t_barrier() {
    let gate = Barrier::new(2);
    thread::scope(|s| {
        let peer = s.spawn(|| gate.wait().is_leader());
        let me = gate.wait().is_leader();
        assert_ne!(peer.join().unwrap(), me);
    });
}
#[test] fn t_deadlines() {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    let order = Mutex::new(Vec::new());
    let start = Instant::now();
    thread::scope(|s| {
        for secs in [7200, 3600] {
            let order = &order;
            s.spawn(move || {
                thread::sleep(Duration::from_secs(secs));
                order.lock().unwrap().push(secs);
            });
        }
    });
    assert_eq!(order.into_inner().unwrap(), [3600, 7200]);
    assert_eq!(start.elapsed().as_secs(), 7200);
}
#[test] fn t_timeout() {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    let (_tx, rx) = mpsc::channel::<u8>();
    let start = Instant::now();
    assert_eq!(rx.recv_timeout(Duration::from_secs(3600)), Err(mpsc::RecvTimeoutError::Timeout));
    assert_eq!(start.elapsed().as_secs(), 3600);
}
#[test] fn t_order() {
    let winner = OnceLock::new();
    thread::scope(|s| {
        for name in ["winner-a", "winner-b"] {
            let winner = &winner;
            s.spawn(move || {
                thread::yield_now();
                winner.get_or_init(|| name);
            });
        }
    });
    // Trial sees the winner in the file questions, without an outside write.
    assert!(!fs::exists(winner.get().unwrap()).unwrap());
}
#[test] #[ignore] fn deadlock() {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    thread::Builder::new().name("sleeper".into()).spawn(|| {
        loop { thread::park(); }
    }).unwrap().join().unwrap();
}
#[test] fn x_detached() {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    drop(thread::spawn(|| loop { thread::park(); }));
}
#[test] fn t_spin() {
    let count = AtomicU32::new(0);
    let meet = || {
        count.fetch_add(1, Ordering::SeqCst);
        while count.load(Ordering::SeqCst) != 2 { std::hint::spin_loop(); }
    };
    thread::scope(|s| { s.spawn(meet); meet(); });
}
#[test] fn t_notify_timeout() {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    let lock = Mutex::new(3);
    let start = Instant::now();
    let (guard, result) = Condvar::new().wait_timeout(lock.lock().unwrap(), Duration::from_secs(3600)).unwrap();
    assert!(result.timed_out());
    assert_eq!(*guard, 3);
    assert_eq!(start.elapsed().as_secs(), 3600);
}
#[test] fn t_park_token() {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    let parent = thread::current();
    let child = thread::spawn(move || parent.unpark());
    child.join().unwrap();
    let start = Instant::now();
    thread::park_timeout(Duration::from_secs(3600));
    assert_eq!(start.elapsed().as_secs(), 0);
}
fn print_race(name: &str) {
    assert_eq!(SystemTime::now(), UNIX_EPOCH + START);
    let order = Mutex::new(String::new());
    let turns = AtomicU32::new(0);
    thread::scope(|s| {
        for id in ['a', 'b', 'c', 'd'] {
            let order = &order;
            let turns = &turns;
            s.spawn(move || for _ in 0..8 {
                turns.fetch_add(1, Ordering::Relaxed);
                println!("{name} {id}{}", DuringPrint(turns));
                thread::yield_now();
                order.lock().unwrap().push(id);
                eprintln!("{name} {id}");
            });
        }
    });
    assert!(!fs::exists(format!("race-{name}-{}", order.into_inner().unwrap())).unwrap());
}
#[test] fn t_print_one() { print_race("one"); }
#[test] fn t_print_two() { print_race("two"); }
#[test] fn t_print_three() { print_race("three"); }

// Both capture and stdout hold their guards across user formatting.
struct DuringPrint<'a>(&'a AtomicU32);
impl std::fmt::Display for DuringPrint<'_> {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let turn = self.0.load(Ordering::Relaxed);
        thread::yield_now();
        assert_eq!(self.0.load(Ordering::Relaxed), turn);
        Ok(())
    }
}

#[test] fn t_downgrade() {
    let lock = std::sync::RwLock::new(7);
    thread::scope(|s| {
        let writer = lock.write().unwrap();
        let reader = s.spawn(|| *lock.read().unwrap());
        thread::sleep(Duration::from_secs(1));
        let guard = std::sync::RwLockWriteGuard::downgrade(writer);
        assert_eq!(reader.join().unwrap(), *guard);
    });
}
