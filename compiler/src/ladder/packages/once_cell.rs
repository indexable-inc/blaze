//! once_cell = "=1.21.4"
use once_cell::{sync, unsync};
static TABLE: sync::Lazy<Vec<u64>> = sync::Lazy::new(|| { println!("made"); let mut t = vec![1u64, 1]; for i in 2..60 { t.push(t[i - 1] + t[i - 2]); } t });
static NAME: sync::OnceCell<String> = sync::OnceCell::new();
fn main() {
    println!("start");
    println!("{} {}", TABLE[10], TABLE[59]);
    println!("{:?} {:?} {:?}", NAME.get(), NAME.set("first".into()), NAME.set("second".into()));
    println!("{}", NAME.get_or_init(|| unreachable!()));
    let cell = unsync::OnceCell::new();
    println!("{:?} {}", cell.get_or_try_init(|| Err::<u8, _>("no")), cell.get_or_init(|| 5));
    let lazy = unsync::Lazy::new(|| { println!("late"); 3 });
    println!("{} {}", *lazy + 1, *lazy);
    let sum: usize = std::thread::scope(|s| { let hs: Vec<_> = (0..4).map(|i| s.spawn(move || TABLE[i * 3] as usize)).collect(); hs.into_iter().map(|h| h.join().unwrap()).sum() });
    println!("{sum}");
}
