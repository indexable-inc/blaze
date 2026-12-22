//! rayon = "=1.12.0"
use rayon::prelude::*; use std::panic::{catch_unwind, AssertUnwindSafe};
fn main() {
    std::panic::set_hook(Box::new(|_| ())); let p = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap(); p.install(|| {
        let v: Vec<u64> = (0..100_000u64).into_par_iter().map(|x| x.wrapping_mul(2654435761) % 1000003).collect(); let mut s = v.clone(); s.par_sort_unstable(); println!("{:?} {}", &s[..3], s.is_sorted()); let mut t: Vec<(u64, usize)> = v.iter().map(|x| x % 100).zip(0..).collect(); t.par_sort_by_key(|x| x.0); println!("{}", t.is_sorted()); println!("{:?} {:?}", v.par_iter().max(), v.par_iter().filter(|x| **x % 7 == 0).count()); println!("{:?} {:?}", v.par_iter().position_first(|x| *x == v[777]), v.par_chunks(999).map(|c| c.iter().sum::<u64>()).reduce(|| 0, u64::wrapping_add));
        println!("{:?}", (0..1000i32).into_par_iter().map(|x| if x < 2000 { Ok(x) } else { Err(x) }).collect::<Result<Vec<_>, _>>().map(|v| v.len())); println!("{:?}", "the quick brown fox".par_split(' ').map(str::len).collect::<Vec<_>>()); println!("{}", (0..500).into_par_iter().fold(String::new, |mut s, x| { s += &x.to_string(); s }).reduce(String::new, |a, b| a + &b).len());
        fn fib(n: u32) -> u32 { if n < 2 { n } else { let (a, b) = rayon::join(|| fib(n - 1), || fib(n - 2)); a + b } } println!("{}", fib(20)); let mut a = [0; 8]; rayon::scope(|s| for (i, x) in a.iter_mut().enumerate() { s.spawn(move |_| *x = i * i); }); println!("{a:?}");
        println!("{:?}", catch_unwind(AssertUnwindSafe(|| (0..1000).into_par_iter().for_each(|x| if x == 500 { panic!("at {x}") }))).map_err(|e| e.downcast_ref::<String>().cloned())); println!("{:?}", catch_unwind(|| rayon::join(|| 1, || if std::hint::black_box(true) { panic!("right") })).is_err());
    }); println!("{}", p.broadcast(|c| c.index()).len());
}
