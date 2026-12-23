mod rate;
fn main() {
    let mut lim = rate::Gcra::from_rate_per_sec(10000, 32).unwrap();
    let mut now = 0u64;
    let mut admitted = 0u64;
    let mut wait = 0u64;
    for i in 0u64..10000000u64 {
        now += 20000u64 + ((i * 7919u64) % 90001u64);
        match lim.check(now) {
            rate::Decision::Allowed { .. } => { admitted += 1u64; }
            rate::Decision::Limited { retry_after_ns } => { wait += retry_after_ns; }
        }
    }
    println!("{} {}", admitted, wait);
}
