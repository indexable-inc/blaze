fn main() {
    let inputs = ["version", "some.thing", "max-worker_threads", "has space", "2026", "", "_", "a/b"];
    let mut sum = 0u64;
    for i in 0usize..4000000 {
        let k = i & 7;
        if bare_key(inputs[k]) { sum += 1u64 << k; }
    }
    println!("{}", sum);
}
