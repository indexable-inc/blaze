fn fib(n: u64) -> u64 {
    if n <= 1u64 {
        return n;
    }
    let mut a: u64 = 0u64;
    let mut b: u64 = 1u64;
    let mut i: u64 = 2u64;
    while i <= n {
        let next: u64 = a + b;
        a = b;
        b = next;
        i += 1u64;
    }
    b
}

fn sum_up_to(limit: u64) -> u64 {
    let mut total: u64 = 0u64;
    let mut k: u64 = 1u64;
    loop {
        if k > limit {
            break;
        }
        total += k;
        k += 1u64;
    }
    total
}

fn main() {
    println!("fib(10) = {}", fib(10u64));
    println!("fib(20) = {}", fib(20u64));
    println!("sum(10) = {}", sum_up_to(10u64));
}
