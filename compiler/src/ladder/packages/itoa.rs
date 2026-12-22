//! itoa = "=1.0.18"
fn main() {
    let mut buffer = itoa::Buffer::new();
    for n in [0u64, 7, 10, 99, 100, 12345, 99999999, 100000000, u64::MAX] {
        println!("{}", buffer.format(n));
    }
    for n in [0i64, -1, -10, i64::MIN, i64::MAX] {
        println!("{}", buffer.format(n));
    }
    println!("{} {} {}", buffer.format(i8::MIN).to_owned(), buffer.format(u16::MAX).to_owned(), buffer.format(i128::MIN));
    let mut n: u32 = 1;
    let mut sum = 0usize;
    for _ in 0..1000 {
        n = n.wrapping_mul(1664525).wrapping_add(1013904223);
        let text = buffer.format(n);
        assert_eq!(text.parse::<u32>().unwrap(), n);
        sum += text.len();
    }
    println!("{sum}");
}
