fn main() {
    let data = b"abcdefghijklmnopqrstuvwxyz";
    let lengths = [0usize, 1, 3, 26];
    let mut sum = 0u64;
    for i in 0usize..4000000 {
        let len = lengths[i & 3];
        sum += u64::from(xxh32(&data[..len], 0));
    }
    println!("{}", sum);
}
