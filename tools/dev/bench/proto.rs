fn main() {
    let mut sum = 0usize;
    for i in 0u64..67108864u64 {
        let v = (i * 274877906899u64) >> (i & 63u64);
        sum += len_u64(v);
    }
    println!("{}", sum);
}
