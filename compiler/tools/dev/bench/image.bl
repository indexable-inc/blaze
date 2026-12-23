fn main() {
    let mut sum = 0u64;
    for i in 0u32..16777216 {
        let bits = (i >> 4) & 4095;
        let len = (i & 15) + 1;
        sum += u64::from(reverse(bits, len)) * u64::from(bits + 1);
    }
    println!("{}", sum);
}
