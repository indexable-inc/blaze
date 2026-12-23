fn main() {
    let mut sum = 0u64;
    for i in 0u32..67108864 {
        let word = i & 65535;
        let crc = word * 65537;
        sum += u64::from(mask_crc32c(crc) ^ word);
    }
    println!("{}", sum);
}
