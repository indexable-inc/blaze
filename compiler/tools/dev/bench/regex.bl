fn main() {
    let mut sum = 0u64;
    for i in 0u32..67108864 {
        let c = (i & 127) as u8;
        if is_word_byte(c) {
            sum += u64::from(c);
        }
    }
    println!("{}", sum);
}
