fn main() {
    let mut sum = 0u64;
    for i in 0u32..35651584 {
        let cp = i % 0x110000;
        if is_private_use(cp) {
            sum += u64::from(cp);
        }
    }
    println!("{}", sum);
}
