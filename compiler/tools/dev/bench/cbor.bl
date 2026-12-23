fn main() {
    let mut sum = 0u64;
    for i in 0u32..16777216 {
        let bits = (i & 65535) as u16;
        if bits & 0x7fff <= 0x7c00 {
            sum += from_half(bits).to_bits() >> 32;
        }
    }
    println!("{}", sum);
}
