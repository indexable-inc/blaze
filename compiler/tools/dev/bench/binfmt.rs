fn main() {
    let mut sum = 0u64;
    for i in 0u64..67108864 {
        let offset = i & 65535;
        let alignment = 1u64 << (i & 15);
        sum += align_up_u64(offset, alignment);
    }
    println!("{}", sum);
}
