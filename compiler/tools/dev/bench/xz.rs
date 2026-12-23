fn main() {
    let inputs: [&[u8]; 4] = [b"", b"a", b"abc", b"123456789"];
    let mut sum = 0u64;
    for i in 0usize..2000000 {
        sum += u64::from(crc32(inputs[i & 3]));
    }
    println!("{}", sum);
}
