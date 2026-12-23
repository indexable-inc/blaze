fn main() {
    let inputs = [
        "#12abEF80", "#FF6B4A", "#12345678", "#00c0de",
        "#FFFFFFFF", "#11223344", "#010203", "#12345z",
    ];
    let mut sum = 0u64;
    for i in 0usize..8000000 {
        let rgba = parse_hex_color(inputs[i & 7]).unwrap_or([0; 4]);
        sum += u64::from(u32::from_be_bytes(rgba));
    }
    println!("{}", sum);
}
