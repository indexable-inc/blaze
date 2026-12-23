fn main() {
    let data = b"Blaze:Arrow mask";
    let mut sum = 0u64;
    for i in 0usize..200000 {
        let rows = 128 - i % 8;
        for (row, valid) in bitmap(data, rows).enumerate() {
            if valid { sum += row as u64 + 1; }
        }
    }
    println!("{}", sum);
}
