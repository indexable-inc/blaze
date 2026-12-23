fn main() {
    let values = [0u64, 63, 64, 16383, 16384, 1073741823, 1073741824, 4611686018427387903];
    let mut sum = 0u64;
    for i in 0usize..16000000 {
        let k = i & 7;
        let v = VarInt::from_u64(values[k]).unwrap();
        sum += (v.encoded_len() as u64) << k;
    }
    println!("{}", sum);
}
