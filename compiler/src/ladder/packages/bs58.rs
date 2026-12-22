//! bs58 = "=0.5.1"
fn main() {
    let d: Vec<u8> = (0..60u32).map(|i| (i * 41 + 200) as u8).collect();
    for n in [0, 1, 4, 5, 25, 32, 60] { let mut v = vec![0; n % 3]; v.extend(&d[..n]); let s = bs58::encode(&v).into_string(); println!("{s} {:?}", bs58::decode(&s).into_vec().map(|x| x == v)); println!("{}", bs58::encode(&v).with_alphabet(bs58::Alphabet::RIPPLE).into_string()); }
    for s in ["0", "a l", "\u{e9}", "1111", "zz"] { println!("{:?}", bs58::decode(s).into_vec().map_err(|e| e.to_string())); } let mut b = [0u8; 2]; println!("{:?} {:?}", bs58::decode("zzzzzz").onto(&mut b), bs58::Alphabet::new(b"1111111111111111111111111111111111111111111111111111111111").map_err(|e| e.to_string()).err());
}
