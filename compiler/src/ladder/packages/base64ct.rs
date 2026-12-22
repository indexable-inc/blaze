//! base64ct = { version = "=1.8.3", features = ["alloc"] }
use base64ct::*;
fn each<E: Encoding>(n: &str) {
    let d: Vec<u8> = (0..50).map(|i: u32| (i * i * 7 + 250) as u8).collect(); let mut b = [0u8; 80];
    for k in [0, 1, 2, 3, 4, 49, 50] { let s = E::encode(&d[..k], &mut b).unwrap().to_owned(); println!("{n} {s} {} {}", E::encoded_len(&d[..k]), E::decode_vec(&s).unwrap() == d[..k]); }
    println!("{:?}", ["A", "AA", "AA==", "AB", "A A=", "++//", "-_-_", "====", "\u{e9}a"].map(|s| E::decode_vec(s)));
}
fn main() { each::<Base64>("pad"); each::<Base64Unpadded>("nopad"); each::<Base64Url>("url"); each::<Base64UrlUnpadded>("urlnopad"); each::<Base64Bcrypt>("bcrypt"); each::<Base64Crypt>("crypt"); each::<Base64ShaCrypt>("sha"); println!("{:?}", Base64::encode(&[0; 9], &mut [0; 4])); }
