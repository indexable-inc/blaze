//! hex = "=0.4.3"
use hex::{FromHex, ToHex};
fn main() {
    println!("{} {}", hex::encode("Hello world!"), hex::encode_upper([0u8, 15, 16, 255]));
    println!("{:?}", hex::decode("48656c6c6f20776f726c6421").map(|b| String::from_utf8(b).unwrap()));
    for bad in ["123", "12zz", "é1"] { let e = hex::decode(bad).unwrap_err(); println!("{e} / {e:?}"); }
    println!("{:?} {:?}", <[u8; 4]>::from_hex("deadBEEF"), <[u8; 4]>::from_hex("dead"));
    println!("{}", [1u8, 2, 254].encode_hex::<String>());
    let mut buf = [0u8; 4];
    println!("{:?} {:?}", hex::encode_to_slice(b"kl", &mut buf), buf);
}
