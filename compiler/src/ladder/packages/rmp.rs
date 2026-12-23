//! rmp = "=0.8.15"
use rmp::{decode, encode};

fn main() {
    let values = [i64::MIN, -129, -128, -33, -32, 0, 127, 128, 256, i64::MAX];
    let mut bytes = Vec::new();
    encode::write_array_len(&mut bytes, values.len() as u32).unwrap();
    for value in values {
        encode::write_sint(&mut bytes, value).unwrap();
    }
    encode::write_str(&mut bytes, "café").unwrap();
    let mut input = bytes.as_slice();
    for _ in 0..decode::read_array_len(&mut input).unwrap() {
        let value: i64 = decode::read_int(&mut input).unwrap();
        println!("{value}");
    }
    println!("{:?}", decode::read_str_from_slice(input).unwrap());
    for invalid in [b"\xa1\xff".as_slice(), b"\xa2a", b"\xc0"] {
        println!("{}", decode::read_str_from_slice(invalid).is_err());
    }
}
