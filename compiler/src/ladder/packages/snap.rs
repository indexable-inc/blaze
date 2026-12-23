//! snap = "=1.1.2"
use snap::raw::{Decoder, Encoder, decompress_len};

fn main() {
    let mut encoder = Encoder::new();
    let mut decoder = Decoder::new();
    let repeated = b"snappy!".repeat(10_000);
    for input in [b"".as_slice(), b"one", b"bytes\0\xff", &repeated] {
        let bytes = encoder.compress_vec(input).unwrap();
        let output = decoder.decompress_vec(&bytes).unwrap();
        println!("{} {}", decompress_len(&bytes).unwrap(), output == input);
    }
    for invalid in [b"\x80".as_slice(), &[3, 8, b'a'], &[4, 1, 0]] {
        println!("{}", decoder.decompress_vec(invalid).is_err());
    }
}
