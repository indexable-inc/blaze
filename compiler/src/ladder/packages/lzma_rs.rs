//! lzma-rs = "=0.3.0"
use lzma_rs::{lzma_compress, lzma_decompress, xz_compress, xz_decompress};

fn main() {
    let repeated = b"abcabc\0\xff".repeat(128);
    for input in [b"".as_slice(), b"x", &repeated] {
        let mut encoded = Vec::new();
        let mut decoded = Vec::new();
        lzma_compress(&mut &input[..], &mut encoded).unwrap();
        lzma_decompress(&mut encoded.as_slice(), &mut decoded).unwrap();
        println!("{} {}", decoded.len(), decoded == input);

        encoded.clear();
        decoded.clear();
        xz_compress(&mut &input[..], &mut encoded).unwrap();
        xz_decompress(&mut encoded.as_slice(), &mut decoded).unwrap();
        println!("{} {}", decoded.len(), decoded == input);
        encoded.pop();
        println!(
            "{}",
            xz_decompress(&mut encoded.as_slice(), &mut Vec::new()).is_err()
        );
    }
}
