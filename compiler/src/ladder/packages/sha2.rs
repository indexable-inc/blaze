//! sha2 = "=0.10.9"
use sha2::{Digest, Sha224, Sha256, Sha384, Sha512};
fn hex(bytes: &[u8]) -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() }
fn main() {
    for text in ["", "abc", "The quick brown fox jumps over the lazy dog"] {
        println!("{}\n{}", hex(&Sha256::digest(text)), hex(&Sha512::digest(text)));
    }
    println!("{}\n{}", hex(&Sha224::digest(b"abc")), hex(&Sha384::digest(b"abc")));
    let mut h = Sha256::new();
    for i in 0..1000u32 { h.update(i.to_le_bytes()); }
    println!("{}", hex(&h.finalize_reset()));
    h.update(vec![b'a'; 100_000]);
    println!("{}", hex(&h.finalize()));
}
