//! crc32fast = "=1.5.6"
use crc32fast::Hasher;
use std::hash::Hasher as _;
fn plain(bytes: &[u8]) -> u32 { !bytes.iter().fold(!0u32, |c, b| (0..8).fold(c ^ *b as u32, |c, _| if c & 1 == 1 { c >> 1 ^ 0xedb88320 } else { c >> 1 })) }
fn main() {
    println!("{:08x} {:08x} {:08x}", crc32fast::hash(b""), crc32fast::hash(b"123456789"), crc32fast::hash(b"The quick brown fox jumps over the lazy dog"));
    let bytes: Vec<u8> = (0..70_000u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8).collect();
    // Every length around the widths of the folded loops, and every alignment.
    for n in (0..300).chain([1023, 1024, 1025, 4096, 65_537]) { assert_eq!(crc32fast::hash(&bytes[n % 16..][..n]), plain(&bytes[n % 16..][..n]), "{n}"); }
    let (left, right) = bytes.split_at(12_345);
    let (mut a, mut b) = (Hasher::new(), Hasher::new());
    a.update(left);
    b.update(right);
    let whole = Hasher::new_with_initial(a.clone().finalize());
    println!("{:08x} {:08x}", a.clone().finalize(), b.clone().finalize());
    a.combine(&b);
    println!("{:08x} {}", a.finish(), a.clone().finalize() == { let mut w = whole; w.update(right); w.finalize() });
    a.reset();
    println!("{a:?} {}", a.clone().finalize());
}
