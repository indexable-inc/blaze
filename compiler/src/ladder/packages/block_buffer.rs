//! block-buffer = "=0.12.3"
use block_buffer::{EagerBuffer, LazyBuffer, ReadBuffer, array::typenum::{U4, U8}};
fn main() { let mut b = EagerBuffer::<U4>::default(); let mut seen = vec![]; for p in [&b"ab"[..], b"cdefg", b"", b"h", b"ijklmnopq"] { b.digest_blocks(p, |x| seen.push(x.iter().map(|a| a.to_vec()).collect::<Vec<_>>())); print!("{}/{} ", b.get_pos(), b.remaining()); } println!("{seen:?}"); println!("{:?}", b.pad_with_zeros());
    let mut l = LazyBuffer::<U4>::new(b"wxyz"); let mut n = 0; l.digest_blocks(b"12345", |x| n += x.len()); println!("{n} {:?}", l.get_data()); let mut e = EagerBuffer::<U8>::new(b"msg"); let mut out = vec![]; e.len64_padding_be(24, |x| out.push(x.to_vec())); println!("{out:?}");
    let mut r = ReadBuffer::<U4>::default(); let mut k = 0u8; let mut o = [0u8; 7]; r.read(&mut o, |b| { for x in b.iter_mut() { k += 1; *x = k } }); println!("{o:?} {:?}", r.get_pos()); }
