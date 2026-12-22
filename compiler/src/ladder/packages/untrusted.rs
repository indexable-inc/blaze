//! untrusted = "=0.9.0"
use untrusted::{EndOfInput, Input, Reader};
fn tlv<'a>(r: &mut Reader<'a>) -> Result<(u8, Input<'a>), EndOfInput> { let t = r.read_byte()?; let n = r.read_byte()?; Ok((t, r.read_bytes(n as usize)?)) }
fn main() { let i = Input::from(&[1, 2, 7, 8, 9, 0]); println!("{:?}", i.read_all(EndOfInput, |r| { let mut v = vec![]; while !r.at_end() { let (t, x) = tlv(r)?; v.push((t, x.as_slice_less_safe().to_vec())); } Ok(v) }).map_err(|_| "end")); println!("{}", Input::from(&[1, 2, 7]).read_all(EndOfInput, tlv).is_err()); println!("{}", i.read_all(EndOfInput, tlv).is_err()); println!("{:?}", i.read_all(EndOfInput, |r| { let (a, x) = r.read_partial(|r| { r.skip(2)?; r.read_byte() })?; let p = r.peek(8); Ok((a.len(), x, p, r.read_bytes_to_end().len())) }).map_err(|_| ())); }
