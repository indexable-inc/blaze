//! anstream = "=1.0.1"
use std::io::Write;
fn main() { let mut s = anstream::StripStream::new(Vec::new()); write!(s, "\x1b[31mred\x1b[0m {}", 1).unwrap(); println!("{:?}", String::from_utf8(s.into_inner()).unwrap()); let mut a = anstream::AutoStream::always(Vec::new()); a.write_all(b"\x1b[1mb").unwrap(); println!("{:?}", a.into_inner()); let mut n = anstream::AutoStream::never(Vec::new()); n.write_all(b"\x1b[1mb\x1b[").unwrap(); println!("{:?} {}", n.into_inner(), anstream::adapter::strip_str("a\x1b[2Kb")); }
