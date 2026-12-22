//! utf8_iter = "=1.1.0"
use utf8_iter::{ErrorReportingUtf8Chars, Utf8CharsEx};
fn main() { for b in [&b"a\xc3\xa9\xf0\x9f\x98\x80z"[..], b"\xffa\xe2\x82", b"\xed\xa0\x80", b"\xc0\x80x", b""] { println!("{:?} {:?} {:?}", b.chars().collect::<String>(), b.chars().rev().collect::<Vec<_>>(), b.char_indices().collect::<Vec<_>>()); println!("{:?}", ErrorReportingUtf8Chars::new(b).map(|r| r.is_ok()).collect::<Vec<_>>()); } }
