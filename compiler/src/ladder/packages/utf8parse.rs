//! utf8parse = "=0.2.2"
struct R(String);
impl utf8parse::Receiver for R { fn codepoint(&mut self, c: char) { self.0.push(c); } fn invalid_sequence(&mut self) { self.0.push('!'); } }
fn main() {
    for s in [&b"abc\xc3\xa9\xe2\x98\x83\xf0\x9f\x98\x80"[..], b"\xffa\xc0\x80b\xed\xa0\x80c", b"\xf4\x90\x80\x80\xe2\x98z\xf0\x9f", b"\xe0\x80\x80\xf0\x80\x80\x80\xc3("] { let mut r = R(String::new()); let mut p = utf8parse::Parser::new(); for b in s { p.advance(&mut r, *b); } println!("{} {}", r.0, String::from_utf8_lossy(s)); }
}
