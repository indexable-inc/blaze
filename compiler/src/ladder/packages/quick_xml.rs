//! quick-xml = "=0.43.0"
use quick_xml::{escape::{escape, unescape}, events::*, Reader, Writer};
fn main() {
    let x = "<?xml version='1.0'?><!DOCTYPE r><r a=\"1\" b='x &lt; y'><!-- hi --><e/>text &amp; more<![CDATA[<raw>]]><n:s n:q=\"\u{e9}\">\u{e9}</n:s></r>";
    let mut r = Reader::from_str(x); let mut w = Writer::new(Vec::new());
    loop {
        match r.read_event() {
            Ok(Event::Eof) => break,
            Ok(e) => { if let Event::Start(s) | Event::Empty(s) = &e { println!("{:?} {:?}", s.name(), s.attributes().collect::<Vec<_>>()); } println!("{} {e:?}", r.buffer_position()); w.write_event(e).unwrap(); }
            Err(e) => { println!("{e}"); break; }
        }
    }
    println!("{}", String::from_utf8(w.into_inner()).unwrap());
    for b in ["<a></b>", "<a", "<a b=>", "</z>", "<a><!-- x", "<a b='1' b='2'/>"] {
        let mut r = Reader::from_str(b);
        loop { match r.read_event() { Ok(Event::Eof) => { println!("eof"); break } Ok(Event::Empty(s)) => println!("{:?}", s.attributes().collect::<Vec<_>>()), Ok(e) => print!("{e:?} "), Err(e) => { println!("{e} at {}", r.error_position()); break } } }
    }
    println!("{} {:?} {:?}", escape("<a&'\">"), unescape("&lt;&#x41;&#66;&quot;"), unescape("&bad; x").map_err(|e| e.to_string()));
}
