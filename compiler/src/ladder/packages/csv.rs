//! csv = "=1.4.0"
fn main() {
    let t = "a,b,c\n1,\"x, \"\"y\"\"\",3\r\n\"multi\nline\",é,\n4,5\n"; for flex in [false, true] { let mut r = csv::ReaderBuilder::new().flexible(flex).from_reader(t.as_bytes()); println!("{:?}", r.headers()); for x in r.records() { match x { Ok(x) => println!("{x:?} {:?}", x.position().map(|p| (p.byte(), p.line()))), Err(e) => println!("{e}") } } } let mut w = csv::WriterBuilder::new().delimiter(b';').quote_style(csv::QuoteStyle::NonNumeric).from_writer(vec![]); w.write_record(["1.5", "a\"b", ""]).unwrap(); w.write_record(["x;y", "\n", "-3"]).unwrap(); println!("{:?} {:?}", w.write_record(["short"]).map_err(|e| e.to_string()), String::from_utf8(w.into_inner().unwrap()));
}
