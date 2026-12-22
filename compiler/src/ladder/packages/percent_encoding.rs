//! percent-encoding = "=2.3.2"
use percent_encoding::{AsciiSet, CONTROLS, NON_ALPHANUMERIC, percent_decode, percent_decode_str, percent_encode, utf8_percent_encode};
use std::borrow::Cow;
const QUERY: &AsciiSet = &CONTROLS.add(b' ').add(b'"').add(b'#').add(b'<').add(b'>');
const FEW: &AsciiSet = &NON_ALPHANUMERIC.remove(b'-').remove(b'_');
fn kind(c: Cow<str>) -> &'static str { if let Cow::Borrowed(_) = c { "borrowed" } else { "owned" } }
fn main() {
    let text = "naïve <b>-_ \"50%\" #日本\n";
    println!("{}\n{}", utf8_percent_encode(text, QUERY), utf8_percent_encode(text, FEW));
    println!("{:?}", utf8_percent_encode("a b", QUERY).collect::<Vec<_>>());
    println!("{} {}", kind(utf8_percent_encode("plain", QUERY).into()), kind(utf8_percent_encode("a b", QUERY).into()));
    let code = utf8_percent_encode(text, FEW).to_string();
    println!("{} {}", percent_decode_str(&code).decode_utf8().unwrap() == text, kind(percent_decode_str("same").decode_utf8().unwrap()));
    println!("{:?} {:?}", percent_decode_str("%zz%4%41%").collect::<Vec<_>>(), percent_decode(b"%ff%e2%82").decode_utf8());
    println!("{} {:?}", percent_decode(b"%f0%9f%92%a9 %ff").decode_utf8_lossy(), FEW.complement() == NON_ALPHANUMERIC.complement().add(b'-').add(b'_'));
    let every: Vec<u8> = (0..=255).collect();
    let all = percent_encode(&every, NON_ALPHANUMERIC).to_string();
    println!("{all}");
    assert_eq!(percent_decode_str(&all).collect::<Vec<_>>(), every);
}
