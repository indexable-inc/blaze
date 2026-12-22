//! idna = "=1.1.0"
//! idna_adapter = "=1.0.0"
fn main() {
    for s in ["bücher.de", "faß.de", "Königsgäßchen", "xn--bcher-kva.de", "日本語。ＪＰ", "ليهمابتكلموشعربي؟", "a..b", "-a-", "xn--a", "\u{200d}x", "ex_ample", "☃.net", "Ａ", "", "xn--zca", "ا1", "a\u{0301}", "é"] {
        let (u, r) = idna::domain_to_unicode(s);
        println!("{s:?} {:?} {:?} {u:?} {}", idna::domain_to_ascii(s).ok(), idna::domain_to_ascii_strict(s).ok(), r.is_ok());
    }
    for s in ["München", "他们为什么不说中文", "3年B組金八先生", "abc", "", "-> $1.00 <-"] { let p = idna::punycode::encode_str(s).unwrap(); println!("{p} {:?}", idna::punycode::decode_to_string(&p)); }
    println!("{:?}", idna::punycode::decode_to_string("999999999"));
}
