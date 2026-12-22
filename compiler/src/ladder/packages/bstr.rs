//! bstr = { version = "=1.14.0", default-features = false, features = ["std"] }
use bstr::{ByteSlice, ByteVec, BStr, BString};
fn main() {
    let b = b"foo \xff\xfebar \xe2\x98\x83\xe2\x98 Baz\r\nline two\n\nend"; let s = b.as_bstr();
    println!("{s} {s:?} {:?}", s.to_str().map_err(|e| (e.valid_up_to(), e.error_len(), e.to_string())));
    println!("{:?} {:?}", s.chars().collect::<String>(), s.char_indices().rev().take(5).collect::<Vec<_>>());
    println!("{:?} {:?} {:?}", s.find("ba"), s.rfind("\n"), s.find_iter("a").collect::<Vec<_>>());
    println!("{:?} {:?}", s.lines().map(BStr::new).collect::<Vec<_>>(), s.split_str("ba").map(|x| x.len()).collect::<Vec<_>>());
    println!("{:?}", s.splitn_str(2, " ").map(|x| x.as_bstr()).collect::<Vec<_>>());
    println!("{:?} {:?}", s.replace("a", "<>").as_bstr(), s.to_ascii_uppercase().as_bstr());
    println!("{} {:?}", s.escape_bytes(), Vec::unescape_bytes(r"a\x00\xFFz\n\q\u{2603}").as_bstr());
    let mut v = BString::from("x"); v.push_str("yz"); v.push_char('é'); v.insert_str(1, b"\x80"); println!("{v:?} {:?}", v.pop_char()); println!("{:?}", v.trim_end_with(|c| c == 'z').as_bstr());
    println!("{:?}", s.utf8_chunks().map(|c| (c.valid().len(), c.invalid().len())).collect::<Vec<_>>());
}
