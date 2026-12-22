//! urlencoding = "=2.1.3"
fn main() { for s in ["a b&c=é/~", "", "plain", "%", "\u{0}\u{7f}"] { let e = urlencoding::encode(s); println!("{e} {:?}", urlencoding::decode(&e)); } println!("{:?} {:?} {:?}", urlencoding::decode("%zz+%4"), urlencoding::decode("%ff").is_err(), urlencoding::decode_binary(b"%ff%41")); println!("{}", urlencoding::Encoded("x y")); }
