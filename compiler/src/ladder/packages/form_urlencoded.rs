//! form_urlencoded = "=1.2.3"
use form_urlencoded::{Serializer, byte_serialize, parse};
fn main() {
    println!("{:?}", parse(b"a=1+2&b=%E2%9C%93&&c&=d&e=%zz%ff").collect::<Vec<_>>());
    let mut s = Serializer::new(String::from("x?")); s.append_pair("k y", "é&=").append_key_only("only").extend_pairs([("1", "~*-._")]);
    println!("{} {}", s.finish(), byte_serialize(b"a b\xff").collect::<String>());
    println!("{}", Serializer::for_suffix(String::from("p?q"), 2).append_pair("a", "b").finish());
}
