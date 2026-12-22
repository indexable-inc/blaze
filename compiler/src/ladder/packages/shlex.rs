//! shlex = "=2.0.1"
fn main() {
    for s in ["a b  c", "'x y' \"z\\\"w\" \\ q", "a # comment\n b", "'open", "é '日 本'", "", "a\\\nb"] {
        println!("{:?} {:?}", s, shlex::split(s));
    }
    for s in ["plain", "", "has space", "it's", "a\"$`\\!", "new\nline", "^x"] { println!("{:?}", shlex::try_quote(s)); }
    println!("{:?} {:?}", shlex::try_join(["a", "b c", "'"]), shlex::try_quote("nul\0"));
}
