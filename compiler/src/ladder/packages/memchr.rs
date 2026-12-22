//! memchr = "=2.7.6"
use memchr::{memchr, memchr2, memchr3_iter, memchr_iter, memmem, memrchr};
const TEXT: &str = "It is a truth universally acknowledged, that a single man in possession of a good fortune, must be in want of a wife.";
fn main() {
    let text = TEXT.as_bytes();
    println!("{:?} {:?} {:?}", memchr(b'k', text), memrchr(b'k', text), memchr(b'Z', text));
    println!("{:?} {:?}", memchr2(b',', b'.', text), memchr_iter(b'a', text).collect::<Vec<_>>());
    println!("{}", memchr3_iter(b'i', b'o', b'u', text).count());
    println!("{:?} {:?}", memmem::find(text, b"good fortune"), memmem::rfind(text, b" a "));
    let long = TEXT.repeat(40);
    let finder = memmem::Finder::new("wife.It");
    println!("{:?}", finder.find_iter(long.as_bytes()).take(5).collect::<Vec<_>>());
    println!("{} {:?}", finder.find_iter(long.as_bytes()).count(), memmem::find(long.as_bytes(), b"wives"));
    for start in 0..40 { assert_eq!(memchr(b'.', &long.as_bytes()[start..]), Some(TEXT.len() - 1 - start)); }
}
