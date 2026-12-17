const SYMBOL: u8 = b"$sym7".strip_prefix(b"$sym").unwrap()[0];
const BODY: usize = [1u32, 2u32, 3u32].strip_suffix(&[2u32, 3u32]).unwrap().len();
const NO_MATCH: bool = b"x".strip_suffix(b"xx").is_none();
const EMPTY: usize = b"[]".strip_prefix(b"[]").unwrap().len();

fn main() {
    assert_eq!(SYMBOL, b'7');
    assert_eq!(BODY, 1usize);
    assert!(NO_MATCH);
    assert_eq!(EMPTY, 0usize);
}
