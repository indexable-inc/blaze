//! unicode-normalization = "=0.1.26"
use unicode_normalization::{char::*, *};
fn main() {
    for s in ["é", "e\u{301}", "ﬁ①Å", "한글", "\u{1100}\u{1161}\u{11a8}", "q\u{307}\u{323}", "ẛ̣", "ｶﾞ", "\u{1d15e}", "a\u{300}\u{315}\u{5ae}b", "", "豈", "\u{fb2c}"] {
        println!("{} {} {} {}", s.nfc().collect::<String>().escape_unicode(), s.nfd().collect::<String>().escape_unicode(), s.nfkc().collect::<String>().escape_unicode(), s.nfkd().collect::<String>().escape_unicode());
        println!("{} {} {} {} {:?} {:?}", is_nfc(s), is_nfd(s), is_nfkc(s), is_nfkd(s), is_nfc_quick(s.chars()), is_nfd_quick(s.chars()));
    }
    println!("{:?} {:?} {:?}", compose('A', '\u{30a}'), compose('a', 'b'), compose('\u{1100}', '\u{1161}'));
    println!("{:?} {}", (0..0x3000u32).filter_map(char::from_u32).map(canonical_combining_class).fold([0u32; 3], |a, c| [a[0] + 1, a[1] + (c != 0) as u32, a[2].wrapping_mul(31) + c as u32]), (0..0x11000u32).filter_map(char::from_u32).filter(|c| is_combining_mark(*c)).count());
    println!("{}", format!("a{}b", "\u{300}".repeat(70)).stream_safe().count());
}
