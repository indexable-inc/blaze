//! unicode-width = "=0.2.3"
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};
fn main() {
    for s in ["", "abc", "ｆｕｌｌ", "日本語", "e\u{301}", "👩‍👩‍👧", "🇫🇷", "☂\u{fe0f}", "\u{200b}x", "ﷺ", "각", "a\tb\r\n", "สวัสดี", "لا"] {
        println!("{:?} {} {}", s, s.width(), s.width_cjk());
    }
    let mut sum = [0usize; 4];
    for c in (0..0x30000).filter_map(char::from_u32) { sum[c.width().unwrap_or(3)] += 1; }
    println!("{sum:?} {:?} {:?}", '\0'.width(), '¡'.width_cjk());
}
