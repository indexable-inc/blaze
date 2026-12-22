//! unicode-properties = "=0.1.5"
use unicode_properties::{UnicodeEmoji, UnicodeGeneralCategory};
fn main() { for c in ['a', 'Z', '1', ' ', '中', '\u{301}', '€', '😀', '\u{378}', '#', '_'] { println!("{c:?} {:?} {:?} {:?} {}", c.general_category(), c.general_category_group(), c.emoji_status(), c.is_emoji_char()); } let mut h = 0u64; for c in '\0'..='\u{ffff}' { h = h.wrapping_mul(31).wrapping_add(c.general_category() as u64); } println!("{h:x}"); }
