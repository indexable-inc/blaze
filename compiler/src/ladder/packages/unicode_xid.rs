//! unicode-xid = "=0.2.6"
use unicode_xid::UnicodeXID;
fn main() {
    for r in [0..0x80u32, 0x80..0x800, 0x800..0x3000, 0x3000..0xd800, 0xe000..0x10000, 0x10000..0x20000] { let c = || r.clone().filter_map(char::from_u32); println!("{} {}", c().filter(|c| UnicodeXID::is_xid_start(*c)).count(), c().filter(|c| UnicodeXID::is_xid_continue(*c)).fold(7u32, |a, c| a.wrapping_mul(31) ^ c as u32)); }
}
