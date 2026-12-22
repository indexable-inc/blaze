//! unicode-ident = "=1.0.27"
use unicode_ident::{is_xid_continue, is_xid_start};
fn main() {
    for c in ['a', '_', '7', 'é', '·', 'ß', '日', '\u{301}', '€', '\u{1f600}', '\u{10ffff}'] { println!("{c:?} {} {}", is_xid_start(c), is_xid_continue(c)); }
    let (mut start, mut more, mut edges, mut last) = (0u32, 0u32, 0u64, false);
    for c in '\0'..=char::MAX {
        let (s, x) = (is_xid_start(c), is_xid_continue(c));
        assert!(x || !s);
        start += s as u32;
        more += x as u32;
        if x != last { edges = edges.wrapping_mul(31).wrapping_add(c as u64); last = x; }
    }
    println!("{start} {more} {edges}");
}
