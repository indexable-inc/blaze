//! compact_str = "=0.10.0"
use compact_str::{format_compact, CompactString, ToCompactString};
fn main() {
    for n in [0, 1, 22, 23, 24, 25, 40, 100] { let t: String = "abcdeé".chars().cycle().take(n).collect(); let mut c = CompactString::new(&t); println!("{n} {} {} {} {}", c == t, c.len(), c.is_heap_allocated(), c.capacity() >= c.len()); c.push('日'); c.push_str("xy"); println!("{c} {:?} {}", c.pop(), c.len()); c.insert(0, 'Z'); println!("{:?}", c.remove(0)); c.truncate(1); c.shrink_to_fit(); println!("{c:?} {}", c.is_heap_allocated()); }
    println!("{} {} {} {} {}", 12345u32.to_compact_string(), (-7i64).to_compact_string(), true.to_compact_string(), 'q'.to_compact_string(), u128::MAX.to_compact_string()); println!("{:?} {:?}", format_compact!("{:>5}|{:x}", 1, 255), CompactString::const_new("static").as_static_str());
    let mut c = CompactString::from("hello wonderful world of strings"); c.replace_range(6..15, "big"); c.retain(|c| c != 'o'); println!("{c}"); println!("{:?}", c.drain(..3).collect::<String>()); println!("{c} {:?} {:?}", CompactString::from_utf8(b"\xff").is_err(), CompactString::from_utf8_lossy(b"a\xffb")); println!("{:?}", ["a", "b"].iter().map(|s| s.to_compact_string()).collect::<CompactString>()); println!("{}", std::mem::size_of::<Option<CompactString>>());
}
