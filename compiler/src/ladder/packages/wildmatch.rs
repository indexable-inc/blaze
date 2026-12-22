//! wildmatch = "=2.7.0"
use wildmatch::{WildMatch, WildMatchPattern};
fn main() { for p in ["*", "", "a*b", "?a*", "**x?", "é?*z", "*aab"] { let w = WildMatch::new(p); println!("{p} {:?}", ["", "ab", "aXXb", "xab", "xy", "éaz", "aaaab", "a"].map(|t| w.matches(t))); } println!("{} {}", WildMatchPattern::<'%', '_'>::new("a_c%").matches("abcdef"), WildMatch::new_case_insensitive("AB*").matches("abc")); }
