//! glob = "=0.3.4"
use glob::{MatchOptions, Pattern};
fn main() {
    let o = MatchOptions { case_sensitive: false, require_literal_separator: true, require_literal_leading_dot: true };
    for p in ["*.rs", "**/*.txt", "a?c", "[a-cx]*", "[!0-9]z", "[[]x[]]", "a**b", "[", "***", "**/a/**", "", "é*"] {
        match Pattern::new(p) {
            Ok(p) => println!("{p} {:?}", ["m.rs", "a/b/c.TXT", "abc", ".rs", "xyz", "5z", "[x]", "x/a/b", "a", "", "éa", "d/m.rs"].map(|s| (p.matches(s), p.matches_with(s, o)))),
            Err(e) => println!("{p} {e} {:?}", e),
        }
    }
    println!("{}", Pattern::escape("a[b]*?c"));
}
