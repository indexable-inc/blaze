//! pretty_assertions = "=1.4.1"
use pretty_assertions::{Comparison, StrComparison};
fn main() { println!("{}", Comparison::new(&vec![("a", 1), ("b", 2)], &vec![("a", 1), ("c", 3)])); println!("{}", StrComparison::new("one\ntwo three", "one\ntwo tree\n")); let r = std::panic::catch_unwind(|| pretty_assertions::assert_ne!(1, 1)); println!("{}", r.is_err()); }
