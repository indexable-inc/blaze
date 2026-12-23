//! fuzzy-matcher = "=0.3.7"
use fuzzy_matcher::{FuzzyMatcher, skim::SkimMatcherV2};

fn main() {
    let matcher = SkimMatcherV2::default().smart_case();
    for (text, pattern) in [
        ("FileSystem", "fs"),
        ("FileSystem", "FS"),
        ("filesystem", "FS"),
        ("café東京", "é京"),
        ("abc", "ca"),
        ("abc", ""),
    ] {
        println!("{:?}", matcher.fuzzy_indices(text, pattern));
    }
}
