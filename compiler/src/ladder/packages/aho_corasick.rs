//! aho-corasick = "=1.1.3"
use aho_corasick::{AhoCorasick, AhoCorasickKind, MatchKind};
const TEXT: &str = "Samwise and Sam went up the hill; Samantha saw them and waved a sam-sized flag.";
fn main() {
    let words = ["Sam", "Samwise", "sam", "and", "the", "them"];
    for kind in [MatchKind::Standard, MatchKind::LeftmostFirst, MatchKind::LeftmostLongest] {
        for engine in [AhoCorasickKind::NoncontiguousNFA, AhoCorasickKind::ContiguousNFA, AhoCorasickKind::DFA] {
            let ac = AhoCorasick::builder().match_kind(kind).kind(Some(engine)).build(words).unwrap();
            println!("{kind:?} {engine:?} {:?}", ac.find_iter(TEXT).map(|m| (m.pattern().as_usize(), m.start(), m.end())).collect::<Vec<_>>());
        }
    }
    let ac = AhoCorasick::new(words).unwrap();
    println!("{}", ac.find_overlapping_iter(TEXT).count());
    let fold = AhoCorasick::builder().ascii_case_insensitive(true).build(["SAM", "HILL"]).unwrap();
    println!("{}", fold.replace_all(TEXT, &["Tom", "peak"]));
}
