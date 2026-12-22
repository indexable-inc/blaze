//! regex-automata = "=0.4.19"
use regex_automata::{Anchored, Input, dfa::{Automaton, dense, regex::Regex as Dfa, sparse}, hybrid::regex::Regex as Lazy, meta, nfa::thompson::{backtrack::BoundedBacktracker, pikevm::PikeVM}};
const TEXT: &str = "2024-02-29, x2023-1-1 and 1999-12-31; naïve café 0000-00-00";
fn main() {
    let date = r"\b[0-9]{4}-[0-9]{2}-[0-9]{2}\b".replace("\\b", "(?-u:\\b)");
    let vm = PikeVM::new(&date).unwrap();
    let mut cache = vm.create_cache();
    println!("{:?}", vm.find_iter(&mut cache, TEXT).map(|m| m.range()).collect::<Vec<_>>());
    let back = BoundedBacktracker::new(r"(\w+)-(\w+)").unwrap();
    let (mut cache, mut caps) = (back.create_cache(), back.create_captures());
    back.try_captures(&mut cache, TEXT, &mut caps).unwrap();
    println!("{:?} {:?}", caps.get_group(1), caps.get_group(2));
    let dfa = Dfa::new(&date).unwrap();
    println!("{:?}", dfa.find_iter(TEXT).map(|m| m.range()).collect::<Vec<_>>());
    let lazy = Lazy::new(&date).unwrap();
    let mut cache = lazy.create_cache();
    println!("{:?}", lazy.find_iter(&mut cache, TEXT).map(|m| m.range()).collect::<Vec<_>>());
    let whole = meta::Regex::new_many(&["caf.", r"[a-z]+ve", "and|x"]).unwrap();
    println!("{:?}", whole.find_iter(TEXT).map(|m| (m.pattern().as_usize(), &TEXT[m.range()])).collect::<Vec<_>>());
    let dense = dense::DFA::new("a[bc]+d|abcde").unwrap();
    let sparse: sparse::DFA<Vec<u8>> = dense.to_sparse().unwrap();
    let (bytes, _) = dense.to_bytes_little_endian();
    println!("{} {}", bytes.len(), sparse.to_bytes_little_endian().len());
    for text in ["abcbd", "abcde", "zabd", "ad"] {
        let input = Input::new(text).anchored(Anchored::Yes);
        println!("{text} {:?} {:?} {:?}", dense.try_search_fwd(&input), sparse.try_search_fwd(&input), dense.try_search_fwd(&Input::new(text)));
    }
}
