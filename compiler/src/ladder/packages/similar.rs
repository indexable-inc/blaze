//! similar = "=3.3.0"
use similar::*;
fn main() {
    let a = "one\ntwo\nthree\nfour\nfive\nsix\nseven\neight\nnine\n"; let b = "one\n2\nthree\nfour\nfive\nsix\nsept\neight\nextra\nnine";
    for alg in [Algorithm::Myers, Algorithm::Patience, Algorithm::Lcs] { let d = TextDiff::configure().algorithm(alg).diff_lines(a, b); println!("{:?} {}", d.ops(), d.ratio()); for c in d.iter_all_changes() { print!("{}{:?} {:?} {c}", c.tag(), c.old_index(), c.new_index()); } println!(); println!("{}", d.unified_diff().context_radius(1).header("a", "b")); }
    let w = TextDiff::from_words("the quick  fox", "a quick red fox"); println!("{:?}", w.iter_all_changes().map(|c| format!("{}{}", c.tag(), c.value())).collect::<Vec<_>>()); println!("{:?}", TextDiff::from_chars("kitten", "sitting").ops());
    println!("{:?} {:?}", capture_diff_slices(Algorithm::Myers, &[1, 2, 3, 4], &[2, 4, 5]), get_close_matches("appel", &["ape", "apple", "peach", "puppy"], 3, 0.6));
}
