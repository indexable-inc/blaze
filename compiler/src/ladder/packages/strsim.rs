//! strsim = "=0.11.1"
use strsim::*;
fn main() {
    for (a, b) in [("", ""), ("kitten", "sitting"), ("Zoë", "Zoe"), ("martha", "marhta"), ("dixon", "dicksonx"), ("ab", "ba"), ("a cat", "an abct"), ("x", "")] {
        println!("{} {} {} {}", levenshtein(a, b), osa_distance(a, b), damerau_levenshtein(a, b), normalized_levenshtein(a, b));
        println!("{} {} {} {:?}", jaro(a, b), jaro_winkler(a, b), sorensen_dice(a, b), hamming(a, b));
        println!("{}", normalized_damerau_levenshtein(a, b));
    }
    println!("{}", generic_levenshtein(&[1, 2, 3], &[1, 2, 3, 4, 5]));
}
