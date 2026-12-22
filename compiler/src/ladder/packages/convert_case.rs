//! convert_case = "=0.12.0"
use convert_case::*;
fn main() {
    for s in ["myHTTPServer2Go", "snake_case_word", "Some words-HERE", "ÉcoleÀParis", "", "__x__", "a1B2c", "ALLCAPS", "ßeta x"] { for c in [Case::Snake, Case::Camel, Case::Pascal, Case::Kebab, Case::Constant, Case::Title, Case::Sentence, Case::Train, Case::Flat, Case::Ada] { print!("{:?} ", s.to_case(c)); } println!("{:?}", s.from_case(Case::Camel).to_case(Case::Snake)); }
    println!("{}", Converter::new().set_boundaries(&[Boundary::Underscore]).set_delimiter("..").set_pattern(Pattern::Capital).convert("ab_cD_e-f"));
}
