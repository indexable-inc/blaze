//! regex-syntax = "=0.8.12"
use regex_syntax::{Parser, ParserBuilder, ast, hir::{Hir, literal::Extractor}, utf8::Utf8Sequences};
fn main() {
    for text in ["a|b|c", "(?i)k\\d{2,}?", "[a-c&&[^b]]x*", "(?P<name>\\w+)\\b", "[[:alpha:]--k]", "\\p{Greek}|ß", "(?s-u:.)", "^$", "foo|foobar|fo"] {
        let hir: Result<Hir, _> = ParserBuilder::new().utf8(false).build().parse(text);
        match hir {
            Ok(h) => {
                let p = h.properties();
                println!("{text}  =>  {} {:?} {:?} {} {:?}", if text.contains("\\w") || text.contains("Greek") { "..".into() } else { h.to_string() }, p.minimum_len(), p.maximum_len(), p.explicit_captures_len(), Extractor::new().extract(&h).literals().map(|l| l.len()));
            }
            Err(e) => println!("{e}"),
        }
    }
    println!("{:?}", ast::parse::Parser::new().parse("x(?:y|z)+").unwrap());
    for bad in ["(", "a**", "[z-a]", "\\p{Nope}", "(?P<a>.)(?P<a>.)", "x{5,2}", "*"] { println!("{}", Parser::new().parse(bad).unwrap_err()); }
    for s in Utf8Sequences::new('\u{0}', '\u{ffff}') { println!("{s:?}"); }
    println!("{} {}", regex_syntax::escape("1.5+[x]"), regex_syntax::is_word_character('é'));
}
