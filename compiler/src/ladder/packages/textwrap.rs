//! textwrap = { version = "=0.16.4", default-features = false, features = ["smawk", "std", "unicode-width"] }
use textwrap::*;
fn main() {
    let t = "Memory safety without garbage collection. Concurrency without data races.  Ünïcödé 日本語のテキスト hyphen-ated anti\u{ad}dis supercalifragilistic.\n\nNew paragraph\there.";
    for w in [1, 7, 20, 33, 80] {
        for o in [Options::new(w), Options::new(w).wrap_algorithm(WrapAlgorithm::FirstFit).break_words(false), Options::new(w).initial_indent("* ").subsequent_indent("  ").word_separator(WordSeparator::AsciiSpace)] { println!("{:?}", wrap(t, o)); }
    }
    println!("{}", fill(t, 24)); println!("{:?}", unfill("a b\nc d\n")); println!("{}", refill("> foo bar\n> baz", 9));
    println!("{:?} {:?}", dedent("    a\n      b\n\n    c"), indent("x\n\ny\n", "--")); println!("{:?}", wrap_columns("one two three four five six", 2, 20, "|", "/", "|"));
    println!("{}", core::display_width("日本 é"));
}
