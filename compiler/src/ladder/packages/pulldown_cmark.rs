//! pulldown-cmark = { version = "=0.13.6", default-features = false, features = ["html"] }
use pulldown_cmark::{Options, Parser, html};

fn main() {
    let options =
        Options::ENABLE_TABLES | Options::ENABLE_TASKLISTS | Options::ENABLE_STRIKETHROUGH;
    for source in [
        "# Résumé\n\n[link][id] & `<code>`\n\n[id]: /a?b=1&c=2",
        "- [x] done\n- [ ] ~~later~~",
        "| a | b |\n|:-|-:|\n| 1 | 2 |",
        "[broken](\n\n```txt\n<unfinished>",
    ] {
        let mut out = String::new();
        html::push_html(&mut out, Parser::new_ext(source, options));
        println!("{out}");
    }
}
