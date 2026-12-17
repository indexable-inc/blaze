fn main() {
    // blaze-zir fills macro holes by pushing each escaped scalar.
    let mut unicode = String::new();
    for c in "\0\nA\u{85}\u{10ffff}".chars() {
        for escaped in c.escape_unicode() {
            unicode.push(escaped);
        }
    }
    assert_eq!(unicode.as_str(), "\\u{0}\\u{a}\\u{41}\\u{85}\\u{10ffff}");

    // parser::cook uses String::extend, preserving the short ASCII escapes.
    let mut default_text = String::new();
    let mut debug_text = String::new();
    for c in "\0\nA€".chars() {
        default_text.extend(c.escape_default());
        debug_text.extend(c.escape_debug());
    }
    assert_eq!(default_text.as_str(), "\\u{0}\\nA\\u{20ac}");
    assert_eq!(debug_text.as_str(), "\\0\\nA€");
    let mut hidden = String::new();
    hidden.extend('\u{200b}'.escape_debug());
    hidden.extend('\u{301}'.escape_debug());
    assert_eq!(hidden.as_str(), "\\u{200b}\\u{301}");
}
