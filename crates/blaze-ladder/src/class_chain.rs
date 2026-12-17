//! A refusal's class for the survey: its `Debug` form's leading chain of variant names
//! (`Check(Solve(Overflow`), never cut at its first parenthesis (walk-AH Brief 2: 420 refusals
//! of unrelated causes were one class, "callee: resolve Check").

/// The most characters of a string field [`class_chain`] keeps.
const CHAIN_TEXT_CHARS: usize = 80;

/// A refusal's typed name with its causes: the `Debug` form's leading chain of variant names,
/// `Outer(Inner(Leaf`, at most `depth` names (identifiers, each starting with a letter or `_`,
/// and `(` only, stopping at the first other character), then, where the chain ends at a
/// string field (`Unported("..")`, a fixed text), that text cut at [`CHAIN_TEXT_CHARS`]. No
/// field values (an `ItemKey`'s number, a node id): one cause stays one class.
pub(crate) fn class_chain(debug: &str, depth: usize) -> Box<str> {
    let bytes = debug.as_bytes();
    let mut end = 0;
    let mut names = 0;
    loop {
        let start = end;
        if bytes.get(end).is_some_and(|&b| b.is_ascii_alphabetic() || b == b'_') {
            end += 1;
            while bytes.get(end).is_some_and(|&b| b.is_ascii_alphanumeric() || b == b'_') {
                end += 1;
            }
        }
        if end == start {
            break;
        }
        names += 1;
        if names >= depth || bytes.get(end) != Some(&b'(') {
            break;
        }
        // The `(` opening the next level.
        end += 1;
    }
    // Only ASCII bytes advanced the cursor, so it is on a character boundary.
    let mut chain: String = debug.chars().take(end).collect();
    if chain.ends_with('(') {
        if let Some(rest) = debug.get(end..).and_then(|tail| tail.strip_prefix('"')) {
            chain.push('"');
            let mut escaped = false;
            for c in rest.chars().take(CHAIN_TEXT_CHARS) {
                if c == '"' && !escaped {
                    break;
                }
                escaped = c == '\\' && !escaped;
                chain.push(c);
            }
            chain.push('"');
        } else {
            // A non-name field (a number, a tuple) ends the chain at its name.
            chain.pop();
        }
    }
    chain.into_boxed_str()
}

#[cfg(test)]
mod tests {
    use super::class_chain;

    /// Expected: every assertion holds; the test prints nothing. A wrong fix (the old
    /// `class_of`, cut at the first `(`) gives `Check` for the first case and fails.
    #[test]
    fn class_chain_names_the_inner_variants_and_no_field_values() {
        // Three levels, the third's fields (an item key) dropped.
        assert_eq!(&*class_chain("Check(Solve(Overflow { depth: 7, item: ItemKey(1234) }))", 3), "Check(Solve(Overflow");
        // A deeper chain stops at `depth` names.
        assert_eq!(&*class_chain("Check(Malformed(Node(Edge(3))))", 3), "Check(Malformed(Node");
        // A fixed text (`Unported(&'static str)`) is kept: it names the form.
        assert_eq!(&*class_chain("Check(Unported(\"a `yield` \\\"here\\\"\"))", 3), "Check(Unported(\"a `yield` \\\"here\\\"\"");
        // A struct variant at the top is its name only: two keys never make two classes.
        assert_eq!(&*class_chain("NoImpl { trait_: ItemKey(1), item: ItemKey(2) }", 3), "NoImpl");
        assert_eq!(&*class_chain("NoImpl { trait_: ItemKey(9), item: ItemKey(8) }", 3), "NoImpl");
        // A number is no name: the chain ends at the name before it.
        assert_eq!(&*class_chain("Item(LibKey(42), Need(LibKey(7)))", 3), "Item(LibKey");
        assert_eq!(&*class_chain("Missing(42)", 3), "Missing");
    }
}
