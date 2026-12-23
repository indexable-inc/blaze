fn sample(language: &crate::Language, text: &str, expected: &[(usize, usize, &str)]) {
    let mut i = 0;
    language.line(text, crate::State::default(), |a, b, kind| {
        assert_eq!((a, b, kind), expected[i]);
        i += 1;
    });
    assert_eq!(i, expected.len());
}

#[test]
fn languages() {
    sample(
        &crate::BASH,
        "echo \"x\" # y",
        &[(0, 4, "function"), (5, 8, "string"), (9, 12, "comment")],
    );
    sample(
        &crate::RUST,
        "fn f() {}",
        &[(0, 2, "keyword"), (3, 4, "function")],
    );
    sample(&crate::RUST, "'a: 'x'", &[(0, 2, "label"), (4, 7, "string")]);
    sample(
        &crate::BLAZE,
        "inline for",
        &[(0, 6, "keyword"), (7, 10, "keyword")],
    );
    sample(
        &crate::TYPESCRIPT,
        "let n: number",
        &[(0, 3, "keyword"), (7, 13, "type")],
    );
    sample(
        &crate::JAVASCRIPT,
        "this.x = 3",
        &[
            (0, 4, "variable.builtin"),
            (5, 6, "property"),
            (7, 8, "operator"),
            (9, 10, "number"),
        ],
    );
    sample(
        &crate::PYTHON,
        "def f():",
        &[(0, 3, "keyword"), (4, 5, "function")],
    );
    sample(
        &crate::JSON,
        "{\"a\":true}",
        &[(1, 4, "property"), (5, 9, "constant")],
    );
}

#[test]
fn user_delimiters() {
    let lang = crate::Language {
        regions: &[crate::Region {
            open: "«",
            close: "»",
            kind: "aside",
            multiline: true,
            nested: true,
            escape: None,
        }],
        words: &[("then", "action")],
        ..crate::EMPTY
    };
    sample(&lang, "««»» then", &[(0, 8, "aside"), (9, 13, "action")]);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Row {
    after: crate::State,
    spans: [(usize, usize, &'static str); 32],
}

fn row(lang: &crate::Language, source: &str, incoming: crate::State) -> Row {
    let mut spans = [(0, 0, ""); 32];
    let mut i = 0;
    let after = lang.line(source, incoming, |a, b, kind| {
        spans[i] = (a, b, kind);
        i += 1;
    });
    Row { after, spans }
}

fn edit(lang: &crate::Language, before: &str, after: &str) -> usize {
    let empty = row(lang, "", crate::State::default());
    let mut old = [("", empty); 33];
    let mut n = 0;
    let mut state = crate::State::default();
    for line in before.split_inclusive('\n') {
        let r = row(lang, line, state);
        old[n] = (line, r);
        state = r.after;
        n += 1;
    }
    let mut replacement = [empty; 33];
    let mut count = 0;
    let range = crate::update(
        &old[..n],
        after,
        |r| (r.0, r.1.after),
        |source, incoming| {
            let r = row(lang, source, incoming);
            replacement[count] = r;
            count += 1;
            r.after
        },
    );
    let mut i = 0;
    state = crate::State::default();
    for line in after.split_inclusive('\n') {
        let cached = if i < range.start {
            old[i].1
        } else if i < range.start + count {
            replacement[i - range.start]
        } else {
            old[range.end + i - range.start - count].1
        };
        let fresh = row(lang, line, state);
        assert_eq!(cached, fresh);
        state = fresh.after;
        i += 1;
    }
    assert_eq!(i, n - (range.end - range.start) + count);
    count
}

#[test]
fn convergence() {
    assert_eq!(edit(&crate::RUST, "a\nb\nc\n*/\nd", "a\n/*\nc\n*/\nd"), 3);
    assert_eq!(edit(&crate::RUST, "a\nb\nc", "a\nx\nb\nc"), 1);
    assert_eq!(edit(&crate::RUST, "a\nb\nc", "a\nc"), 0);
}

#[test]
fn random_edits() {
    let mut seed = 7usize;
    let mut bytes = *b"fn x() {\n/*a*/\n\"abc\"\n}\n";
    let alphabet = b"\n\n/*#'\"\\1a ";
    for lang in &[
        crate::BASH,
        crate::RUST,
        crate::BLAZE,
        crate::TYPESCRIPT,
        crate::JAVASCRIPT,
        crate::PYTHON,
        crate::JSON,
    ] {
        for _ in 0..256 {
            let old = bytes;
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            bytes[seed % old.len()] = alphabet[(seed >> 12) % alphabet.len()];
            edit(
                lang,
                core::str::from_utf8(&old).unwrap(),
                core::str::from_utf8(&bytes).unwrap(),
            );
        }
    }
}

#[test]
fn partial_input_and_nested_comments() {
    sample(&crate::RUST, "/* /* */ */ fn", &[(0, 11, "comment"), (12, 14, "keyword")]);
    sample(&crate::JSON, "\"中\\", &[(0, 4, "string"), (4, 5, "escape")]);
    sample(&crate::EMPTY, "ABC", &[]);
}
