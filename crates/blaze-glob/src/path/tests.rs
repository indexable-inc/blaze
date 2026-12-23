//! The two languages it replaces, case by case: blaze-roots' declared-file globs and git's
//! ignore patterns (git's `t3070-wildmatch.sh` rows that are about one path), every refusal,
//! and the matcher against a naive recursive reference as a property.

use blaze_own::{DropWith, Erased, FixedString, LinearGuard, cap};
use blaze_sim::{Config, Root, check};

use super::*;

fn pat(text: &str) -> PathPattern<'_> {
    PathPattern::new(text).unwrap()
}

/// blaze-roots' cases, moved with its matcher.
#[test]
fn declared_file_globs() {
    let cases: [(&str, &str, bool); 22] = [
        ("src/lib.rs", "src/lib.rs", true),
        ("src/lib.rs", "src/main.rs", false),
        ("src/*.rs", "src/lib.rs", true),
        ("src/*.rs", "src/a/lib.rs", false),
        ("*.rs", "lib.rs", true),
        ("*.rs", "src/lib.rs", false),
        ("src/**", "src", false),
        ("src/**", "src/lib.rs", true),
        ("src/**", "src/a/b/c.rs", true),
        ("src/**/*.rs", "src/lib.rs", true),
        ("src/**/*.rs", "src/a/b/c.rs", true),
        ("src/**/*.rs", "src/a/b/c.txt", false),
        ("**/*.rs", "lib.rs", true),
        ("**/*.rs", "a/b/lib.rs", true),
        ("**", "a", true),
        ("**", "a/b", true),
        ("a/**/b", "a/b", true),
        ("a/**/b", "a/x/y/b", true),
        ("a/**/b", "a/x/y/c", false),
        ("a/**/**/b", "a/b", true),
        ("l?b.rs", "lib.rs", true),
        ("l?b.rs", "liib.rs", false),
    ];
    for (pattern, path, want) in cases {
        assert_eq!(pat(pattern).matches(path), want, "{pattern} on {path}");
    }
}

#[test]
fn reaches_only_directories_a_file_beneath_could_match() {
    let cases: [(&str, &str, bool); 9] = [
        ("src/**", "src", true),
        ("src/**", "tests", false),
        ("src/*.rs", "src", true),
        ("src/*.rs", "src/a", false),
        ("src/lib.rs", "src/lib.rs", false),
        ("*/lib.rs", "anything", true),
        ("**/x", "a/b/c", true),
        ("a/b", "a", true),
        ("a/b", "b", false),
    ];
    for (pattern, dir, want) in cases {
        assert_eq!(pat(pattern).reaches(dir), want, "{pattern} reaching {dir}");
    }
}

/// git's wildmatch rows (t3070) that use only path-segment semantics.
#[test]
fn gitignore_patterns() {
    let cases: [(&str, &str, bool); 34] = [
        ("foo", "foo", true),
        ("bar", "foo", false),
        ("???", "foo", true),
        ("??", "foo", false),
        ("*", "foo", true),
        ("f*", "foo", true),
        ("*f", "foo", false),
        ("*foo*", "foo", true),
        ("*ob*a*r*", "foobar", true),
        ("*ab", "aaaaaaabababab", true),
        ("foo\\*", "foo*", true),
        ("foo\\*bar", "foobar", false),
        ("f\\\\oo", "f\\oo", true),
        ("*[al]?", "ball", true),
        ("[ten]", "ten", false),
        ("**[!te]", "ten", true),
        ("**[!ten]", "ten", false),
        ("t[a-g]n", "ten", true),
        ("t[!a-g]n", "ten", false),
        ("t[!a-g]n", "ton", true),
        ("t[^a-g]n", "ton", true),
        ("a[]]b", "a]b", true),
        ("a[]-]b", "a-b", true),
        ("a[]-]b", "a]b", true),
        ("a[]-]b", "aab", false),
        ("a[]a-]b", "aab", true),
        ("]", "]", true),
        ("foo*bar", "foo/baz/bar", false),
        ("foo?bar", "foo/bar", false),
        ("foo**bar", "foo/baz/bar", false),
        ("foo/**/bar", "foo/baz/bar", true),
        ("foo/**/bar", "foo/b/a/z/bar", true),
        ("**/foo", "XXX/foo", true),
        ("*/foo", "bar/baz/foo", false),
    ];
    for (pattern, path, want) in cases {
        assert_eq!(pat(pattern).matches(path), want, "{pattern} on {path}");
    }
}

#[test]
fn posix_classes_and_characters() {
    let cases: [(&str, &str, bool); 14] = [
        ("[[:alpha:]][[:digit:]][[:upper:]]", "a1B", true),
        ("[[:digit:][:upper:][:space:]]", "A", true),
        ("[[:digit:][:upper:][:space:]]", "a", false),
        ("[[:digit:][:upper:][:space:]]", " ", true),
        ("[[:xdigit:]]", "f", true),
        ("[[:xdigit:]]", "g", false),
        ("[[:punct:]]", ",", true),
        ("[a-c[:digit:]x-z]", "5", true),
        ("[a-c[:digit:]x-z]", "y", true),
        ("[a-c[:digit:]x-z]", "q", false),
        ("?.txt", "é.txt", true),
        ("[à-ÿ]", "é", true),
        (r"**/*\é[\λ]?", "dir/前éλ字", true),
        (r"**/*\é[\λ]?", "dir/前éλ", false),
    ];
    for (pattern, path, want) in cases {
        assert_eq!(pat(pattern).matches(path), want, "{pattern} on {path}");
    }
}

#[test]
fn hyphen_before_named_class_is_literal() {
    let class = pat("[é-[:digit:]]");
    for ch in ["é", "-", "7"] {
        assert!(class.matches(ch), "{ch}");
    }
    assert!(!class.matches("i"));
    assert!(!pat("[!é-[:digit:]]").matches("7"));
    assert!(pat(r"[é\-[:digit:]]").matches("-"));
    assert!(pat("[A-[:x]").matches("B"));
    assert_eq!(PathPattern::new("[é-[:oops:]]"), Err(PathPatternError::UnknownClass { at: 4 }));
    assert_eq!(PathPattern::new("[é-[:digit2:]]"), Err(PathPatternError::UnknownClass { at: 4 }));
    assert_eq!(PathPattern::new("[é-[:λ:]]"), Err(PathPatternError::UnknownClass { at: 4 }));
}

#[test]
fn retry_after_multibyte_segments_and_escaped_class_items() {
    let pattern = pat(r"**/α*\β[\]Ω[:digit:]]/**");
    assert!(pattern.matches("αβλ/é/αβ🦀β]/x"));
    assert!(pattern.matches("αβ7/x"));
    assert!(!pattern.matches("αβΩ"));
    assert_eq!(PathPattern::new(r"é[\Ω\/]"), Err(PathPatternError::SlashInToken { at: 7 }));
}

#[test]
fn segment_boundaries_are_lexical() {
    for (pattern, path, want) in [
        ("a/b", "/a/b", false),
        ("a/b", "a/b/", false),
        ("a/b", "a//b", false),
        ("a//b", "a//b", true),
        ("a/b", "a/./b", false),
        ("a/**/b", "a/../.hidden/b", true),
        ("**/b", r"a\b", false),
        (r"a\\b", r"a\b", true),
        ("a?b", "a\0b", true),
        ("[z-a]", "z", false),
        ("[!z-a]", "z", true),
        ("*?[α-ω]", "🦀éβ", true),
        ("{a,{b,c}}", "b", false),
    ] {
        assert_eq!(pat(pattern).matches(path), want, "{pattern:?} on {path:?}");
    }
}

#[test]
fn refusals_name_their_offset() {
    assert_eq!(PathPattern::new(""), Err(PathPatternError::Empty));
    assert_eq!(PathPattern::new("a[bc"), Err(PathPatternError::UnclosedClass { at: 1 }));
    assert_eq!(PathPattern::new("[!]"), Err(PathPatternError::UnclosedClass { at: 0 }));
    assert_eq!(PathPattern::new("[]"), Err(PathPatternError::UnclosedClass { at: 0 }));
    assert_eq!(PathPattern::new("é[a-"), Err(PathPatternError::UnclosedClass { at: 2 }));
    assert_eq!(PathPattern::new("[[:alpha:]"), Err(PathPatternError::UnclosedClass { at: 0 }));
    assert_eq!(PathPattern::new("x[[:word:]]"), Err(PathPatternError::UnknownClass { at: 2 }));
    assert_eq!(PathPattern::new("a\\"), Err(PathPatternError::TrailingEscape { at: 1 }));
    assert_eq!(PathPattern::new("a\\/b"), Err(PathPatternError::SlashInToken { at: 2 }));
    assert_eq!(PathPattern::new("[a/b]"), Err(PathPatternError::SlashInToken { at: 2 }));
    assert!(pat("src/lib.rs").is_literal());
    assert!(!pat("src/*.rs").is_literal());
    assert!(!pat("a\\b").is_literal());
}

/// A naive recursive matcher over the same language, the spec the iterative one is held to.
mod reference {
    use core::str::Split;

    pub fn matches(pattern: &str, path: &str) -> bool {
        let mut names = path.split('/');
        if path.is_empty() {
            let _empty = names.next();
        }
        segments(pattern.split('/'), names)
    }

    fn segments(mut pattern: Split<'_, char>, mut path: Split<'_, char>) -> bool {
        match pattern.next() {
            None => path.next().is_none(),
            Some("**") if pattern.clone().next().is_none() => path.next().is_some(),
            Some("**") => loop {
                if segments(pattern.clone(), path.clone()) {
                    break true;
                }
                if path.next().is_none() {
                    break false;
                }
            },
            Some(first) => match path.next() {
                Some(name) => segment(first.as_bytes(), name.as_bytes()) && segments(pattern, path),
                None => false,
            },
        }
    }

    /// ASCII only: `*`, `?`, literals (the property draws from that alphabet).
    fn segment(pattern: &[u8], text: &[u8]) -> bool {
        match pattern.split_first() {
            None => text.is_empty(),
            Some((b'*', rest)) => (0..=text.len()).any(|skip| segment(rest, &text[skip..])),
            Some((b'?', rest)) => !text.is_empty() && segment(rest, &text[1..]),
            Some((c, rest)) => text.first() == Some(c) && segment(rest, &text[1..]),
        }
    }
}

/// Patterns and paths drawn from a small alphabet (so they meet), matched both ways.
#[test]
fn property_matches_the_recursive_reference() {
    check(Config::DEFAULT, |tape| {
        let draw = |label: &'static str, wild: bool| -> FixedString<11> {
            let count: usize = tape.int_in(1..=4, label);
            let mut text = FixedString::new();
            for _ in 0..count {
                let choice: u8 = tape.int_in(0..=if wild { 6 } else { 2 }, label);
                let segment = match choice {
                    0 => "a",
                    1 => "b",
                    2 => "ab",
                    3 => "*",
                    4 => "**",
                    5 => "a*",
                    _ => "?b",
                };
                if !text.is_empty() {
                    text.try_push('/').unwrap();
                }
                text.try_push_str(segment).unwrap();
            }
            text
        };
        let pattern = draw("pattern", true);
        let path = draw("path", false);
        assert_eq!(
            pat(&pattern).matches(&path),
            reference::matches(&pattern, &path),
            "{pattern} on {path}"
        );
    });
}

#[test]
fn long_anchored_suffixes_and_disjoint_star_runs() {
    let storage = Erased::new(Root::default());
    let a = storage.handle();
    let mut pattern = LinearGuard::new(cap::String::new(), move |s| s.drop_with(a));
    let mut longer = LinearGuard::new(cap::String::new(), move |s| s.drop_with(a));
    with alloc = a {
        pattern.push_str("**/");
        for _ in 0..16_384 {
            pattern.push_str("a/");
            longer.push_str("a/a/");
        }
        pattern.push('b');
        longer.push('c');
    };
    assert!(pat(&pattern).matches(pattern.strip_prefix("**/").unwrap()));
    assert!(!pat(&pattern).matches(&longer));
    assert!(pat("**/**/x").matches("x"));
    assert!(!pat("a/**/x").matches("x"));
    assert!(pat("α*β**γ*δ").matches("αβγδ"));
    assert!(!pat("a*aa*a").matches("aaa"));
    assert!(pat(r"x\*y*").matches("x*y"));
}
