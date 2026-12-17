use core::fmt::Write;

use blaze_own::FixedString;
use blaze_sim::Root;

use super::*;

#[test]
fn patterns_match_as_glob_s_do() {
    let cases: &[(&str, &str, bool)] = &[
        ("", "", true),
        ("", "a", false),
        ("abc", "abc", true),
        ("abc", "abd", false),
        ("a?c", "abc", true),
        ("a?c", "ac", false),
        ("?", "/", true),
        ("*", "", true),
        ("*", "any/thing", true),
        ("a*", "a", true),
        ("a*c", "abbbc", true),
        ("a*c", "abbbd", false),
        ("*.rs", ".rs", true),
        ("*a*a*a*a*a*a*a*a*b", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", false),
        ("crates/*", "crates/a", true),
        ("crates/*", "crates/a/b", true),
        ("[ab]", "a", true),
        ("[ab]", "c", false),
        ("[a-c]x", "bx", true),
        ("[a-c]x", "dx", false),
        ("[!a-c]", "d", true),
        ("[!a-c]", "b", false),
        ("[]]", "]", true),
        ("[!]]", "]", false),
        ("[!]]", "x", true),
        ("[-a]", "-", true),
        ("[a-]", "-", true),
        ("**", "", true),
        ("**", "a/b/c", true),
        ("a/**/b", "a/b", true),
        ("a/**/b", "a/x/y/b", true),
        ("a/**/b", "a/xb", false),
        ("**/b", "b", true),
        ("**/b", "x/b", true),
        ("**/b", "xb", false),
        ("a/**", "a/", true),
        ("a/**", "a/x/y", true),
        ("a/**/**/b", "a/b", true),
        ("**/**/**/β", "é/x/β", true),
        ("**/**/**/β", "é/xβ", false),
        ("{a,b}", "{a,b}", true),
        ("{a,b}", "a", false),
        ("**/", "a", true),
        ("**/", "a/b", true),
        ("a/**", "a/xyz", true),
        ("**/b", "a/c", false),
        ("**/a/**/b/**/c", "α/a/β/b/γ/c", true),
        ("**/a/**/b/**/c", "α/a/β/b/γc", false),
        ("**/a/**/b/**/c", "α/a/βb/γ/c", false),
        ("**/a/**/b/**/c", "αa/β/b/γ/c", false),
        ("*é*?", "xéζλ", true),
        ("é?", "éé", true),
    ];
    for &(pattern, text, want) in cases {
        let parsed = Pattern::new_in(pattern, Root::default()).unwrap_or_else(|e| panic!("{pattern}: {e}"));
        assert_eq!(parsed.matches(text), want, "{pattern:?} on {text:?}");
        assert_eq!(naive(&parsed, text), want, "naive {pattern:?} on {text:?}");
    }
}

#[test]
fn cloned_class_ranges_outlive_the_original() {
    let copy = Pattern::new_in("[a-b]*[!x]*[α-γ]", Root::default()).unwrap().clone();
    assert!(copy.matches("axzβ"));
    assert!(!copy.matches("axxβ"));
    assert!(!copy.matches("zxzβ"));
    assert!(!copy.matches("axzδ"));
}

#[test]
fn bad_patterns_are_glob_s_errors() {
    let cases: &[(&str, usize, Refusal)] = &[
        ("***", 2, Refusal::Wildcards),
        ("a/***", 4, Refusal::Wildcards),
        ("a**", 0, Refusal::RecursiveWildcards),
        ("**a", 2, Refusal::RecursiveWildcards),
        ("a/**b", 4, Refusal::RecursiveWildcards),
        ("[", 0, Refusal::InvalidRange),
        ("[a", 0, Refusal::InvalidRange),
        ("x[]", 1, Refusal::InvalidRange),
        ("[!a", 0, Refusal::InvalidRange),
        ("[!]", 0, Refusal::InvalidRange),
    ];
    for &(pattern, pos, refusal) in cases {
        assert_eq!(Pattern::new_in(pattern, Root::default()), Err(PatternError { pos, refusal }), "{pattern:?}");
    }
    let error = Pattern::new_in("[", Root::default()).unwrap_err();
    let mut shown = FixedString::<64>::new();
    write!(shown, "{error}").unwrap();
    assert_eq!(shown.as_str(), "Pattern syntax error near position 0: invalid range pattern");
}

#[test]
fn metachars_are_glob_s() {
    assert!(!Pattern::new_in("abc", Root::default()).unwrap().has_metachars());
    for it in ["a*", "?", "[a]"] {
        assert!(Pattern::new_in(it, Root::default()).unwrap().has_metachars(), "{it}");
    }
}

/// glob 0.3's matcher, backtracking, under its default options: the oracle for the table.
fn naive(pattern: &Pattern<'_, Root>, text: &str) -> bool {
    #[derive(PartialEq)]
    enum Got {
        Match,
        Sub,
        Entire,
    }
    // glob's `follows_separator` is read only under options cargo does not set, but for `**`.
    fn from(tokens: &[Token], classes: &[Class], mut text: core::str::Chars<'_>) -> Got {
        for (at, token) in tokens.iter().enumerate() {
            match token {
                Token::AnySequence | Token::AnyRecursiveSequence => {
                    match from(&tokens[at + 1..], classes, text.clone()) {
                        Got::Sub => {}
                        Got::Match => return Got::Match,
                        Got::Entire => return Got::Entire,
                    }
                    while let Some(c) = text.next() {
                        if matches!(token, Token::AnyRecursiveSequence) && !is_separator(c) {
                            continue;
                        }
                        match from(&tokens[at + 1..], classes, text.clone()) {
                            Got::Sub => {}
                            Got::Match => return Got::Match,
                            Got::Entire => return Got::Entire,
                        }
                    }
                }
                Token::Char(_) | Token::AnyChar | Token::AnyWithin(_) | Token::AnyExcept(_) => {
                    let Some(c) = text.next() else { return Got::Entire };
                    let takes = match token {
                        Token::Char(it) => *it == c,
                        Token::AnyChar => true,
                        Token::AnyWithin(range) => Class::holds(&classes[range.clone()], c),
                        Token::AnyExcept(range) => !Class::holds(&classes[range.clone()], c),
                        Token::AnySequence | Token::AnyRecursiveSequence => false,
                    };
                    if !takes {
                        return Got::Sub;
                    }
                }
            }
        }
        if text.next().is_none() { Got::Match } else { Got::Sub }
    }
    from(&pattern.tokens, &pattern.classes, text.chars()) == Got::Match
}

const PIECES: &[&str] = &["a", "b", "/", ".", "*", "?", "**/", "[ab]", "[!a]", "[a-b]", "]"];
const LETTERS: &[char] = &['a', 'b', 'c', '/', '.'];

/// The table matcher and the backtracker agree on every pattern that parses.
#[test]
fn the_table_is_the_backtracker() {
    let kept = blaze_sim::kept::File::new(include_str!("../sim-kept.tapes"), env!("CARGO_PKG_NAME"));
    blaze_sim::check_kept(blaze_sim::Config::DEFAULT, kept, |tape| {
        let mut pattern = FixedString::<30>::new();
        for piece in tape.vec(0..=6, "pattern", |tape| *tape.one_of(PIECES, "piece")) {
            pattern.try_push_str(piece).unwrap();
        }
        let mut text = FixedString::<8>::new();
        for letter in tape.vec(0..=8, "text", |tape| *tape.one_of(LETTERS, "char")) {
            text.try_push(letter).unwrap();
        }
        if let Ok(parsed) = Pattern::new_in(&pattern, Root::default()) {
            assert_eq!(parsed.matches(&text), naive(&parsed, &text), "{pattern:?} on {text:?}");
        }
    });
}

/// Sorted fixture paths include parents. A trailing slash marks a directory.
struct Mem {
    entries: &'static [&'static str],
    dir_link: Option<&'static str>,
    denied: Option<&'static str>,
}

impl Mem {
    fn of(entries: &'static [&'static str]) -> Mem {
        Mem { entries, dir_link: None, denied: None }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum MemError {
    PermissionDenied,
    NotFound,
}

impl Tree for Mem {
    type Error = MemError;

    fn exists(&self, path: &str) -> bool {
        path == "/" || self.entries.iter().any(|entry| entry.trim_end_matches('/') == path)
    }

    fn is_dir(&self, path: &str) -> bool {
        path == "/" || self.entries.iter().any(|entry| entry.strip_suffix('/') == Some(path))
    }

    fn list(&self, path: &str) -> Result<cap::Vec<DirEntry>, Self::Error> using alloc: Alloc<'_> {
        if self.denied == Some(path) {
            return Err(MemError::PermissionDenied);
        }
        if !self.is_dir(path) {
            return Err(MemError::NotFound);
        }
        let mut out = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_alloc_elems(alloc));
        for entry in self.entries {
            let child = entry.trim_end_matches('/');
            let Some((parent, name)) = child.rsplit_once('/') else { continue };
            if parent == path.trim_end_matches('/') {
                out.reserve(1);
                out.push(DirEntry {
                    name: cap::String::from_str(name),
                    dir: entry.ends_with('/') && self.dir_link != Some(child),
                });
            }
        }
        Ok(LinearGuard::dismiss(out))
    }
}

fn assert_walk(tree: &Mem, pattern: &str, want: &[&str]) {
    let erased = Erased::new(Root::default());
    let a = erased.handle();
    let entries = with alloc = a { glob_in(tree, pattern).unwrap() };
    let entries = LinearGuard::new(entries, move |v| v.drop_with_alloc_elems(a));
    let paths = entries.iter().map(|entry| {
        entry.status.as_ref().unwrap();
        entry.path.as_str()
    });
    assert!(paths.eq(want.iter().copied()), "{pattern}: {:?} != {want:?}", entries.as_slice());
}

#[test]
fn directory_errors_keep_the_path_and_do_not_stop_siblings() {
    let mut tree = Mem::of(&["/w/", "/w/a/", "/w/a/file", "/w/b/", "/w/b/file"]);
    tree.denied = Some("/w/a");
    let erased = Erased::new(Root::default());
    let a = erased.handle();
    let entries = with alloc = a { glob_in(&tree, "/w/*/*").unwrap() };
    let entries = LinearGuard::new(entries, move |v| v.drop_with_alloc_elems(a));
    let [denied, found] = entries.as_slice() else { panic!("expected one error and one match") };
    assert_eq!(denied.path.as_str(), "/w/a");
    assert_eq!(denied.status, Err(MemError::PermissionDenied));
    assert_eq!(found.path.as_str(), "/w/b/file");
    assert!(found.status.is_ok());
}

#[test]
fn globstar_matches_directory_links_without_recursing_through_them() {
    let mut tree = Mem::of(&["/w/", "/w/link/", "/w/link/leaf", "/w/real/", "/w/real/leaf"]);
    tree.dir_link = Some("/w/link");
    assert_walk(&tree, "/w/**", &["/w/link", "/w/real"]);
    assert_walk(&tree, "/w/**/leaf", &["/w/real/leaf"]);
    assert_walk(&tree, "/w/link/*", &["/w/link/leaf"]);
    assert_walk(&tree, "/w/*/leaf", &["/w/link/leaf", "/w/real/leaf"]);
}

#[test]
fn deep_literal_walk_uses_the_worklist() {
    let tree = Mem::of(&["./"]);
    let storage = Erased::new(Root::default());
    let a = storage.handle();
    let mut pattern = LinearGuard::new(cap::String::new(), move |s| s.drop_with(a));
    with alloc = a {
        for _ in 0..16_384 {
            pattern.push_str("./");
        }
    };
    assert_walk(&tree, &pattern, &["."]);
}

#[test]
fn a_walk_is_glob_s() {
    let tree = Mem::of(&[
        "/w/", "/w/m/", "/w/m/.c/", "/w/m/a/", "/w/m/a/Cargo.toml", "/w/m/a/src/",
        "/w/m/b/", "/w/m/file", "/w/n/",
    ]);
    let cases: &[(&str, &[&str])] = &[
        ("/w/m/*", &["/w/m/.c", "/w/m/a", "/w/m/b", "/w/m/file"]),
        ("/w/m/*/", &["/w/m/.c", "/w/m/a", "/w/m/b"]),
        // A trailing `**` is the directories under the base: neither it nor a file.
        ("/w/m/**", &["/w/m/.c", "/w/m/a", "/w/m/a/src", "/w/m/b"]),
        ("/w/m/**/Cargo.toml", &["/w/m/a/Cargo.toml"]),
        ("/w/[mn]", &["/w/m", "/w/n"]),
        ("/w/m/a", &["/w/m/a"]),
        ("/w/m/zz", &[]),
        // `.` and `..` are added after the listing, so they come first, `..` before `.`.
        ("/w/m/.*", &["/w/m/..", "/w/m/.", "/w/m/.c"]),
    ];
    for &(pattern, want) in cases {
        assert_walk(&tree, pattern, want);
    }
}

#[test]
fn separated_globstars_expand_each_directory_once_per_position() {
    let tree = Mem::of(&[
        "/a/", "/a/a/", "/a/a/a/", "/a/a/a/b/", "/a/a/a/b/b/",
        "/a/a/a/b/b/c", "/a/a/a/b/b/d/", "/a/a/a/b/b/e",
    ]);
    assert_walk(&tree, "/**/a/**/b/**/c", &["/a/a/a/b/b/c"]);
    assert_walk(&tree, "/**/a/**/b/**", &["/a/a/a/b/b", "/a/a/a/b/b/d"]);
    assert_walk(&tree, "/**/**/a/**/**/e", &["/a/a/a/b/b/e"]);
    assert_walk(&tree, "/**/a/**/b/**/missing", &[]);
}

#[test]
fn fixed_ends_and_single_stars_scale_with_characters() {
    let storage = Erased::new(Root::default());
    let a = storage.handle();
    let mut suffix = LinearGuard::new(cap::String::new(), move |s| s.drop_with(a));
    let mut text = LinearGuard::new(cap::String::new(), move |s| s.drop_with(a));
    with alloc = a {
        suffix.push('*');
        for _ in 0..16_384 {
            suffix.push('?');
            text.push('é');
        }
    };
    let fixed = suffix.strip_prefix('*').unwrap();
    assert!(Pattern::new_in(fixed, Root::default()).unwrap().matches(&text));
    assert!(Pattern::new_in(&suffix, Root::default()).unwrap().matches(&text));
}
