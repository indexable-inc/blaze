use core::alloc::Allocator;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::String, testing::heap};
use blaze_sim::{Broke, Config, Tape, check, control};

use super::{Match, Regex, RegexError, RegexErrorKind, RegexLimits, RegexPlant};

#[cfg(test)]
#[track_caller]
fn must_ok<T>(result: Result<T, RegexError>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_err<T>(result: Result<T, RegexError>, context: &str) -> RegexError {
    match result {
        Err(error) => error,
        Ok(_) => panic!("{context}: expected a regex error"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_some<T>(value: Option<T>, context: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{context}: expected a match"),
    }
}

fn assert_is_core_error<E: core::error::Error>(_: &E) {}

fn scan_output<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] result: Result<T, RegexError>,
) -> Result<LinearGuard<T, impl FnOnce(T) + 'a>, RegexError> using alloc: Alloc<'a> {
    Ok(LinearGuard::new(result?, move |v: T| v.drop_with(alloc)))
}

fn test_text<'a>(a: Alloc<'a>) -> LinearGuard<String, impl FnOnce(String) + 'a> {
    LinearGuard::new(String::new(), move |v| v.drop_with(a))
}

fn repeat_char<'a>(ch: char, count: usize, a: Alloc<'a>) -> LinearGuard<String, impl FnOnce(String) + 'a> {
    let mut s = test_text(a);
    with alloc = a {
        s.reserve(count * ch.len_utf8());
        for _ in 0..count {
            s.push(ch);
        }
    };
    s
}

#[test]
fn literals_dot_and_utf8() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::SHIPPED;
    let steps = lim.most_steps;

    let re = must_ok(Regex::compile("café .!", lim, a), "compile");
    assert!(must_ok(re.is_match("hello café ☕! bye", steps, a), "match"));
    let m = must_some(must_ok(re.find("hello café ☕! bye", steps, a), "find"), "some");
    assert_eq!(m.as_str("hello café ☕! bye"), "café ☕!");

    // `.` does not match `\n` by default, but does under `(?s)`.
    let dot = must_ok(Regex::compile("a.b", lim, a), "compile");
    assert!(!must_ok(dot.is_match("a\nb", steps, a), "match"));
    assert!(must_ok(dot.is_match("aXb", steps, a), "match"));

    let dot_all = must_ok(Regex::compile("(?s)a.b", lim, a), "compile");
    assert!(must_ok(dot_all.is_match("a\nb", steps, a), "match"));

    let scoped = must_ok(Regex::compile("(?s:a.b)c.d", lim, a), "compile");
    assert!(must_ok(scoped.is_match("a\nbcXd", steps, a), "match"));
    assert!(!must_ok(scoped.is_match("a\nbc\nd", steps, a), "match"));
}

#[test]
fn escapes_and_character_classes() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    let steps = lim.most_steps;

    let re = must_ok(Regex::compile(r"\d+\s+\w+\t\n\r\\\.[\x41-\x43]", lim, a), "compile");
    assert!(must_ok(re.is_match("42   foo_9\t\n\r\\.B", steps, a), "match"));
    assert!(!must_ok(re.is_match("42   foo_9\t\n\r\\.D", steps, a), "match"));

    let neg = must_ok(Regex::compile(r"[^\d]+", lim, a), "compile");
    let m = must_some(must_ok(neg.find("123abc456", steps, a), "find"), "some");
    assert_eq!(m.as_str("123abc456"), "abc");

    // Shorthands `\D`, `\W`, `\S` both outside and inside `[...]`.
    let non_ws = must_ok(Regex::compile(r"\S+", lim, a), "compile");
    let all = must_ok(
        with alloc = a { scan_output(non_ws.find_all("  one\t\ntwo  three ", steps)) },
        "find_all",
    );
    let words = all.as_slice().iter().map(|m| m.as_str("  one\t\ntwo  three "));
    assert!(words.eq(["one", "two", "three"]));

    let class_with_shorthand = must_ok(Regex::compile(r"^[\d_]+$", lim, a), "compile");
    assert!(must_ok(class_with_shorthand.is_match("12_34", steps, a), "match"));
    assert!(!must_ok(class_with_shorthand.is_match("12a34", steps, a), "match"));

    // Leading `]` and edge `-` inside classes.
    let edge = must_ok(Regex::compile(r"^[]a-]+$", lim, a), "compile");
    assert!(must_ok(edge.is_match("]a-]", steps, a), "match"));
    assert!(!must_ok(edge.is_match("b", steps, a), "match"));

    let lead_dash = must_ok(Regex::compile(r"^[-z]+$", lim, a), "compile");
    assert!(must_ok(lead_dash.is_match("-z-", steps, a), "match"));

    // Negated class under `(?i)` must exclude both cases.
    let neg_ci = must_ok(Regex::compile(r"(?i)^[^a]+$", lim, a), "compile");
    assert!(!must_ok(neg_ci.is_match("bAb", steps, a), "match"));
    assert!(!must_ok(neg_ci.is_match("bab", steps, a), "match"));
    assert!(must_ok(neg_ci.is_match("bBb", steps, a), "match"));
}

#[test]
fn anchors_multiline_and_word_boundaries() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    let steps = lim.most_steps;

    let single = must_ok(Regex::compile(r"^bar$", lim, a), "compile");
    assert!(!must_ok(single.is_match("foo\nbar\nbaz", steps, a), "match"));
    assert!(must_ok(single.is_match("bar", steps, a), "match"));

    let multi = must_ok(Regex::compile(r"(?m)^bar$", lim, a), "compile");
    let m = must_some(must_ok(multi.find("foo\nbar\nbaz", steps, a), "find"), "some");
    assert_eq!(m, Match { start: 4, end: 7 });

    // `\A` and `\z` remain text-anchored even under `(?m)`.
    let text_anchored = must_ok(Regex::compile(r"(?m)\Abar\z", lim, a), "compile");
    assert!(!must_ok(text_anchored.is_match("foo\nbar\nbaz", steps, a), "match"));
    assert!(must_ok(text_anchored.is_match("bar", steps, a), "match"));

    // Word boundaries `\b` and non-word boundaries `\B`.
    let word = must_ok(Regex::compile(r"\bcat\b", lim, a), "compile");
    let text = "scatter cat category cat!";
    let matches = must_ok(with alloc = a { scan_output(word.find_all(text, steps)) }, "find_all");
    assert_eq!(matches.as_slice(), &[Match { start: 8, end: 11 }, Match { start: 21, end: 24 }]);

    let inner = must_ok(Regex::compile(r"\Bcat\B", lim, a), "compile");
    let m = must_some(must_ok(inner.find(text, steps, a), "find"), "some");
    assert_eq!(m, Match { start: 1, end: 4 });
}

#[test]
fn captures_alternation_and_non_capturing_groups() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    let steps = lim.most_steps;

    let re = must_ok(Regex::compile(r"(?:https?://)?([a-z0-9.-]+)(?::(\d+))?(/.*)?", lim, a), "compile");
    assert_eq!(re.capture_count(), 4);

    let text = "https://example.com:8080/api/v1";
    let caps = must_some(must_ok(re.captures(text, steps, a), "captures"), "some");
    assert_eq!(caps.len(), 4);
    assert_eq!(caps.group_str(text, 0), Some(text));
    assert_eq!(caps.group_str(text, 1), Some("example.com"));
    assert_eq!(caps.group_str(text, 2), Some("8080"));
    assert_eq!(caps.group_str(text, 3), Some("/api/v1"));

    let text2 = "example.org/home";
    let caps2 = must_some(must_ok(re.captures(text2, steps, a), "captures"), "some");
    assert_eq!(caps2.group_str(text2, 1), Some("example.org"));
    assert_eq!(caps2.get(2), None);
    assert_eq!(caps2.group_str(text2, 3), Some("/home"));

    // Leftmost-first alternation (`a|ab` matches `"a"` on `"ab"`).
    let alt = must_ok(Regex::compile("a|ab", lim, a), "compile");
    let m = must_some(must_ok(alt.find("ab", steps, a), "find"), "some");
    assert_eq!(m.as_str("ab"), "a");

    // Failed branch must not leak capture slots into winning branch.
    let branch = must_ok(Regex::compile("(a)|(b)", lim, a), "compile");
    let caps_b = must_some(must_ok(branch.captures("b", steps, a), "captures"), "some");
    assert_eq!(caps_b.get(1), None);
    assert_eq!(caps_b.group_str("b", 2), Some("b"));
}

#[test]
fn greedy_vs_lazy_and_counted_repetitions() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    let steps = lim.most_steps;

    let html = "<b>one</b> and <b>two</b>";
    let greedy = must_ok(Regex::compile("<b>.*</b>", lim, a), "compile");
    assert_eq!(must_some(must_ok(greedy.find(html, steps, a), "find"), "some").as_str(html), html);

    let lazy = must_ok(Regex::compile("<b>.*?</b>", lim, a), "compile");
    let found = must_ok(with alloc = a { scan_output(lazy.find_all(html, steps)) }, "find_all");
    assert_eq!(found.len(), 2);
    assert_eq!(found[0].as_str(html), "<b>one</b>");
    assert_eq!(found[1].as_str(html), "<b>two</b>");

    // `+?`, `??`, `{m}`, `{m,}`, `{m,n}`, `{m,n}?`, `{0}`.
    let plus_lazy = must_ok(Regex::compile("a+?", lim, a), "compile");
    assert_eq!(must_some(must_ok(plus_lazy.find("aaaa", steps, a), "find"), "some").as_str("aaaa"), "a");

    let q_lazy = must_ok(Regex::compile("a??b", lim, a), "compile");
    assert_eq!(must_some(must_ok(q_lazy.find("ab", steps, a), "find"), "some").as_str("ab"), "ab");

    let exact = must_ok(Regex::compile(r"^\d{3}-\d{2,4}$", lim, a), "compile");
    assert!(must_ok(exact.is_match("123-45", steps, a), "match"));
    assert!(must_ok(exact.is_match("123-4567", steps, a), "match"));
    assert!(!must_ok(exact.is_match("123-4", steps, a), "match"));
    assert!(!must_ok(exact.is_match("123-45678", steps, a), "match"));

    let at_least = must_ok(Regex::compile(r"^x{2,}$", lim, a), "compile");
    assert!(!must_ok(at_least.is_match("x", steps, a), "match"));
    assert!(must_ok(at_least.is_match("xx", steps, a), "match"));
    assert!(must_ok(at_least.is_match("xxxxx", steps, a), "match"));

    let range_lazy = must_ok(Regex::compile(r"a{1,4}?", lim, a), "compile");
    assert_eq!(must_some(must_ok(range_lazy.find("aaaa", steps, a), "find"), "some").as_str("aaaa"), "a");

    let range_greedy = must_ok(Regex::compile(r"a{1,4}", lim, a), "compile");
    assert_eq!(
        must_some(must_ok(range_greedy.find("aaaa", steps, a), "find"), "some").as_str("aaaa"),
        "aaaa"
    );

    let zero = must_ok(Regex::compile(r"^a{0}b$", lim, a), "compile");
    assert!(must_ok(zero.is_match("b", steps, a), "match"));
    assert!(!must_ok(zero.is_match("ab", steps, a), "match"));

    // Nullable nested loops terminate cleanly.
    let nullable = must_ok(Regex::compile(r"(a*)*b", lim, a), "compile");
    assert_eq!(must_some(must_ok(nullable.find("aaab", steps, a), "find"), "some").as_str("aaab"), "aaab");
    let empty_loop = must_ok(Regex::compile(r"(?:)*", lim, a), "compile");
    assert_eq!(must_ok(empty_loop.find("abc", steps, a), "find"), Some(Match { start: 0, end: 0 }));
    let empty_first = must_ok(Regex::compile(r"(|a)*", lim, a), "compile");
    let caps = must_some(must_ok(empty_first.captures("a", steps, a), "captures"), "some");
    assert_eq!(caps.group_str("a", 0), Some(""));
    assert_eq!(caps.group_str("a", 1), Some(""));
}

#[test]
fn inline_flag_groups_require_unique_flags_and_a_flag_after_minus() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    for pattern in ["(?ii)", "(?s-s:.)", "(?mm)", "(?i-)", "(?s-:.)"] {
        let err = must_err(Regex::compile(pattern, lim, a), "invalid flags");
        assert_eq!(err.kind, RegexErrorKind::InvalidFlag);
    }
    let re = must_ok(Regex::compile(r"^(?i-s:[a-c].)[a-c]$", lim, a), "compile");
    assert!(must_ok(re.is_match("Béa", lim.most_steps, a), "match"));
    assert!(!must_ok(re.is_match("BéA", lim.most_steps, a), "match"));
    assert!(!must_ok(re.is_match("B\na", lim.most_steps, a), "match"));
    for pattern in [r"[a-\w]", r"[\d-a]", r"[\d-\w]"] {
        let err = must_err(Regex::compile(pattern, lim, a), "shorthand range");
        assert_eq!(err.kind, RegexErrorKind::InvalidEscape);
    }
}

#[test]
fn inline_flags_replace_all_and_split() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    let steps = lim.most_steps;

    let ci = must_ok(Regex::compile(r"(?i)hello (?-i)World", lim, a), "compile");
    assert!(must_ok(ci.is_match("HeLLo World", steps, a), "match"));
    assert!(!must_ok(ci.is_match("HeLLo world", steps, a), "match"));

    // `replace_all` with literal and capture substitutions.
    let kv = must_ok(Regex::compile(r"(\w+)=(\d+)", lim, a), "compile");
    let swapped = must_ok(
        with alloc = a { scan_output(kv.replace_all("a=1, b=22", "$2:$1", steps)) },
        "replace_all",
    );
    assert_eq!(swapped.as_str(), "1:a, 22:b");

    let braced = must_ok(
        with alloc = a { scan_output(kv.replace_all("k=9", "${1}_val=$$${2}", steps)) },
        "replace_all",
    );
    assert_eq!(braced.as_str(), "k_val=$9");

    let ws = must_ok(Regex::compile(r"\s+", lim, a), "compile");
    let collapsed = must_ok(
        with alloc = a { scan_output(ws.replace_all("a   b\t\nc", " ", steps)) },
        "replace_all",
    );
    assert_eq!(collapsed.as_str(), "a b c");

    // `split`
    let sep = must_ok(Regex::compile(r"\s*,\s*", lim, a), "compile");
    let parts = must_ok(
        with alloc = a { scan_output(sep.split("alpha, beta ,gamma,", steps)) },
        "split",
    );
    assert_eq!(parts.as_slice(), &["alpha", "beta", "gamma", ""]);

    let empty_re = must_ok(Regex::compile("", lim, a), "compile");
    let chars_split = must_ok(with alloc = a { scan_output(empty_re.split("ab", steps)) }, "split");
    assert_eq!(chars_split.as_slice(), &["", "a", "b", ""]);
}

#[test]
fn catastrophic_backtracking_proof_linear_time() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::SHIPPED;

    // Classic pathological pattern: 25 `a?` followed by 25 `a`s (would take ~2^25 steps on a
    // backtracking engine). Thompson NFA / PikeVM solves it in strictly linear O(n * m) steps.
    let mut pat = test_text(a);
    with alloc = a {
        for _ in 0..25 {
            pat.push_str("a?");
        }
        for _ in 0..25 {
            pat.push('a');
        }
    };

    let re = must_ok(Regex::compile(pat.as_str(), lim, a), "compile pathological pattern");
    let input_25 = repeat_char('a', 25, a);
    let input_24 = repeat_char('a', 24, a);

    // Even a tight budget (50,000 steps << 2^25 = 33,554,432) easily suffices!
    let m = must_some(must_ok(re.find(input_25.as_str(), 50_000, a), "linear find"), "must match");
    assert_eq!(m, Match { start: 0, end: 25 });

    let none = must_ok(re.find(input_24.as_str(), 50_000, a), "linear non-match");
    assert_eq!(none, None);
}

#[test]
fn syntax_and_budget_errors() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;

    let err_unclosed = must_err(Regex::compile("(abc", lim, a), "unclosed group");
    assert_eq!(err_unclosed, RegexError { offset: 0, kind: RegexErrorKind::UnclosedGroup });
    assert_is_core_error(&err_unclosed);
    assert!(blaze_own::text::format(a, core::format_args!("{err_unclosed}")).as_str().contains("unclosed group"));

    let err_close = must_err(Regex::compile("ab)", lim, a), "unexpected close");
    assert_eq!(err_close, RegexError { offset: 2, kind: RegexErrorKind::UnexpectedCloseParen });

    let err_class = must_err(Regex::compile("a[bc", lim, a), "unclosed class");
    assert_eq!(err_class, RegexError { offset: 1, kind: RegexErrorKind::UnclosedClass });

    let err_range = must_err(Regex::compile("[z-a]", lim, a), "reversed range");
    assert_eq!(
        err_range,
        RegexError { offset: 1, kind: RegexErrorKind::InvalidClassRange { start: 'z', end: 'a' } }
    );

    let err_esc = must_err(Regex::compile(r"\q", lim, a), "invalid escape");
    assert_eq!(err_esc, RegexError { offset: 0, kind: RegexErrorKind::InvalidEscape });

    let err_hex = must_err(Regex::compile(r"\xZZ", lim, a), "invalid hex");
    assert_eq!(err_hex.kind, RegexErrorKind::InvalidEscape);

    let err_q1 = must_err(Regex::compile("*abc", lim, a), "leading quantifier");
    assert_eq!(err_q1, RegexError { offset: 0, kind: RegexErrorKind::InvalidQuantifier });

    let err_q2 = must_err(Regex::compile("a**", lim, a), "double quantifier");
    assert_eq!(err_q2, RegexError { offset: 2, kind: RegexErrorKind::InvalidQuantifier });

    let err_q3 = must_err(Regex::compile("a{5,2}", lim, a), "inverted repeat");
    assert_eq!(err_q3, RegexError { offset: 1, kind: RegexErrorKind::InvalidQuantifier });

    let err_flag = must_err(Regex::compile("(?q)a", lim, a), "unknown flag");
    assert_eq!(err_flag.kind, RegexErrorKind::InvalidFlag);

    let err_flag_q = must_err(Regex::compile("(?i)*", lim, a), "quantified flag");
    assert_eq!(err_flag_q.kind, RegexErrorKind::InvalidQuantifier);

    // Budget limits.
    let tiny_bytes = RegexLimits { most_pattern_bytes: 3, ..lim };
    assert!(matches!(
        Regex::compile("abcd", tiny_bytes, a),
        Err(RegexError { kind: RegexErrorKind::PatternTooLarge { bytes: 4, limit: 3 }, .. })
    ));

    let tiny_caps = RegexLimits { most_captures: 1, ..lim };
    assert!(matches!(
        Regex::compile("(a)(b)", tiny_caps, a),
        Err(RegexError { kind: RegexErrorKind::TooManyCaptures { limit: 1 }, .. })
    ));

    let tiny_rep = RegexLimits { most_repeat: 4, ..lim };
    assert!(matches!(
        Regex::compile("a{5}", tiny_rep, a),
        Err(RegexError { kind: RegexErrorKind::RepeatTooLarge { count: 5, limit: 4 }, .. })
    ));

    // A capture starts with a Save, but its body still consumes a character.
    assert!(Regex::compile("(a)*", RegexLimits { most_states: 7, ..lim }, a).is_ok());
    let tiny_states = RegexLimits { most_states: 8, ..lim };
    assert!(matches!(
        Regex::compile("abcdefghijkl", tiny_states, a),
        Err(RegexError { kind: RegexErrorKind::TooManyStates { limit: 8 }, .. })
    ));

    let re = must_ok(Regex::compile("a+b", lim, a), "compile");
    assert!(matches!(
        re.find("aaaaaaaaaab", 5, a),
        Err(RegexError { kind: RegexErrorKind::StepLimitExceeded { limit: 5, .. }, .. })
    ));
}

fn draw_from_pool<'a>(
    tape: &Tape,
    pool: &[&str],
    max_items: u64,
    a: Alloc<'a>,
) -> LinearGuard<String, impl FnOnce(String) + 'a> {
    let count = usize::try_from(tape.int_in(0..=max_items, "count")).unwrap_or(0);
    let pool_len = u64::try_from(pool.len()).unwrap_or(1);
    let mut out = test_text(a);
    for _ in 0..count {
        let idx = usize::try_from(tape.below(pool_len, "frag")).unwrap_or(0);
        if let Some(frag) = pool.get(idx) {
            with alloc = a { out.push_str(frag) };
        }
    }
    out
}

#[test]
fn property_hostile_patterns_never_panic() {
    let h = heap();
    const FRAGS: &[&str] = &[
        "a", "b", "0", ".", "^", "$", "|", "*", "+", "?", "*?", "+?", "??", "(", ")", "(?:",
        "(?i)", "(?s)", "(?m)", "(?-i)", "(?i:", "[", "]", "[^", "a-z", "z-a", "-", "{0}", "{2}",
        "{1,3}", "{3,1}", "{1,}", "{", "}", "\\", "\\d", "\\D", "\\w", "\\W", "\\s", "\\S", "\\b",
        "\\B", "\\A", "\\z", "\\x41", "\\x", "\\q", "\\.", "é", "\n",
    ];
    const TEXT_FRAGS: &[&str] = &["a", "b", "0", " ", "\n", "_", "A", "é", "!", "ab"];

    check(Config::cases(256), |tape| -> Result<(), Broke> {
        let a = h.alloc();
        let pat = draw_from_pool(tape, FRAGS, 12, a);
        let text = draw_from_pool(tape, TEXT_FRAGS, 16, a);
        let limits = RegexLimits {
            most_pattern_bytes: 256,
            most_states: 256,
            most_captures: 8,
            most_repeat: 8,
            most_steps: 2_000,
        };
        if let Ok(re) = Regex::compile(pat.as_str(), limits, a) {
            let text = text.as_str();
            let steps = limits.most_steps;
            let matched = re.is_match(text, steps, a);
            let found = re.find(text, steps, a);
            if let (Ok(matched), Ok(found)) = (&matched, &found) {
                if *matched != found.is_some() {
                    return Err(Broke::Oracle("is_match disagrees with find".into()));
                }
            }
            let all = with alloc = a { scan_output(re.find_all(text, steps)) };
            for err in [
                matched.err(),
                found.err(),
                re.captures(text, steps, a).err(),
                (with alloc = a { scan_output(re.replace_all(text, "$0-X", steps)) }).err(),
                (with alloc = a { scan_output(re.split(text, steps)) }).err(),
                all.as_ref().err().copied(),
            ].into_iter().flatten() {
                if !matches!(err.kind, RegexErrorKind::StepLimitExceeded { .. }) {
                    return Err(Broke::Oracle(
                        blaze_own::text::format(a, core::format_args!("search failed: {err}"))
                            .as_str()
                            .into(),
                    ));
                }
            }
            if let Ok(all) = all {
                verify_find_all_invariants(text, all.as_slice(), a)?;
            }
        }
        Ok(())
    });
}

fn verify_find_all_invariants<A: Allocator>(
    text: &str,
    matches: &[Match],
    alloc: A,
) -> Result<(), Broke> {
    let mut prev: Option<Match> = None;
    for &m in matches {
        if m.start > m.end || m.end > text.len() {
            return Err(Broke::Oracle(
                blaze_own::text::format(
                    alloc,
                    core::format_args!("out-of-bounds match {m:?} for len {}", text.len()),
                )
                .as_str()
                .into(),
            ));
        }
        if !text.is_char_boundary(m.start) || !text.is_char_boundary(m.end) {
            return Err(Broke::Oracle(
                blaze_own::text::format(alloc, core::format_args!("non-UTF8 boundary match {m:?}"))
                    .as_str()
                    .into(),
            ));
        }
        if let Some(p) = prev {
            if p.end > m.start {
                return Err(Broke::Oracle(
                    blaze_own::text::format(alloc, core::format_args!("overlapping matches {p:?} then {m:?}"))
                        .as_str()
                        .into(),
                ));
            }
            if m.start == p.start && m.end == p.end {
                return Err(Broke::Oracle(
                    blaze_own::text::format(alloc, core::format_args!("duplicate zero-progress match {m:?}"))
                        .as_str()
                        .into(),
                ));
            }
        }
        prev = Some(m);
    }
    Ok(())
}

/// The invariant: compiled literal patterns match substring search and split reconstructs the exact input.
#[test]
fn property_literals_match_substring_search_and_split_reconstructs() {
    let h = heap();
    const ALPHA: &[&str] = &["a", "b", "c", "1", "é", " "];

    check(Config::cases(256), |tape| -> Result<(), Broke> {
        let a = h.alloc();
        let needle = draw_from_pool(tape, ALPHA, 5, a);
        let haystack = draw_from_pool(tape, ALPHA, 20, a);
        let lim = RegexLimits::USUAL;
        let re = Regex::compile(needle.as_str(), lim, a)
            .map_err(|e| {
                Broke::Oracle(
                    blaze_own::text::format(a, core::format_args!("compile literal failed: {e}"))
                        .as_str()
                        .into(),
                )
            })?;

        let expected = haystack.as_str().find(needle.as_str()).map(|s| Match {
            start: s,
            end: s + needle.len(),
        });
        let got = re
            .find(haystack.as_str(), lim.most_steps, a)
            .map_err(|e| {
                Broke::Oracle(
                    blaze_own::text::format(a, core::format_args!("find failed: {e}")).as_str().into(),
                )
            })?;
        if got != expected {
            return Err(Broke::Oracle(
                blaze_own::text::format(
                    a,
                    core::format_args!(
                        "literal {:?} in {:?}: expected {expected:?}, got {got:?}",
                        needle.as_str(),
                        haystack.as_str()
                    ),
                )
                .as_str()
                .into(),
            ));
        }
        let is_m = re
            .is_match(haystack.as_str(), lim.most_steps, a)
            .map_err(|e| {
                Broke::Oracle(
                    blaze_own::text::format(a, core::format_args!("is_match failed: {e}")).as_str().into(),
                )
            })?;
        if is_m != expected.is_some() {
            return Err(Broke::Oracle(
                blaze_own::text::format(a, core::format_args!("is_match disagreed with find"))
                    .as_str()
                    .into(),
            ));
        }

        let all = (with alloc = a { scan_output(re.find_all(haystack.as_str(), lim.most_steps)) })
            .map_err(|e| {
                Broke::Oracle(
                    blaze_own::text::format(a, core::format_args!("find_all failed: {e}")).as_str().into(),
                )
            })?;
        verify_find_all_invariants(haystack.as_str(), all.as_slice(), a)?;

        let parts = (with alloc = a { scan_output(re.split(haystack.as_str(), lim.most_steps)) })
            .map_err(|e| {
                Broke::Oracle(
                    blaze_own::text::format(a, core::format_args!("split failed: {e}")).as_str().into(),
                )
            })?;
        if parts.len() != all.len() + 1 {
            return Err(Broke::Oracle(
                blaze_own::text::format(
                    a,
                    core::format_args!("split len {} != matches len + 1 ({})", parts.len(), all.len() + 1),
                )
                .as_str()
                .into(),
            ));
        }
        let mut rebuilt = test_text(a);
        with alloc = a {
            for (i, part) in parts.as_slice().iter().enumerate() {
                rebuilt.push_str(part);
                if let Some(m) = all.get(i) {
                    rebuilt.push_str(m.as_str(haystack.as_str()));
                }
            }
        };
        if rebuilt.as_str() != haystack.as_str() {
            return Err(Broke::Oracle(
                blaze_own::text::format(a, core::format_args!("split + matches did not reconstruct haystack"))
                    .as_str()
                    .into(),
            ));
        }
        Ok(())
    });
}

#[test]
fn the_oracle_catches_inverted_greediness() {
    let h = heap();
    control(
        Config::cases(128),
        RegexPlant::None,
        RegexPlant::InvertGreediness,
        "",
        |tape, plant| {
            let a = h.alloc();
            let count = usize::try_from(tape.int_in(2..=12, "len")).unwrap_or(2);
            let text = repeat_char('a', count, a);
            let lim = RegexLimits::USUAL;

            let greedy = Regex::compile_planted("a+", lim, a, plant)
                .map_err(|e| {
                    Broke::Oracle(
                        blaze_own::text::format(a, core::format_args!("compile greedy: {e}"))
                            .as_str()
                            .into(),
                    )
                })?;
            let m_greedy = greedy
                .find(text.as_str(), lim.most_steps, a)
                .map_err(|e| {
                    Broke::Oracle(
                        blaze_own::text::format(a, core::format_args!("find greedy: {e}")).as_str().into(),
                    )
                })?;
            if m_greedy != Some(Match { start: 0, end: count }) {
                return Err(Broke::Oracle(
                    blaze_own::text::format(
                        a,
                        core::format_args!("greedy a+ on len {count} returned {m_greedy:?}"),
                    )
                    .as_str()
                    .into(),
                ));
            }

            let lazy = Regex::compile_planted("a+?", lim, a, plant)
                .map_err(|e| {
                    Broke::Oracle(
                        blaze_own::text::format(a, core::format_args!("compile lazy: {e}")).as_str().into(),
                    )
                })?;
            let m_lazy = lazy
                .find(text.as_str(), lim.most_steps, a)
                .map_err(|e| {
                    Broke::Oracle(
                        blaze_own::text::format(a, core::format_args!("find lazy: {e}")).as_str().into(),
                    )
                })?;
            if m_lazy != Some(Match { start: 0, end: 1 }) {
                return Err(Broke::Oracle(
                    blaze_own::text::format(
                        a,
                        core::format_args!("lazy a+? on len {count} returned {m_lazy:?}"),
                    )
                    .as_str()
                    .into(),
                ));
            }
            Ok(())
        },
    );
}

#[test]
fn the_oracle_catches_ignored_case_flag() {
    let h = heap();
    control(
        Config::cases(128),
        RegexPlant::None,
        RegexPlant::IgnoreCaseFlag,
        "",
        |tape, plant| {
            let a = h.alloc();
            const LETTERS: &[&str] = &["a", "b", "c", "x", "z"];
            let base = draw_from_pool(tape, LETTERS, 6, a);
            if base.is_empty() {
                return Ok(());
            }
            let mut upper = test_text(a);
            for ch in base.as_str().chars() {
                with alloc = a { upper.push(ch.to_ascii_uppercase()) };
            }
            let pat = blaze_own::text::format(a, core::format_args!("(?i)^{}$", base.as_str()));
            let lim = RegexLimits::USUAL;
            let re = Regex::compile_planted(pat.as_str(), lim, a, plant)
                .map_err(|e| {
                    Broke::Oracle(
                        blaze_own::text::format(a, core::format_args!("compile: {e}")).as_str().into(),
                    )
                })?;
            let matched = re
                .is_match(upper.as_str(), lim.most_steps, a)
                .map_err(|e| {
                    Broke::Oracle(
                        blaze_own::text::format(a, core::format_args!("is_match: {e}")).as_str().into(),
                    )
                })?;
            if !matched {
                return Err(Broke::Oracle(
                    blaze_own::text::format(
                        a,
                        core::format_args!("(?i) pattern {:?} missed {:?}", pat.as_str(), upper.as_str()),
                    )
                    .as_str()
                    .into(),
                ));
            }
            Ok(())
        },
    );
}

#[test]
fn named_captures_full_match_and_non_regular_rejections() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    let steps = lim.most_steps;

    let re = must_ok(
        Regex::compile_with_options(
            r"/v(?<ver>[0-9]+)/(?<rest>.*)",
            lim,
            super::ParseOptions::DOT_ALL,
            a,
        ),
        "compile named captures",
    );
    assert_eq!(re.named_captures().len(), 2);
    assert_eq!(re.capture_index("ver"), Some(1));
    assert_eq!(re.capture_index("rest"), Some(2));
    assert_eq!(re.capture_index("missing"), None);

    let caps = must_some(must_ok(re.captures_full("/v2/users/42", steps, a), "captures_full"), "matched");
    assert_eq!(caps.group_str("/v2/users/42", 1), Some("2"));
    assert_eq!(caps.group_str("/v2/users/42", 2), Some("users/42"));

    assert!(!must_ok(re.is_full_match("prefix/v2/users/42", steps, a), "is_full_match"));

    // Reject non-regular backreferences and lookaround cleanly.
    let backref = must_err(Regex::compile(r"(a)\1", lim, a), "backref must fail");
    assert_eq!(backref.kind, RegexErrorKind::BackreferenceNotRegular);

    for pat in ["(?=a)", "(?!a)", "(?<=a)", "(?<!a)"] {
        let err = must_err(Regex::compile(pat, lim, a), "lookaround must fail");
        assert_eq!(err.kind, RegexErrorKind::LookaroundNotRegular, "pat={pat}");
    }

    let dup = must_err(Regex::compile(r"(?<x>a)(?<x>b)", lim, a), "duplicate capture name");
    assert_eq!(dup.kind, RegexErrorKind::DuplicateCaptureName);

    let bad = must_err(Regex::compile(r"(?<1bad>a)", lim, a), "invalid capture name");
    assert_eq!(bad.kind, RegexErrorKind::InvalidCaptureName);
}

#[test]
fn nested_alternations_observe_group_depth_before_expansion() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits::USUAL;
    let mut pat = test_text(a);
    with alloc = a {
        for _ in 0..crate::MAX_GROUP_DEPTH {
            pat.push_str("(?:a|");
        }
        pat.push_str("[[(]");
        for _ in 0..crate::MAX_GROUP_DEPTH {
            pat.push(')');
        }
    };
    let re = must_ok(Regex::compile(pat.as_str(), lim, a), "depth boundary");
    assert!(must_ok(re.is_full_match("(", lim.most_steps, a), "literal in class"));
    let mut outer = test_text(a);
    with alloc = a {
        outer.push_str("(?i:");
        outer.push_str(pat.as_str());
        outer.push(')');
    };
    let err = must_err(Regex::compile(outer.as_str(), lim, a), "one level too deep");
    assert_eq!(err.offset, 4 + 5 * (crate::MAX_GROUP_DEPTH - 1));
    assert_eq!(err.kind, RegexErrorKind::NestingTooDeep { limit: crate::MAX_GROUP_DEPTH });
}

#[test]
fn permissive_limits_still_bound_compilation_and_capture_storage() {
    let h = heap();
    let a = h.alloc();
    let lim = RegexLimits {
        most_pattern_bytes: usize::MAX,
        most_states: usize::MAX,
        most_repeat: usize::MAX,
        ..RegexLimits::USUAL
    };
    let class = repeat_char('[', crate::MAX_PATTERN_BYTES + 1, a);
    let err = must_err(Regex::compile(class.as_str(), lim, a), "pattern byte ceiling");
    assert_eq!(err.kind, RegexErrorKind::PatternTooLarge {
        bytes: class.len(),
        limit: crate::MAX_PATTERN_BYTES,
    });
    for pat in ["a{1,1000000000}", "(?:){0,1000000000}", "(?:a{1000}){1000}"] {
        let err = must_err(Regex::compile(pat, lim, a), "reject before expanding repeats");
        assert_eq!(err.kind, RegexErrorKind::TooManyStates { limit: crate::MAX_STATES });
    }
    let err = must_err(Regex::compile("a{0,4294967296}", lim, a), "AST repeat width");
    assert!(matches!(
        err.kind,
        RegexErrorKind::RepeatTooLarge { limit, .. }
            if limit == usize::try_from(u32::MAX).unwrap_or(usize::MAX)
    ));
    // The eight discarded captures still have slots alongside group zero.
    let err = must_err(
        Regex::compile("(?:()()()()()()()()){0}a{240000}", lim, a),
        "capture slots times states",
    );
    assert_eq!(err.kind, RegexErrorKind::TooManyStates { limit: crate::MAX_THREAD_SLOTS / 18 });
    assert!(matches!(
        Regex::compile("a{1,1000000000}", RegexLimits::USUAL, a),
        Err(RegexError { kind: RegexErrorKind::RepeatTooLarge { .. }, .. })
    ));
}

#[test]
fn ambiguous_repetitions_share_the_pikevm_step_budget() {
    let h = heap();
    let a = h.alloc();
    let text = repeat_char('a', 1024, a);
    for pat in ["(a+)+b", "(a|aa)+b"] {
        let re = must_ok(Regex::compile(pat, RegexLimits::USUAL, a), "regular repetition");
        let steps = 8 * (text.len() + 1) * re.state_count();
        assert!(!must_ok(re.is_match(text.as_str(), steps, a), "linear failure"));
        let err = must_err(re.is_match(text.as_str(), 32, a), "budget exhausted");
        assert_eq!(err.kind, RegexErrorKind::StepLimitExceeded { steps: 32, limit: 32 });
    }
}

#[test]
fn compile_work_tracks_emitted_states() {
    let h = heap();
    let a = h.alloc();
    let limits = RegexLimits { most_repeat: 1_000_000, most_states: 4, ..RegexLimits::USUAL };
    for pattern in [
        "(?:(?:){1000000}){1000000}",
        "(?:){999999,1000000}",
        "(?:){1000000,}",
        "(?:(?:a{1000000}){1000000}){0}",
    ] {
        let re = must_ok(Regex::compile(pattern, limits, a), "empty body");
        assert!(must_ok(re.is_full_match("", 100, a), "empty"));
    }
    let re = must_ok(Regex::compile("(?:a{0}b{1}){1}", limits, a), "identity repeats");
    assert_eq!(re.state_count(), 4);
    assert!(must_ok(re.is_full_match("b", 100, a), "literal"));
    for pattern in [
        "(?:a{1000000}){1000000}",
        // 10^24 states saturate even on 64-bit targets, overflowing the final slot addition.
        "(?:(?:(?:a{1000000}){1000000}){1000000}){1000000}",
    ] {
        assert!(matches!(
            Regex::compile(pattern, limits, a),
            Err(RegexError { kind: RegexErrorKind::TooManyStates { limit: 4 }, .. })
        ));
    }
}

#[test]
fn repeated_search_reuses_failed_suffixes_without_losing_winners() {
    let h = heap();
    let a = h.alloc();
    let text = repeat_char('a', 2048, a);
    let re = must_ok(Regex::compile("a*b|(a)", RegexLimits::USUAL, a), "compile");
    let steps = 100_000;
    assert_eq!(
        must_ok(with alloc = a { scan_output(re.find_all(text.as_str(), steps)) }, "all").len(),
        2048,
    );
    assert_eq!(
        must_ok(with alloc = a { scan_output(re.split(text.as_str(), steps)) }, "split").len(),
        2049,
    );
    let out = must_ok(
        with alloc = a { scan_output(re.replace_all(text.as_str(), "$1", steps)) },
        "replace",
    );
    assert_eq!(out.as_str(), text.as_str());
    let out = must_ok(
        with alloc = a { scan_output(re.replace_all("aaaabaaabaaa", "<$1>", steps)) },
        "later winners",
    );
    assert_eq!(out.as_str(), "<><><a><a><a>");
    let re = must_ok(Regex::compile("(?:ab)*z|.", RegexLimits::USUAL, a), "periodic");
    assert_eq!(
        must_ok(with alloc = a { scan_output(re.find_all("ababababab", steps)) }, "all").len(),
        10,
    );
}

#[test]
fn irregular_failed_suffixes_report_effective_scan_limit() {
    let h = heap();
    let a = h.alloc();
    let re = must_ok(Regex::compile(".*z|.", RegexLimits::USUAL, a), "compile");
    // Alternating UTF-8 widths prevent the failed offsets from forming one run.
    let mut text = test_text(a);
    for _ in 0..512 {
        with alloc = a { text.push_str("aé") };
    }
    let text = text.as_str();
    let limit = 32 * (text.len() + 1) * re.state_count();
    let expected = RegexErrorKind::StepLimitExceeded { steps: limit, limit };
    assert_eq!(
        must_err(with alloc = a { scan_output(re.find_all(text, usize::MAX)) }, "scan ceiling").kind,
        expected,
    );
    assert_eq!(
        must_err(with alloc = a { scan_output(re.split(text, usize::MAX)) }, "scan ceiling").kind,
        expected,
    );
    let err = must_err(
        with alloc = a { scan_output(re.replace_all(text, "x", usize::MAX)) },
        "scan ceiling",
    );
    assert_eq!(err.kind, expected);
    let err = must_err(with alloc = a { scan_output(re.find_all(text, 7)) }, "caller budget");
    assert_eq!(err.kind, RegexErrorKind::StepLimitExceeded { steps: 7, limit: 7 });
}
