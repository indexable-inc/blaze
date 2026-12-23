use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::{Severity, Value, analyze};

type TestResult = Result<(), Box<dyn std::error::Error>>;

#[track_caller]
fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: expected an error, got {value:?}"),
    }
}

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        let builder = {
            use std::os::unix::fs::DirBuilderExt;
            let mut builder = builder;
            builder.mode(0o700);
            builder
        };
        let base = std::env::temp_dir().canonicalize()?;
        for _ in 0..64 {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("astlog-core-test-{}-{id}", std::process::id()));
            match builder.create(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e),
            }
        }
        Err(std::io::ErrorKind::AlreadyExists.into())
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if let Err(error) = std::fs::remove_dir_all(&self.path) {
            // The directory may already be gone. Never panic twice during unwinding.
            assert!(
                error.kind() == std::io::ErrorKind::NotFound || std::thread::panicking(),
                "failed to remove {}: {error}",
                self.path.display()
            );
        }
    }
}

const UNWRAP_METHOD: &str = "unwrap()";

fn rust_sample() -> String {
    format!("
fn fallible() -> Result<u32, String> {{
    let n = compute().{UNWRAP_METHOD};
    Ok(n + 1)
}}

fn infallible() -> u32 {{
    compute().{UNWRAP_METHOD}
}}

fn compute() -> Result<u32, String> {{
    Ok(41)
}}
")
}

const UNWRAP_RULES: &str = r#"
; calls to the unwrap method
(rule (unwrap-call call e)
  (match rust "
    (call_expression
      function: (field_expression value: (_) @e field: (field_identifier) @m)
      arguments: (arguments)) @call")
  (text m "unwrap"))

; functions whose return type is Result<...>
(rule (result-fn f)
  (match rust "
    (function_item return_type: (generic_type type: (type_identifier) @r)) @f")
  (text r "Result"))

; the join: an unwrap call lexically inside a Result-returning function
(rule (fixable call e)
  (unwrap-call call e)
  (result-fn f)
  (ancestor f call))

(rewrite unwrap-to-try (fixable call e)
  (replace call "{e}?"))
"#;

fn write_sample(dir: &TempDir, name: &str, content: &str) -> TestResult {
    std::fs::write(dir.path().join(name), content)?;
    Ok(())
}

fn only_node_text(
    name: &str,
    source: &str,
    rules: &str,
    relation: &str,
) -> Result<String, Box<dyn std::error::Error>> {
    let dir = TempDir::new()?;
    write_sample(&dir, name, source)?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    let rows = analysis.database.relations[relation].rows();
    assert_eq!(rows.len(), 1, "{relation} should contain exactly one row");
    let Value::Node(node) = &rows[0][0] else {
        return Err(format!("{relation} column 0 should be a node").into());
    };
    Ok(analysis.corpus.node_text(*node).to_owned())
}

#[test]
fn unwrap_join_finds_only_result_functions() -> TestResult {
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", &rust_sample())?;
    let analysis = analyze(UNWRAP_RULES, &[dir.path().to_path_buf()])?;

    let unwrap_calls = &analysis.database.relations["unwrap-call"];
    assert_eq!(unwrap_calls.rows().len(), 2, "both unwrap sites match");

    let fixable = &analysis.database.relations["fixable"];
    assert_eq!(fixable.rows().len(), 1, "only the Result-returning fn joins");
    let Value::Node(call) = &fixable.rows()[0][0] else {
        return Err("fixable column 0 should be a node".into());
    };
    assert_eq!(analysis.corpus.node_text(*call), format!("compute().{UNWRAP_METHOD}"));
    Ok(())
}

#[test]
fn rewrite_splices_template() -> TestResult {
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", &rust_sample())?;
    let analysis = analyze(UNWRAP_RULES, &[dir.path().to_path_buf()])?;

    assert_eq!(analysis.edits.len(), 1);
    let rewritten = analysis.rewritten();
    assert_eq!(rewritten.len(), 1);
    assert!(rewritten[0].content.contains("let n = compute()?;"));
    assert!(
        rewritten[0].content.contains(&format!("compute().{UNWRAP_METHOD}")),
        "the infallible fn keeps its unwrap"
    );
    let diff = analysis.diff();
    assert!(diff.contains(&format!("-    let n = compute().{UNWRAP_METHOD};")));
    assert!(diff.contains("+    let n = compute()?;"));
    Ok(())
}

#[test]
fn rewrite_rejects_invalid_target_spans_before_insertions() -> TestResult {
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", "é")?;
    let mut corpus = crate::Corpus::load(&[dir.path().join("sample.rs")])?;
    let template = astlog_engine::Template { line: 3, segments: Vec::new() };
    let plan = astlog_engine::Planned {
        rule: "mark",
        line: 3,
        action: astlog_engine::PlannedAction::Text {
            kind: astlog_engine::TextKind::InsertBefore,
            node: crate::NodeRef { file: 0, node: 0 },
            text: "prefix".to_owned(),
            template: &template,
            binding: astlog_engine::Binding::new_in(std::alloc::Global),
        },
    };
    let plans = [plan];
    for (start, end) in [(0, 1), (2, 0), (0, usize::MAX)] {
        let root = &mut corpus.files[0].nodes[0];
        root.start = start;
        root.end = end;
        assert!(matches!(
            crate::rewrite::collect(&corpus, &plans, 6),
            Err(crate::Error::Internal { what }) if what.contains("rules:3") && what.contains("mark")
        ));
    }
    Ok(())
}

#[test]
fn rewrite_budget_charges_only_distinct_edits() -> TestResult {
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", "fn f() {}")?;
    let rules = r#"(rewrite mark (match rust "(identifier) @x")
        (insert-before x "abc") (insert-before x "abc") (insert-after x "d"))"#;
    let program = crate::Program::parse(rules)?;
    let corpus = crate::Corpus::load(&[dir.path().join("sample.rs")])?;
    let facts = crate::eval::TreeFacts::new(&program, &corpus)?;
    let (_, plans) = astlog_engine::run(&program, &facts)?;
    assert_eq!(crate::rewrite::collect(&corpus, &plans, 4)?.len(), 2);
    assert!(matches!(
        crate::rewrite::collect(&corpus, &plans, 3),
        Err(crate::Error::Limit { line: 1, resource: "rewrite replacement bytes", cap: 3 })
    ));
    Ok(())
}

#[test]
fn overlapping_rewrites_report_both_ranges() -> TestResult {
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", "fn f() {}")?;
    let rules = r#"(rewrite conflicting (match rust "(identifier) @x")
        (replace x "first") (replace x "second"))"#;
    assert!(matches!(
        analyze(rules, &[dir.path().join("sample.rs")]),
        Err(crate::Error::Source {
            source: crate::SourceError::OverlappingEdits {
                first_start: 3, first_end: 4, second_start: 3, second_end: 4, ..
            }
        })
    ));
    Ok(())
}

#[test]
fn insertions_at_one_offset_keep_rule_then_action_order_whatever_their_text() -> TestResult {
    let inserted = |first: &str, second: &str, third: &str| -> Result<String, Box<dyn std::error::Error>> {
        let rules = format!(
            "(rule (item f) (match rust \"(function_item) @f\"))
             (rewrite first (item f) (insert-before f \"// {first}\\n\") (insert-before f \"// {second}\\n\"))
             (rewrite then (item f) (insert-before f \"// {third}\\n\"))"
        );
        let dir = TempDir::new()?;
        write_sample(&dir, "sample.rs", "fn x() {}\n")?;
        let analysis = analyze(&rules, &[dir.path().to_path_buf()])?;
        let [rewritten]: [crate::FileRewrite; 1] = analysis
            .rewritten()
            .try_into()
            .map_err(|files: Vec<_>| format!("expected one rewritten file, got {}", files.len()))?;
        Ok(rewritten.content)
    };
    assert_eq!(inserted("b", "a", "0")?, "// b\n// a\n// 0\nfn x() {}\n");
    assert_eq!(inserted("a", "b", "0")?, "// a\n// b\n// 0\nfn x() {}\n", "swapped text, same order");
    assert_eq!(inserted("y", "z", "a")?, "// y\n// z\n// a\nfn x() {}\n", "the later rule's last");
    Ok(())
}

#[test]
fn value_join_on_same_text() -> TestResult {
    let source = r#"
fn main() {
    let secret = std::env::var("KEY");
    let safe = "literal";
    run(secret);
    run(safe);
    run(other);
}
"#;
    // join let-bound names against call arguments on identifier text
    let rules = r#"
(rule (env-bound v)
  (match rust "
    (let_declaration
      pattern: (identifier) @v
      value: (call_expression function: (scoped_identifier name: (identifier) @f)))")
  (text f "var"))

(rule (call-arg call v)
  (match rust "(call_expression arguments: (arguments (identifier) @v)) @call"))

(rule (tainted-call call)
  (call-arg call v)
  (env-bound w)
  (same-text v w))
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", source)?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;

    let tainted = &analysis.database.relations["tainted-call"];
    assert_eq!(tainted.rows().len(), 1, "only run(secret) joins");
    let Value::Node(call) = &tainted.rows()[0][0] else {
        return Err("tainted-call column 0 should be a node".into());
    };
    assert_eq!(analysis.corpus.node_text(*call), "run(secret)");
    Ok(())
}

#[test]
fn recursive_rules_reach_fixpoint() -> TestResult {
    let source = "fn main() { if true { loop { break; } } }\n";
    // `up` is recursive: parent plus transitive step. It must agree with the
    // ancestor builtin once both are restricted to the same endpoints.
    let rules = r#"
(rule (brk b) (match rust "(break_expression) @b"))
(rule (fun f) (match rust "(function_item) @f"))

(rule (up x y) (brk y) (parent x y))
(rule (up x z) (up y z) (parent x y))

(rule (reaches f b) (fun f) (brk b) (up f b))
(rule (reaches-builtin f b) (fun f) (brk b) (ancestor f b))
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", source)?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;

    let recursive = &analysis.database.relations["reaches"];
    let builtin = &analysis.database.relations["reaches-builtin"];
    assert_eq!(recursive.rows().len(), 1);
    assert_eq!(recursive.rows(), builtin.rows());
    Ok(())
}

#[test]
fn predicates_are_rejected_with_guidance() {
    let rules = r#"
(rule (m x)
  (match rust "((identifier) @x (#eq? @x \"foo\"))"))
"#;
    let result = analyze(rules, &[]);
    let Err(error) = result else {
        panic!("predicate query must be rejected");
    };
    let message = error.to_string();
    assert!(message.contains("predicates"), "got: {message}");
}

#[test]
fn unknown_relation_is_a_load_error() {
    let rules = "(rule (a x) (no-such-rel x))";
    let Err(error) = analyze(rules, &[]) else {
        panic!("unknown relation must be rejected");
    };
    assert!(error.to_string().contains("no-such-rel"));
}

#[test]
fn query_comments_are_not_predicates() -> TestResult {
    // A `;` comment may contain `#` (and `@`): tree-sitter accepts it, so the
    // predicate scan and the capture scan must skip comments rather than
    // reject the rule or invent a capture name.
    let rules = "
(rule (brk b)
  (match rust \"
    ; matches #break statements, reported as @b
    (break_expression) @b\"))
";
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", "fn main() { loop { break; } }\n")?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    assert_eq!(analysis.database.relations["brk"].rows().len(), 1);
    Ok(())
}

#[test]
fn builtin_arity_gets_the_builtin_message() {
    let rules = "(rule (a x) (text x))";
    let Err(error) = analyze(rules, &[]) else {
        panic!("wrong-arity builtin must be rejected");
    };
    let message = error.to_string();
    assert!(message.contains("builtin `text` takes 2 arguments, got 1"), "got: {message}");
}

#[test]
fn text_match_filters_by_regex() -> TestResult {
    let source = "fn main() { run(fetch_url); run(parse); run(fetch_git); }\n";
    let rules = r#"
(rule (fetchy x)
  (match rust "(call_expression arguments: (arguments (identifier) @x))")
  (text-match x "^fetch_"))
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", source)?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    let fetchy = &analysis.database.relations["fetchy"];
    assert_eq!(fetchy.rows().len(), 2, "fetch_url and fetch_git match");
    Ok(())
}

#[test]
fn text_match_rejects_invalid_regex() -> TestResult {
    let rules = r#"
(rule (m x)
  (match rust "(identifier) @x")
  (text-match x "(unclosed"))
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", "fn main() {}\n")?;
    let Err(error) = analyze(rules, &[dir.path().to_path_buf()]) else {
        return Err("invalid regex must be rejected".into());
    };
    let message = error.to_string();
    assert!(message.contains("invalid regex"), "got: {message}");
    assert!(message.contains("rules:4"), "got: {message}");
    Ok(())
}

#[test]
fn text_match_pattern_must_be_a_literal() {
    let rules = r#"
(rule (m x p)
  (match rust "(identifier) @x (identifier) @p")
  (text-match x p))
"#;
    let Err(error) = analyze(rules, &[]) else {
        panic!("variable text-match pattern must be rejected");
    };
    let message = error.to_string();
    assert!(message.contains("string literal"), "got: {message}");
}

#[test]
fn node_query_predicates_select_expected_source() -> TestResult {
    let cases = [
        (
            "sample.rs",
            "
fn clean() { safe(); }
fn dirty() { danger(); }
",
            r#"
(rule (danger-free f)
  (match rust "(function_item) @f")
  (no-descendant f "identifier" "danger"))
"#,
            "danger-free",
            "clean",
        ),
        (
            "sample.rs",
            "
#[inline]
fn documented() {}

/// a doc
#[inline]
fn with_doc() {}

#[inline]
// an explanatory comment
fn with_comment() {}

fn undocumented() {}
",
            r#"
(rule (a-def c) (match rust "(function_item) @c"))
(rule (inline-attached c) (a-def c) (attached-sibling c "identifier" "inline"))
(rule (not-inline c) (a-def c) (not (inline-attached c)))
"#,
            "not-inline",
            "undocumented",
        ),
        (
            "sample.rs",
            "
fn keep(x: u32) -> u32 { x }
fn drop(y: u32) -> u32 { y }
const KEPT: u32 = keep(1);
",
            r#"
(rule (def-name d n)
  (match rust "(function_item name: (identifier) @n) @d"))
(rule (called n)
  (match rust "(call_expression function: (identifier) @f)")
  (text f n))
(rule (uncalled d)
  (def-name d n)
  (text n t)
  (not (called t)))
"#,
            "uncalled",
            "drop",
        ),
    ];

    for (name, source, rules, relation, expected) in cases {
        let actual = only_node_text(name, source, rules, relation)?;
        assert!(
            actual.contains(expected),
            "{relation} should select source containing {expected:?}, got {actual:?}"
        );
    }
    Ok(())
}

#[test]
fn unsafe_negation_forms_are_rejected() {
    let cases = [
        (
            "unbound rule variable",
            r#"(rule (thing x) (match rust "(identifier) @x"))
(rule (bad x) (match rust "(identifier) @x") (not (thing y)))"#,
        ),
        (
            "binding after negation",
            r#"(rule (named n) (match rust "(identifier) @n"))
(rule (other t) (match rust "(identifier) @x") (text x t))
(rule (bad n) (named n) (not (other t)) (text n t))"#,
        ),
        (
            "unbound rewrite variable",
            r#"(rule (thing x) (match rust "(identifier) @x"))
(rewrite r (match rust "(identifier) @x") (not (thing y)) (replace x "z"))"#,
        ),
    ];
    for (name, rules) in cases {
        let error = must_err(analyze(rules, &[]), name);
        assert!(
            error.to_string().contains("only inside"),
            "{name}: expected unsafe-negation error, got {error}"
        );
    }
}

#[test]
fn analysis_preserves_parser_and_mutual_negation_errors() {
    assert!(matches!(
        analyze("\n)", &[]),
        Err(crate::Error::Dsl { line: 2, .. })
    ));
    let rules = r#"(rule (p x) (match rust "(identifier) @x") (not (q x)))
                   (rule (q x) (p x))"#;
    assert!(matches!(
        analyze(rules, &[]),
        Err(crate::Error::UnstratifiableProgram { cycle, .. })
            if cycle.contains('p') && cycle.contains('q')
    ));
}

#[test]
fn negation_through_recursion_is_rejected() {
    let rules = r#"
(rule (p x) (match rust "(identifier) @x"))
(rule (p x) (match rust "(identifier) @x") (not (p x)))
"#;
    let Err(error) = analyze(rules, &[]) else {
        panic!("negation through recursion must be rejected");
    };
    let message = error.to_string();
    assert!(
        message.contains("stratif") || message.contains("recursion"),
        "expected unstratifiable error, got: {message}"
    );
}

/// One rule flagging every `unwrap` receiver, lint-declared as an error
/// with a `{e}` splice.
const LINT_RULES: &str = r#"
(rule (unwrap-call call e)
  (match rust "
    (call_expression
      function: (field_expression value: (_) @e field: (field_identifier) @m)
      arguments: (arguments)) @call")
  (text m "unwrap"))

(lint unwrap-call error "do not unwrap `{e}`")
"#;

#[test]
fn lint_unknown_relation_is_a_load_error() {
    let rules = r#"(lint no-such-rel error "boom")"#;
    let Err(error) = analyze(rules, &[]) else {
        panic!("lint on an unknown relation must be rejected");
    };
    let message = error.to_string();
    assert!(message.contains("no-such-rel"), "got: {message}");
    assert!(message.contains("rules:1"), "got: {message}");
}

#[test]
fn lint_bad_severity_is_a_typed_error() {
    let rules = r#"
(rule (brk b) (match rust "(break_expression) @b"))
(lint brk fatal "no breaks")
"#;
    let Err(error) = analyze(rules, &[]) else {
        panic!("bad lint severity must be rejected");
    };
    let crate::Error::LintSeverity { got, line } = error else {
        panic!("expected LintSeverity, got: {error}");
    };
    assert_eq!(got, "fatal");
    assert_eq!(line, 3);
}

#[test]
fn lint_template_var_must_be_a_head_variable() {
    let rules = r#"
(rule (brk b) (match rust "(break_expression) @b"))
(lint brk error "break at {other}")
"#;
    let Err(error) = analyze(rules, &[]) else {
        panic!("lint message variable outside the head must be rejected");
    };
    let crate::Error::LintVar { relation, var, .. } = error else {
        panic!("expected LintVar, got: {error}");
    };
    assert_eq!(relation, "brk");
    assert_eq!(var, "other");
}

#[test]
fn scan_emits_located_findings_with_spliced_message() -> TestResult {
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", &rust_sample())?;
    let analysis = analyze(LINT_RULES, &[dir.path().to_path_buf()])?;
    let findings = analysis.findings()?;
    assert_eq!(findings.len(), 2, "both unwrap sites become findings");
    let first = &findings[0];
    assert_eq!(first.rule, "unwrap-call");
    assert_eq!(first.severity, Severity::Error);
    assert_eq!(first.message, "do not unwrap `compute()`");
    assert_eq!(first.text, format!("compute().{UNWRAP_METHOD}"));
    assert_eq!((first.line, first.column), (3, 13));
    assert!(first.end_line == 3 && first.end_column > first.column);
    assert!(
        findings
            .windows(2)
            .all(|pair| { (&pair[0].file, pair[0].line) <= (&pair[1].file, pair[1].line) }),
        "findings are sorted by position"
    );
    Ok(())
}

#[test]
fn scan_requires_a_node_column() -> TestResult {
    // The lint relation's only column is derived text, so a finding has no
    // location: a typed error, not a panic.
    let rules = r#"
(rule (kinds k)
  (match rust "(break_expression) @b")
  (kind b k))
(lint kinds error "saw kind {k}")
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", "fn main() { loop { break; } }\n")?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    let Err(error) = analysis.findings() else {
        return Err("a lint row without a node column must fail scan".into());
    };
    let crate::Error::LintNoNode { rule, .. } = error else {
        return Err(format!("expected LintNoNode, got: {error}").into());
    };
    assert_eq!(rule, "kinds");
    Ok(())
}

#[test]
fn suppression_filters_same_line_and_line_below() -> TestResult {
    let source = format!("
fn f() -> u32 {{
    a().{UNWRAP_METHOD}; // astlog-ignore
    // astlog-ignore
    b().{UNWRAP_METHOD};
    c().{UNWRAP_METHOD};
    0
}}
");
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", &source)?;
    let analysis = analyze(LINT_RULES, &[dir.path().to_path_buf()])?;
    let findings = analysis.findings()?;
    assert_eq!(findings.len(), 1, "only the uncommented site survives");
    assert_eq!(findings[0].text, format!("c().{UNWRAP_METHOD}"));
    // The rows themselves are untouched: suppression filters emission only.
    assert_eq!(analysis.database.relations["unwrap-call"].rows().len(), 3);
    Ok(())
}

#[test]
fn suppressed_reports_the_originating_comment() -> TestResult {
    // The trailing comment suppresses the unwrap on its own line; `findings`
    // omits that row and `suppressed` reports it with the comment that hid it.
    // A blank line below the suppressed site keeps the trailing comment's
    // line-below coverage off the second unwrap.
    let source = format!("
fn f() -> u32 {{
    a().{UNWRAP_METHOD}; // astlog-ignore: unwrap-call (legacy, drop me)

    b().{UNWRAP_METHOD};
    0
}}
");
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", &source)?;
    let analysis = analyze(LINT_RULES, &[dir.path().to_path_buf()])?;

    let findings = analysis.findings()?;
    assert_eq!(findings.len(), 1, "only the uncommented site is reported");
    assert_eq!(findings[0].text, format!("b().{UNWRAP_METHOD}"));

    let suppressed = analysis.suppressed()?;
    assert_eq!(suppressed.len(), 1, "exactly the hidden site is listed");
    let only = &suppressed[0];
    assert_eq!(only.finding.text, format!("a().{UNWRAP_METHOD}"));
    assert_eq!(only.finding.line, 3);
    assert_eq!(only.comment_line, 3, "trailing comment shares the row's line");
    assert_eq!(only.comment_text, "// astlog-ignore: unwrap-call (legacy, drop me)");
    Ok(())
}

#[test]
fn named_suppression_matches_only_its_rules() -> TestResult {
    // Blank lines isolate each site: a trailing suppression also covers the
    // line below it, and these cases must not bleed into each other.
    let source = format!("
fn f() -> u32 {{
    a().{UNWRAP_METHOD}; // astlog-ignore: unwrap-call

    b().{UNWRAP_METHOD}; // astlog-ignore: some-other-rule

    c().{UNWRAP_METHOD}; // astlog-ignore: some-other-rule, unwrap-call

    0
}}
");
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", &source)?;
    let analysis = analyze(LINT_RULES, &[dir.path().to_path_buf()])?;
    let findings = analysis.findings()?;
    assert_eq!(findings.len(), 1, "the wrong-name suppression must not suppress");
    assert_eq!(findings[0].text, format!("b().{UNWRAP_METHOD}"));
    Ok(())
}

#[test]
fn bare_suppression_reports_comment_via_all_directive() -> TestResult {
    // A bare `astlog-ignore` (no rule list) takes the `Directive::All` branch,
    // which records the originating comment separately from the named path.
    // `suppressed` must still report that comment so an audit shows what an
    // unscoped ignore is hiding.
    let source = format!("
fn f() -> u32 {{
    a().{UNWRAP_METHOD}; // astlog-ignore

    b().{UNWRAP_METHOD};
    0
}}
");
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", &source)?;
    let analysis = analyze(LINT_RULES, &[dir.path().to_path_buf()])?;

    let suppressed = analysis.suppressed()?;
    assert_eq!(suppressed.len(), 1, "exactly the hidden site is listed");
    let only = &suppressed[0];
    assert_eq!(only.finding.text, format!("a().{UNWRAP_METHOD}"));
    assert_eq!(only.comment_line, 3);
    assert_eq!(only.comment_text, "// astlog-ignore");
    Ok(())
}

#[test]
fn warning_severity_is_carried_through() -> TestResult {
    let rules = r#"
(rule (brk b) (match rust "(break_expression) @b"))
(lint brk warning "loop break")
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", "fn main() { loop { break; } }\n")?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    let findings = analysis.findings()?;
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0].severity, Severity::Warning);
    assert_eq!(findings[0].message, "loop break");
    Ok(())
}

#[test]
fn file_path_scopes_a_rule_to_a_tree() -> TestResult {
    let dir = TempDir::new()?;
    std::fs::create_dir(dir.path().join("tests"))?;
    write_sample(&dir, "lib.rs", "fn a() {}\n")?;
    write_sample(&dir, "tests/it.rs", "fn b() {}\n")?;
    let rules = r#"
(rule (test-fn f)
  (match rust "(function_item) @f")
  (file-path f p)
  (text-match p "(^|/)tests/"))
"#;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    let rows = analysis.database.relations["test-fn"].rows();
    assert_eq!(rows.len(), 1, "only the fn under tests/ joins");
    let Value::Node(node) = &rows[0][0] else {
        return Err("test-fn column 0 should be a node".into());
    };
    assert_eq!(analysis.corpus.node_text(*node), "fn b() {}");
    Ok(())
}

#[test]
fn no_descendant_is_strict() -> TestResult {
    // The root node itself never counts as its own descendant, even when
    // kind and text both coincide.
    let source = "fn main() { x; }\n";
    let rules = r#"
(rule (ident-without-self x)
  (match rust "(identifier) @x")
  (text x "x")
  (no-descendant x "identifier" "x"))
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.rs", source)?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    let rows = analysis.database.relations["ident-without-self"].rows();
    assert_eq!(rows.len(), 1, "the identifier has no matching descendant");
    Ok(())
}

#[test]
fn misgrouped_digits_flags_and_regroups_toml_literals() -> TestResult {
    // TOML lexes an underscore literal as one integer or float node, so one
    // literal is one node, one finding, one edit.
    let source = r#"ungrouped = 100000
misgrouped = 1_0000
misgroupedFrac = 1_0000.000001
fine = 10_000
short = 1000
frac = 0.000001
fracFine = 1_000.000_1
quoted = "100000"
"#;
    let rules = r#"
(rule (needs-grouping n fixed)
  (match toml "[(integer) (float)] @n")
  (misgrouped-digits n fixed))
(lint needs-grouping error "group digits in threes: `{fixed}`")
(rewrite regroup (needs-grouping n fixed)
  (replace n "{fixed}"))
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.toml", source)?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;

    let findings = analysis.findings()?;
    let texts: Vec<(&str, &str)> =
        findings.iter().map(|finding| (finding.text.as_str(), finding.message.as_str())).collect();
    assert_eq!(
        texts,
        vec![
            ("100000", "group digits in threes: `100_000`"),
            ("1_0000", "group digits in threes: `10_000`"),
            ("1_0000.000001", "group digits in threes: `10_000.000_001`"),
            ("0.000001", "group digits in threes: `0.000_001`"),
        ],
        "one finding per literal, none for grouped/short/string literals"
    );

    let rewritten = analysis.rewritten();
    assert_eq!(rewritten.len(), 1);
    let content = &rewritten[0].content;
    assert!(content.contains("ungrouped = 100_000\n"));
    assert!(content.contains("misgrouped = 10_000\n"));
    assert!(content.contains("misgroupedFrac = 10_000.000_001\n"));
    assert!(content.contains("frac = 0.000_001\n"));
    assert!(content.contains("fine = 10_000\n"), "grouped literal untouched");
    assert!(content.contains("short = 1000\n"), "four digits stay bare");
    assert!(content.contains("fracFine = 1_000.000_1\n"), "grouped fraction untouched");
    assert!(content.contains("quoted = \"100000\"\n"), "string contents untouched");
    Ok(())
}

#[test]
fn misgrouped_digits_handles_exponents_and_rejects_non_numbers() -> TestResult {
    // Exponent digits group from the right like the integer part; an array
    // element is still a literal of its own, and non-number text (the
    // array's text) never unifies.
    let source = "expUngrouped = 2.5e1_0
expFine = 2.5e10_000
applied = [100000, true]
";
    let rules = r#"
(rule (misgrouped-number n fixed)
  (match toml "[(integer) (float) (array)] @n")
  (misgrouped-digits n fixed))
"#;
    let dir = TempDir::new()?;
    write_sample(&dir, "sample.toml", source)?;
    let analysis = analyze(rules, &[dir.path().to_path_buf()])?;
    let rows = analysis.database.relations["misgrouped-number"].rows();
    let mut derived: Vec<(String, String)> = rows
        .iter()
        .map(|row| {
            let Value::Node(node) = &row[0] else {
                panic!("misgrouped-number column 0 should be a node");
            };
            let Value::Text(fixed) = &row[1] else {
                panic!("misgrouped-number column 1 should be text");
            };
            (analysis.corpus.node_text(*node).to_owned(), fixed.to_string())
        })
        .collect();
    derived.sort();
    assert_eq!(
        derived,
        vec![
            ("100000".to_owned(), "100_000".to_owned()),
            ("2.5e1_0".to_owned(), "2.5e10".to_owned()),
        ],
        "the misgrouped exponent and the array's literal fire; the canonical exponent and the array do not"
    );
    Ok(())
}

#[test]
fn a_negated_match_filters_rows_it_holds_for() -> TestResult {
    let rules = r#"
(rule (item f) (match rust "(function_item) @f"))
(rule (calls-nothing f)
  (item f)
  (not (match rust "(function_item body: (block (expression_statement (call_expression)))) @f")))
"#;
    let text = only_node_text("sample.rs", "fn a() { b(); }\nfn b() {}\n", rules, "calls-nothing")?;
    assert_eq!(text, "fn b() {}");
    Ok(())
}

#[test]
fn rule_and_source_readers_reject_invalid_utf8_and_oversized_files() -> TestResult {
    let dir = TempDir::new()?;
    let path = dir.path().join("input.rs");
    std::fs::write(&path, [0xff])?;
    let invalid = must_err(crate::read_rules(&path), "invalid UTF-8 in rules");
    assert_eq!(invalid.kind(), std::io::ErrorKind::InvalidData);
    let load = || crate::Corpus::load(std::slice::from_ref(&path));
    assert!(matches!(
        load(),
        Err(crate::Error::Source { source: crate::SourceError::ReadFile { source, .. } })
            if source.kind() == std::io::ErrorKind::InvalidData
    ));
    std::fs::File::create(&path)?.set_len((8 << 20) + 1)?;
    let oversized = must_err(crate::read_rules(&path), "oversized rules file");
    assert!(oversized.to_string().contains("byte budget"));
    assert!(matches!(
        load(),
        Err(crate::Error::Source { source: crate::SourceError::ReadFile { source, .. } })
            if source.to_string().contains("byte budget")
    ));
    Ok(())
}

#[test]
fn deeply_nested_source_reports_syntax_depth() -> TestResult {
    let dir = TempDir::new()?;
    let source = format!("fn f() {{ let x = {}0{}; }}", "(".repeat(514), ")".repeat(514));
    write_sample(&dir, "deep.rs", &source)?;
    assert!(matches!(
        crate::Corpus::load(&[dir.path().join("deep.rs")]),
        Err(crate::Error::Source {
            source: crate::SourceError::CorpusLimit { resource: "syntax depth", .. }
        })
    ));
    Ok(())
}

#[test]
fn explicit_source_rejects_parent_traversal() -> TestResult {
    let dir = TempDir::new()?;
    std::fs::create_dir(dir.path().join("child"))?;
    write_sample(&dir, "outside.rs", "fn outside() {}")?;
    assert!(crate::Corpus::load(&[dir.path().join("child/../outside.rs")]).is_err());
    Ok(())
}

#[cfg(unix)]
#[test]
fn walk_skips_symlink_loops_and_rejects_explicit_symlink_parents() -> TestResult {
    use std::os::unix::fs::symlink;

    let dir = TempDir::new()?;
    let root = dir.path().join("root");
    std::fs::create_dir(&root)?;
    write_sample(&dir, "outside.rs", "fn outside() {}")?;
    write_sample(&dir, "root/inside.rs", "fn inside() {}")?;
    symlink(".", root.join("cycle"))?;
    symlink("..", root.join("escape"))?;
    symlink("../outside.rs", root.join("alias.rs"))?;

    let corpus = crate::Corpus::load(std::slice::from_ref(&root))?;
    assert_eq!(corpus.files.len(), 1);
    assert_eq!(corpus.files[0].path, root.join("inside.rs"));
    assert!(crate::Corpus::load(&[root.join("escape/outside.rs")]).is_err());
    assert!(crate::Corpus::load(&[root.join("alias.rs")]).is_err());
    Ok(())
}

#[test]
fn temp_dir_creates_and_removes_on_drop() -> TestResult {
    let path = {
        let dir = TempDir::new()?;
        let path = dir.path().to_path_buf();
        assert!(path.is_dir());
        write_sample(&dir, "probe.rs", "fn probe() {}\n")?;
        assert!(path.join("probe.rs").is_file());
        path
    };
    assert!(!path.exists(), "TempDir must clean up its directory on drop");
    Ok(())
}
