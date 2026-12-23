//! The engine against a synthetic source: a graph whose `(edge a b)` rows the test chooses and
//! whose `(succ a b)` is demand-driven on `a`.

use std::borrow::{Cow, ToOwned};
use std::cell::Cell;
use std::string::{String, ToString};
use std::vec::Vec;
use std::{format, vec};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use blaze_sim::{Config, Tape};

use crate::eval::{Facts, Row, Value};
use crate::program::{
    Language, Needs, Parsed, Program, Segment, TemplateSyntax, parse_template, terms,
};
use crate::{Error, Sexpr};

#[track_caller]
fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: expected an error, got {value:?}"),
    }
}

#[track_caller]
fn must_some<T>(option: Option<T>, msg: &str) -> T {
    let Some(value) = option else {
        panic!("{msg}: expected a value, got None");
    };
    value
}

#[derive(Debug)]
struct Graph;

#[derive(Debug)]
enum GraphAtom {
    Edge,
    Succ,
}

#[derive(Debug)]
struct GraphError;

impl std::fmt::Display for GraphError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("graph source failed")
    }
}

impl std::error::Error for GraphError {}

impl Language for Graph {
    type Atom = GraphAtom;
    type Action = ();
    type Error = GraphError;
    const TEMPLATE: TemplateSyntax = TemplateSyntax::Dollar;

    fn claims(name: &str) -> bool {
        matches!(name, "edge" | "succ")
    }

    fn parse_atom(
        head: &str,
        args: &[Sexpr],
        _line: usize,
    ) -> Result<Option<Parsed<GraphAtom>>, Error<GraphError>> {
        let (value, needs) = match head {
            "edge" => (GraphAtom::Edge, Needs::Nothing),
            "succ" => (GraphAtom::Succ, Needs::All(&[0])),
            _ => return Ok(None),
        };
        Ok(Some(Parsed { value, args: terms(args)?, needs }))
    }

    fn parse_action(
        _head: &str,
        _args: &[Sexpr],
        _line: usize,
    ) -> Result<Option<Parsed<()>>, Error<GraphError>> {
        Ok(None)
    }
}

struct Edges(Vec<(u32, u32)>);

impl Facts for Edges {
    type Lang = Graph;
    type Node = u32;

    fn solve(
        &self,
        atom: &GraphAtom,
        _line: usize,
        inputs: &[Option<Value<u32>>],
        out: &mut Vec<Row<u32>>,
    ) -> Result<(), Error<GraphError>> {
        match atom {
            GraphAtom::Edge => {
                out.extend(self.0.iter().map(|&(a, b)| vec![Value::Node(a), Value::Node(b)]));
            }
            GraphAtom::Succ => {
                let Some(Value::Node(a)) = inputs[0] else {
                    return Err(GraphError.into());
                };
                out.push(vec![Value::Node(a), Value::Node(a + 1)]);
            }
        }
        Ok(())
    }

    fn parent(&self, _node: u32) -> Option<u32> {
        None
    }

    fn kind(&self, _node: u32) -> Cow<'_, str> {
        Cow::Borrowed("vertex")
    }

    fn text(&self, node: u32) -> Cow<'_, str> {
        Cow::Owned(node.to_string())
    }

    fn span(&self, _node: u32) -> Option<(usize, Range<usize>)> {
        None
    }

    fn path(&self, _file: usize) -> Cow<'_, str> {
        Cow::Borrowed("graph")
    }
}

type Sets = BTreeMap<String, BTreeSet<Row<u32>>>;

fn semi_naive(program: &Program<Graph>, edges: &Edges) -> Result<Sets, Error<GraphError>> {
    let (db, _) = crate::run(program, edges)?;
    Ok(db
        .relations
        .into_iter()
        .map(|(name, relation)| (name, relation.rows().iter().cloned().collect()))
        .collect())
}

fn rows(sets: &Sets, name: &str) -> Vec<Vec<String>> {
    sets[name]
        .iter()
        .map(|row| {
            row.iter()
                .map(|value| match value {
                    Value::Node(n) => n.to_string(),
                    Value::Text(t) => t.to_string(),
                    Value::Int(i) => format!("#{i}"),
                })
                .collect()
        })
        .collect()
}

/// One generated rule for relation `r{head}`: positive atoms over `edge` and `r0..=r{head}`,
/// negations and counts over `r0..r{head}` only, so every generated program stratifies.
fn rule(tape: &Tape, head: usize) -> String {
    let vars = ["a", "b", "c"];
    let var = |tape: &Tape| vars[tape.index(vars.len(), "a variable")];
    let mut bound: Vec<&str> = Vec::new();
    let mut body = Vec::new();
    let atoms = tape.int_in(1..=3usize, "a rule's atoms");
    for at in 0..atoms {
        let pick = tape.int_in(0..=5u8, "an atom's kind");
        if at > 0 && pick == 5 && !bound.is_empty() {
            let x = bound[tape.index(bound.len(), "a bound variable")];
            let y = bound[tape.index(bound.len(), "a bound variable")];
            body.push(format!("(not (edge {x} {y}))"));
        } else if at > 0 && pick == 3 && head > 0 && !bound.is_empty() {
            let rel = tape.index(head, "a lower relation");
            let x = bound[tape.index(bound.len(), "a bound variable")];
            let y = bound[tape.index(bound.len(), "a bound variable")];
            body.push(format!("(not (r{rel} {x} {y}))"));
        } else if at > 0 && pick == 4 && head > 0 && !bound.is_empty() {
            let rel = tape.index(head, "a lower relation");
            let x = bound[tape.index(bound.len(), "a bound variable")];
            body.push(format!("(count n{at} (r{rel} {x} z{at}))"));
            body.push(format!("(lt n{at} 2)"));
        } else {
            let (x, y) = (var(tape), var(tape));
            let rel = if pick % 2 == 0 {
                "edge".to_owned()
            } else {
                format!("r{}", tape.index(head + 1, "a relation up to the head"))
            };
            body.push(format!("({rel} {x} {y})"));
            for v in [x, y] {
                if !bound.contains(&v) {
                    bound.push(v);
                }
            }
        }
    }
    let x = bound[tape.index(bound.len(), "a bound variable")];
    let y = bound[tape.index(bound.len(), "a bound variable")];
    format!("(rule (r{head} {x} {y}) {})", body.join(" "))
}

/// The refinement: semi-naive evaluation derives exactly what the naive fixpoint derives, for
/// any stratifiable program over any small graph.
#[test]
fn semi_naive_derives_what_naive_derives() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let edges: Vec<(u32, u32)> = tape.vec(0..=12, "edges", |tape| {
            (tape.int_in(0..=5u32, "an edge's start"), tape.int_in(0..=5u32, "an edge's end"))
        });
        let mut text = String::new();
        for head in 0..3 {
            // Every relation gets at least one rule so the generated references resolve.
            text.push_str(&format!("(rule (r{head} a b) (edge a b))\n"));
            let more = tape.int_in(0..=2usize, "a relation's further rules");
            for _ in 0..more {
                text.push_str(&rule(tape, head));
                text.push('\n');
            }
        }
        let program = match Program::<Graph>::parse(&text) {
            Ok(program) => program,
            Err(error) => panic!("generated program refused: {error}\n{text}"),
        };
        let edges = Edges(edges);
        let fast = semi_naive(&program, &edges).unwrap_or_else(|error| panic!("{error}\n{text}"));
        let reference = crate::naive::fixpoint(&program, &edges)
            .unwrap_or_else(|error| panic!("{error}\n{text}"));
        assert_eq!(fast, reference, "{text}");
    });
}

#[test]
fn transitive_closure_reaches_every_path() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (path a b) (edge a b))
         (rule (path a c) (path a b) (path b c))",
    )?;
    let sets = semi_naive(&program, &Edges(vec![(1, 2), (2, 3), (3, 4)]))?;
    assert_eq!(
        rows(&sets, "path"),
        [["1", "2"], ["1", "3"], ["1", "4"], ["2", "3"], ["2", "4"], ["3", "4"]]
    );
    Ok(())
}

#[test]
fn negation_reads_the_final_lower_stratum() -> Result<(), Error<GraphError>> {
    // `reach` is recursive; `unreached` negates it, so it must see every reach row, including
    // the ones only later rounds derive.
    let program = Program::<Graph>::parse(
        "(rule (reach b) (edge a b) (text a \"0\"))
         (rule (reach c) (reach b) (edge b c))
         (rule (vertex v) (edge v w))
         (rule (vertex w) (edge v w))
         (rule (unreached v) (vertex v) (not (reach v)))",
    )?;
    let edges = Edges(vec![(0, 1), (1, 2), (2, 3), (5, 6)]);
    let sets = semi_naive(&program, &edges)?;
    assert_eq!(rows(&sets, "unreached"), [["0"], ["5"], ["6"]]);
    Ok(())
}

#[test]
fn a_negated_source_atom_filters_bound_rows() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (one-way a b) (edge a b) (not (edge b a)))",
    )?;
    let sets = semi_naive(&program, &Edges(vec![(1, 2), (2, 1), (2, 3)]))?;
    assert_eq!(rows(&sets, "one-way"), [["2", "3"]]);
    Ok(())
}

#[test]
fn a_negated_source_atom_with_an_unbound_variable_is_refused() {
    let parsed = Program::<Graph>::parse("(rule (r a) (edge a a) (not (edge a b)))");
    let error = must_err(parsed, "b is unbound in the negated edge");
    assert!(matches!(error, Error::UnsafeNegation { ref var, .. } if var == "b"), "{error}");
}

#[test]
fn unstratifiable_program_names_its_cycle() {
    let parsed = Program::<Graph>::parse(
        "(rule (p a) (edge a b) (not (q a)))
         (rule (q a) (edge a b) (r a))
         (rule (r a) (p a))
         (rule (s a) (edge a b))",
    );
    let error = must_err(parsed, "p negates q, which reaches p");
    let message = error.to_string();
    assert!(message.contains("`p`, `q`, `r`"), "got: {message}");
    assert!(!message.contains("`s`"), "s is on no cycle: {message}");
}

/// `nested(n)` is `n` lists, each holding the next, around one atom.
fn nested(depth: usize) -> String {
    format!("{}x{}", "(".repeat(depth), ")".repeat(depth))
}

#[test]
fn a_rules_file_nested_past_the_depth_cap_is_refused_naming_its_line() {
    let max = crate::sexpr::MAX_DEPTH;
    let at_cap = crate::sexpr::parse::<GraphError>(&nested(max));
    assert!(at_cap.is_ok(), "{max} levels read: {at_cap:?}");
    let text = format!("(rule (r a) (edge a b))\n{}", nested(max + 1));
    let past = must_err(Program::<Graph>::parse(&text), "one level past the cap");
    assert!(matches!(past, Error::TooDeep { line: 2, .. }), "{past}");
    assert!(past.to_string().starts_with("rules:2: ") && past.to_string().contains("nested"));
    // Far past the cap is refused the same way, not by the reader overflowing its stack.
    let far = must_err(crate::sexpr::parse::<GraphError>(&nested(1_000_000)), "far past the cap");
    assert!(matches!(far, Error::TooDeep { line: 1, .. }), "{far}");
}

#[test]
fn count_counts_rows_per_bound_key() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (out a b) (edge a b))
         (rule (fanout a n) (edge a x) (count n (out a b)))
         (rule (hub a) (fanout a n) (lt 1 n))",
    )?;
    let sets = semi_naive(&program, &Edges(vec![(1, 2), (1, 3), (2, 3)]))?;
    assert_eq!(rows(&sets, "fanout"), [["1", "#2"], ["2", "#1"]]);
    assert_eq!(rows(&sets, "hub"), [["1"]]);
    Ok(())
}

#[test]
fn count_local_variable_cannot_escape() {
    let parsed = Program::<Graph>::parse(
        "(rule (out a b) (edge a b))
         (rule (bad a b) (edge a x) (count n (out a b)) (edge b a))",
    );
    let error = must_err(parsed, "b is local to the count");
    assert!(error.to_string().contains("local to the (count ...)"), "got: {error}");
}

#[test]
fn a_count_whose_result_it_also_counts_over_is_refused_naming_the_variable() {
    let parsed = Program::<Graph>::parse(
        "(rule (out a b) (edge a b))
         (rule (bad a x) (edge a y) (count x (out a x)))",
    );
    let error = must_err(parsed, "x is the count and a column it counts over: it derives nothing");
    let message = error.to_string();
    assert!(message.starts_with("rules:2: ") && message.contains("`x`"), "{message}");
    // A result bound before the count compares the count with it, which is meaningful.
    let compared = Program::<Graph>::parse(
        "(rule (out a b) (edge a b))
         (rule (two a) (edge a n) (count n (out a b)))",
    );
    assert!(compared.is_ok(), "{compared:?}");
}

#[test]
fn demanded_argument_must_be_bound_on_the_left() {
    let parsed = Program::<Graph>::parse("(rule (next a b) (succ a b) (edge a b))");
    let error = must_err(parsed, "succ is demand-driven on a");
    let message = error.to_string();
    assert!(message.contains("`succ` needs `a` bound"), "got: {message}");
    let program = Program::<Graph>::parse("(rule (next a b) (edge a x) (succ a b))");
    assert!(program.is_ok(), "bound on the left is fine");
}

/// [`Edges`] that counts its `succ` calls.
struct Counted {
    edges: Edges,
    succ_calls: Cell<usize>,
}

impl Facts for Counted {
    type Lang = Graph;
    type Node = u32;

    fn solve(
        &self,
        atom: &GraphAtom,
        line: usize,
        inputs: &[Option<Value<u32>>],
        out: &mut Vec<Row<u32>>,
    ) -> Result<(), Error<GraphError>> {
        if matches!(atom, GraphAtom::Succ) {
            self.succ_calls.set(self.succ_calls.get() + 1);
        }
        self.edges.solve(atom, line, inputs, out)
    }

    fn parent(&self, node: u32) -> Option<u32> {
        self.edges.parent(node)
    }

    fn kind(&self, node: u32) -> Cow<'_, str> {
        self.edges.kind(node)
    }

    fn text(&self, node: u32) -> Cow<'_, str> {
        self.edges.text(node)
    }

    fn span(&self, node: u32) -> Option<(usize, Range<usize>)> {
        self.edges.span(node)
    }

    fn path(&self, file: usize) -> Cow<'_, str> {
        self.edges.path(file)
    }
}

#[test]
fn a_source_atom_asked_the_same_inputs_twice_is_called_once() -> Result<(), Error<GraphError>> {
    // `next` asks `succ` with `a` = 1, 1, 2, 2, 3: three distinct inputs in five asks.
    // `skip` asks the negated `succ` with (1, 3), (1, 4), (1, 4), (2, 4): three in four.
    let program = Program::<Graph>::parse(
        "(rule (next a b) (edge a x) (succ a b))
         (rule (skip a c) (edge a b) (edge b c) (not (succ a c)))",
    )?;
    let edges = Edges(vec![(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]);
    let facts = Counted { edges, succ_calls: Cell::new(0) };
    let (db, _) = crate::run(&program, &facts)?;
    assert_eq!(db.relations["next"].rows().len(), 3);
    assert_eq!(db.relations["skip"].rows().len(), 3);
    assert_eq!(facts.succ_calls.get(), 3 + 3, "one call per (atom occurrence, inputs)");
    Ok(())
}

#[test]
fn dollar_templates_splice_and_escape()-> Result<(), Error<GraphError>> {
    let template =
        parse_template::<GraphError>(TemplateSyntax::Dollar, "$a + ${b}c $$ $$$args", 1)?;
    assert_eq!(
        template.segments,
        [
            Segment::Var("a".to_owned()),
            Segment::Lit(" + ".to_owned()),
            Segment::Var("b".to_owned()),
            Segment::Lit("c $ ".to_owned()),
            Segment::Var("args".to_owned()),
        ]
    );
    let stray = parse_template::<GraphError>(TemplateSyntax::Dollar, "cost $5", 1);
    assert!(stray.is_err(), "`$5` is no variable");
    Ok(())
}

#[test]
fn a_regex_that_does_not_compile_or_is_past_the_size_cap_is_refused_at_load() {
    let parsed = Program::<Graph>::parse(
        "(rule (r a) (edge a b))\n(rule (m a) (edge a b) (text-match a \"(unclosed\"))",
    );
    let unclosed = must_err(parsed, "an unclosed group is refused when the file is read, before any fact");
    assert!(
        matches!(unclosed, Error::Regex { line: 2, ref name, .. } if name == "text-match"),
        "{unclosed}"
    );
    // The matcher's own default takes this pattern (20,004 instructions); the cap is what
    // refuses it, and a pattern under the cap is taken.
    let rules = |pattern: &str| format!("(rule (m a) (edge a b) (text-match a \"{}\"))", pattern.replace('\\', "\\\\"));
    let big = r"(?:\w{100}){200}";
    assert!(blaze_script::regex::Regex::new(big).is_ok(), "within the matcher's default limit");
    let past = must_err(Program::<Graph>::parse(&rules(big)), "past MAX_REGEX_INSTRUCTIONS");
    assert!(matches!(past, Error::Regex { line: 1, .. }), "{past}");
    assert!(Program::<Graph>::parse(&rules(r"(?:\w{100}){2}")).is_ok(), "under the cap");
}

#[test]
fn text_capture_binds_each_group_and_holds_only_on_a_match() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (digit a d) (edge a b) (text-capture a \"^1(\\\\d)?$\" d))",
    )?;
    let sets = semi_naive(&program, &Edges(vec![(1, 2), (12, 3), (5, 6), (123, 7)]))?;
    // `1` matches with the group unused (empty text); `12` binds `2`; `5` and `123` do not match.
    assert_eq!(rows(&sets, "digit"), [["1", ""], ["12", "2"]]);
    Ok(())
}

#[test]
fn text_capture_with_a_variable_count_other_than_its_groups_is_refused_at_load() {
    let parsed = Program::<Graph>::parse(
        "(rule (r a) (edge a b))\n(rule (two a x y) (edge a b) (text-capture a \"(\\\\d)\" x y))",
    );
    let error = must_err(parsed, "one group, two variables");
    let message = error.to_string();
    assert!(
        message.starts_with("rules:2: ") && message.contains("1 capture groups, but 2 variables"),
        "{message}"
    );
}

#[test]
fn text_replace_writes_every_match_with_its_groups() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (r t u) (edge a b) (text a t) (text-replace t \"(\\\\d)(\\\\d)\" \"${2}${1}_$$\" u))",
    )?;
    let sets = semi_naive(&program, &Edges(vec![(1234, 1), (5, 6)]))?;
    // Both pairs of `1234` swap; `5` has no match and is its own text: the builtin always holds.
    assert_eq!(rows(&sets, "r"), [["1234", "21_$43_$"], ["5", "5"]]);
    Ok(())
}

#[test]
fn a_text_replace_dollar_that_names_no_group_is_refused_at_load() {
    let refused = |replacement: &str| {
        let rules = format!(
            "(rule (r a) (edge a b))\n(rule (s u) (edge a b) (text a t) \
             (text-replace t \"legacy_(.*)\" \"{replacement}\" u))"
        );
        Program::<Graph>::parse(&rules).err().map(|it| it.to_string())
    };
    // The `regex` crate reads `$1_new` as a group named `1_new` and writes empty text for it.
    let glued = must_some(refused("$1_new"), "`$1_new` is no group");
    assert!(
        glued.starts_with("rules:2: ") && glued.contains("`$1_new`") && glued.contains("write `${1}`"),
        "{glued}"
    );
    let missing = must_some(refused("$2"), "one group only");
    assert!(missing.contains("`$2` names no group") && missing.contains("1 groups"), "{missing}");
    let stray = must_some(refused("cost $ 5"), "a lone `$`");
    assert!(stray.contains("write `$$`"), "{stray}");
    let open = must_some(refused("${1"), "unclosed brace");
    assert!(open.contains("no closing"), "{open}");
    for fine in ["${1}_new", "$1", "$$1", "${0}", "new"] {
        assert_eq!(refused(fine), None, "{fine}");
    }
}

#[test]
fn case_splits_identifier_words_and_writes_each_style() {
    let cases = [
        ("legacy_parse_HTTP", "pascal", "LegacyParseHttp"),
        ("HTTPServer", "snake", "http_server"),
        ("utf8Error", "kebab", "utf8-error"),
        ("parse_v2", "camel", "parseV2"),
        ("fooBar", "upper-snake", "FOO_BAR"),
        ("_unused_value", "camel", "_unusedValue"),
        ("type_", "pascal", "Type_"),
        ("__", "snake", "__"),
        ("my-crate", "snake", "my_crate"),
    ];
    for (text, case, want) in cases {
        assert_eq!(crate::eval::recase(text, case).as_deref(), Some(want), "{text} as {case}");
    }
    assert_eq!(crate::eval::recase("r#type", "snake"), None);
    assert_eq!(crate::eval::recase("a b", "snake"), None);
}

#[test]
fn case_is_a_builtin_with_a_literal_style_and_refuses_text_that_is_no_identifier()
-> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (r y) (edge a b) (case \"HTTPServer\" \"snake\" y))",
    )?;
    let sets = semi_naive(&program, &Edges(vec![(1, 2)]))?;
    assert_eq!(rows(&sets, "r"), [["http_server"]]);
    let parsed = Program::<Graph>::parse("(rule (r y) (edge a b) (case \"x\" \"Title\" y))");
    let style = must_err(parsed, "no such style");
    assert!(style.to_string().contains("`\"Title\"`") || style.to_string().contains("`Title`"), "{style}");
    let spaced = Program::<Graph>::parse("(rule (r y) (edge a b) (case \"a b\" \"snake\" y))")?;
    let error = must_err(semi_naive(&spaced, &Edges(vec![(1, 2)])), "`a b` has a space");
    assert!(matches!(error, Error::CaseNotIdentifier { line: 1, ref text } if text == "a b"), "{error}");
    Ok(())
}

#[test]
fn a_negated_builtin_holds_when_the_builtin_gives_no_row() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (plain a) (edge a b) (not (text-match a \"^1\")))
         (rule (out a b) (edge a b))
         (rule (single a) (edge a x) (count n (out a b)) (not (lt 1 n)))
         (rule (kept a) (edge a b) (text a t) (not (same-text t \"12\")))",
    )?;
    let sets = semi_naive(&program, &Edges(vec![(1, 2), (1, 4), (12, 3), (5, 6)]))?;
    assert_eq!(rows(&sets, "plain"), [["5"]]);
    assert_eq!(rows(&sets, "single"), [["5"], ["12"]]);
    assert_eq!(rows(&sets, "kept"), [["1"], ["5"]]);
    Ok(())
}

#[test]
fn a_negated_builtin_with_an_unbound_variable_or_a_counted_builtin_is_refused() {
    let parsed = Program::<Graph>::parse("(rule (r a) (edge a b) (not (text-capture a \"(\\\\d)\" g)))");
    let unbound = must_err(parsed, "`g` is bound by nothing to the left");
    assert!(matches!(unbound, Error::UnsafeNegation { ref var, .. } if var == "g"), "{unbound}");
    let parsed = Program::<Graph>::parse("(rule (r a n) (edge a b) (count n (text a t)))");
    let counted = must_err(parsed, "a builtin is no finite relation to count");
    assert!(counted.to_string().contains("(count ...) cannot read the builtin `text`"), "{counted}");
}

#[test]
fn source_rows_share_the_cap_with_pending_rows_and_bindings() -> Result<(), Error<GraphError>> {
    let edges = Edges(vec![(1, 2)]);
    let rewrite = Program::<Graph>::parse("(rewrite remove (edge a b) (delete a))")?;
    let result = crate::run_with(&rewrite, &edges, crate::Limits { rows: 1 });
    assert!(matches!(result, Err(Error::TooManyBindings { line: 1, cap: 1 })));

    // The second source adds a cached row even though unification rejects it.
    let rules = Program::<Graph>::parse(
        "(rule (first a) (edge a b))
         (rule (second a) (edge a a))",
    )?;
    let result = crate::run_with(&rules, &edges, crate::Limits { rows: 2 });
    assert!(matches!(result, Err(Error::TooManySourceRows { line: 2, cap: 2 })));
    Ok(())
}

#[test]
fn a_run_past_its_row_cap_stops_naming_the_relation_and_the_rule() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (path a b) (edge a b))
         (rule (path a c) (path a b) (path b c))",
    )?;
    let edges = Edges(vec![(1, 2), (2, 3), (3, 4), (4, 5)]);
    let run = |rows: usize| crate::run_with(&program, &edges, crate::Limits { rows });
    // 4 `edge` answers kept and 10 `path` rows.
    let (db, _) = run(20)?;
    assert_eq!(db.relations["path"].rows().len(), 10);
    let error = must_some(run(10).err(), "10 rows hold the edges and the first 6 paths only");
    assert!(
        matches!(error, Error::TooManyRows { ref relation, line: 2, cap: 10 } if relation == "path"),
        "{error}"
    );
    let error = must_some(run(3).err(), "the 4 `edge` answers alone are past 3");
    assert!(matches!(error, Error::TooManySourceRows { line: 1, cap: 3 }), "{error}");
    Ok(())
}

#[test]
fn direct_and_mutual_recursion_stop_at_the_least_fixpoint() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (p a) (edge a b))
         (rule (p a) (p a))
         (rule (q a) (p a))
         (rule (p a) (q a))
         (rule (empty a) (empty a))",
    )?;
    let edges = Edges(vec![(1, 2)]);
    let sets = semi_naive(&program, &edges)?;
    assert_eq!(sets, crate::naive::fixpoint(&program, &edges)?);
    assert_eq!(rows(&sets, "p"), [["1"]]);
    assert_eq!(rows(&sets, "q"), [["1"]]);
    assert!(rows(&sets, "empty").is_empty());
    Ok(())
}

#[test]
fn round_limit_requires_a_complete_no_growth_pass() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (p a) (edge a b))
         (rule (p a) (p a))",
    )?;
    let edges = Edges(vec![(1, 2)]);
    let run = |cap| {
        crate::Evaluator::new(&program, &edges, crate::Limits::DEFAULT)?.fixpoint_with_rounds(cap)
    };
    assert!(matches!(
        run(1),
        Err(Error::Limit { line: 1, resource: "fixpoint rounds", cap: 1 })
    ));
    run(2)
}

#[test]
fn negative_and_count_self_dependencies_are_rejected() {
    for text in [
        "(rule (p a) (edge a b) (not (p a)))",
        "(rule (p a) (edge a b) (count n (p a)))",
    ] {
        assert!(matches!(
            Program::<Graph>::parse(text),
            Err(Error::UnstratifiableProgram { line: 1, .. })
        ));
    }
}

#[test]
fn empty_rows_still_spend_fuel_at_the_exact_boundary() -> Result<(), Error<GraphError>> {
    let budget = crate::Budget::<GraphError>::with_cap(32);
    budget.charge(1, 0)?;
    budget.charge(2, 0)?;
    assert!(matches!(
        budget.charge(3, 0),
        Err(Error::Limit { line: 3, cap: 32, .. })
    ));
    Ok(())
}

#[test]
fn rejected_cross_product_spends_work_even_without_derived_rows() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (empty a) (edge a b) (edge c d) (lt 1 0))",
    )?;
    let edges = Edges(vec![(1, 2); 32]);
    let mut evaluator = crate::Evaluator::new(&program, &edges, crate::Limits::DEFAULT)?;
    evaluator.budget = crate::Budget::with_cap(32 * 1024);
    assert!(matches!(
        evaluator.fixpoint(),
        Err(Error::Limit { line: 1, resource: "evaluation work or allocation", cap: 32768 })
    ));
    Ok(())
}

#[test]
fn recursive_replacement_is_bounded_before_expansion() -> Result<(), Error<GraphError>> {
    let program = Program::<Graph>::parse(
        "(rule (r t) (edge a b) (text a t))
         (rule (r u) (r t) (text-replace t \"^(.+)$\" \"$1$1\" u))",
    )?;
    let edges = Edges(vec![(1, 2)]);
    let mut evaluator = crate::Evaluator::new(&program, &edges, crate::Limits::DEFAULT)?;
    evaluator.budget = crate::Budget::with_cap(32 * 1024);
    assert!(matches!(evaluator.fixpoint(), Err(Error::Limit { cap: 32768, .. })));
    Ok(())
}

#[test]
fn out_of_range_integer_and_oversized_rule_body_are_refused() {
    let overflow = Program::<Graph>::parse("(rule (r a) (edge a 9223372036854775808))");
    assert!(matches!(overflow, Err(Error::Dsl { line: 1, .. })));
    let wide = format!("(rule (r a) {})", "(edge a b)".repeat(129));
    assert!(matches!(Program::<Graph>::parse(&wide), Err(Error::Dsl { line: 1, .. })));
}

#[test]
fn malformed_forms_report_the_offending_line_and_context() {
    for (src, context) in [
        ("\n()", "top-level form cannot be empty"),
        ("(rule\n ())", "rule head cannot be empty"),
        ("(rule (\n \"π\"))", "rule head must start with an atom"),
        ("(rewrite edit\n ())", "rewrite body atom or action cannot be empty"),
        ("(rule (r)\n (not))", "not form"),
        ("(rule (r)\n (edge π\0 x))", "control character"),
        ("; π\n \"π\\q\"", "unknown escape"),
        ("; π\n \"π\\\n\"", "unknown escape"),
        ("; π\n \"π\\", "dangling"),
        ("; π\n \"π", "unterminated string"),
        ("; π\n (rule (r)", "unclosed"),
        ("; π\n )", "unexpected"),
    ] {
        let error = must_err(Program::<Graph>::parse(src), "malformed rules");
        assert!(
            matches!(&error, Error::Dsl { line: 2, message } if message.contains(context)),
            "{src:?}: {error}"
        );
    }
    let wrong = Program::<Graph>::parse("(rule (r))\n(rule (s) (r π))");
    assert!(matches!(
        wrong,
        Err(Error::ArityMismatch { line: 2, expected: 0, got: 1, name }) if name == "r"
    ));
}

#[test]
fn rule_compiler_rejects_nested_filters_and_excess_actions() {
    let src = format!("(rule (r) (not\n {}(r){}))", "(count n ".repeat(60), ")".repeat(60));
    let error = must_err(Program::<Graph>::parse(&src), "count inside not");
    assert!(matches!(error, Error::Dsl { line: 2, message } if message.contains("cannot nest")));

    let rewrite = |n| format!("(rewrite edit (edge a b) {})", "(delete a)".repeat(n));
    assert!(Program::<Graph>::parse(&rewrite(128)).is_ok());
    let error = must_err(Program::<Graph>::parse(&rewrite(129)), "too many rewrite actions");
    assert!(matches!(error, Error::Dsl { message, .. } if message.contains("128 actions")));
}
