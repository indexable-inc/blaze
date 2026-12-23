//! The syntax: the round trip of every tree of the subset through the printer and the parser,
//! text of any kind refused without a panic, spans that slice the source, and each refusal by
//! its own kind with a message that quotes the token.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use blaze_own::testing::TestHeap;

use blaze_sim::{Broke, Config, Tape};

use crate::ast::{
    self, Assignment, CallArgs, CaseArm, ChainLink, ChainOp, CompareOp, Delete, Expr, ExprKind,
    Insert, Join, JoinKind, Name, OrderTerm, ResultColumn, Select, Span, Statement, TableRef,
    UnaryOp, Update,
};
use crate::desc::Storage;
use crate::lex::keyword;
use crate::parse::{
    MAX_DEPTH, MAX_STATEMENTS, MAX_TOKENS, SyntaxErrorKind, TEXT_MOST, parse, parse_query,
    parse_script,
};
use crate::print;
use crate::same::same;
#[cfg(target_thread_local)]
use crate::tests::stack;

// Generated trees. Every string is leaked so the tree can borrow it for `'static`; a test
// process makes a few thousand small ones.

const NOWHERE: Span = Span { start: 0, end: 0 };

/// The deepest expression the generator makes.
const TREE_DEPTH: u32 = 4;

type Tree = Statement<'static, TestHeap>;
type Ex = Expr<'static, TestHeap>;

fn leak(text: String) -> &'static str {
    Box::leak(text.into_boxed_str())
}

/// A number in `0..n`, for `n` at least 1.
fn below(tape: &Tape, n: u32) -> u32 {
    tape.int_in(0..=n.saturating_sub(1), "below")
}

fn coin(tape: &Tape) -> bool {
    tape.bool("coin")
}

/// `[A-Za-z_][A-Za-z0-9_]*`, from a small alphabet so names collide with keywords (`by`) and
/// with each other in other cases.
fn identifier(tape: &Tape) -> String {
    let mut text = tape.text_from("abcxyzABCXYZ_", 1..=1, "identifier start");
    let rest = tape.text_from("abcxyzABCXYZ_0189", 0..=6, "identifier rest");
    text.push_str(&rest);
    text
}

/// A name that is not a keyword: quoted (any text without `"`) or a plain identifier.
fn name(tape: &Tape) -> Name<'static> {
    tape.span("name", |tape| {
        if below(tape, 4) == 0 {
            let text = tape.text_from("ab XY_09-+.,'é;()*$", 1..=6, "quoted name");
            return Name { text: leak(text), quoted: true, span: NOWHERE };
        }
        let mut text = identifier(tape);
        if keyword(&text).is_some() {
            // No keyword ends in `_`.
            text.push('_');
        }
        Name { text: leak(text), quoted: false, span: NOWHERE }
    })
}

/// A parameter's name: any identifier, keywords included (`$select` is a parameter).
fn param(tape: &Tape) -> Name<'static> {
    Name { text: leak(identifier(tape)), quoted: false, span: NOWHERE }
}

/// Finite and not negative: a sign is a `Neg` around the literal.
fn real(tape: &Tape) -> f64 {
    // `f64_finite` folded to its magnitude: every finite value at least 0.0.
    let value = tape.f64_finite("real").abs();
    // `-0.0` would print as `-0.0`, which is `Neg` around `0.0`.
    if value == 0.0 { 0.0 } else { value }
}

/// The source of a text literal excludes NUL and doubles each `'`.
fn text_literal(tape: &Tape) -> &'static str {
    let mut raw = tape.text(0..=8, "text literal");
    raw.retain(|ch| ch != '\0');
    leak(raw.replace('\'', "''"))
}

fn blob(tape: &Tape) -> &'static str {
    let mut digits = tape.text_from("0123456789abcdefABCDEF", 0..=8, "blob");
    if digits.len() % 2 == 1 {
        digits.pop();
    }
    leak(digits)
}

/// The chain operators, by level: one chain draws its operators from one row.
const CHAIN_LEVELS: [&[ChainOp]; 5] = [
    &[ChainOp::Or],
    &[ChainOp::And],
    &[ChainOp::Add, ChainOp::Sub],
    &[ChainOp::Mul, ChainOp::Div, ChainOp::Rem],
    &[ChainOp::Concat],
];

const COMPARE: [CompareOp; 8] = [
    CompareOp::Eq,
    CompareOp::Ne,
    CompareOp::Lt,
    CompareOp::Le,
    CompareOp::Gt,
    CompareOp::Ge,
    CompareOp::Is,
    CompareOp::IsNot,
];

const TYPES: [Storage; 5] =
    [Storage::Boolean, Storage::Integer, Storage::Real, Storage::Text, Storage::Blob];

/// An expression `depth` levels down (the top is 1); at [`TREE_DEPTH`] only leaves.
fn expr(tape: &Tape, depth: u32) -> Ex {
    tape.span("expr", |tape| expr_kind(tape, depth))
}

fn expr_kind(tape: &Tape, depth: u32) -> Ex {
    let kinds = if depth >= TREE_DEPTH { 8 } else { 19 };
    let kind = match below(tape, kinds) {
        0 => ExprKind::Null,
        1 => ExprKind::Boolean(coin(tape)),
        2 => ExprKind::Integer(tape.int("integer")),
        3 => ExprKind::Real(real(tape)),
        4 => ExprKind::Text(text_literal(tape)),
        5 => ExprKind::Blob(blob(tape)),
        6 => {
            let table = if coin(tape) { Some(name(tape)) } else { None };
            ExprKind::Column { table, column: name(tape) }
        }
        7 => ExprKind::Param(param(tape)),
        8 => {
            let op = if coin(tape) { UnaryOp::Neg } else { UnaryOp::Not };
            ExprKind::Unary { op, operand: sub(tape, depth) }
        }
        9 => {
            // 1 to 4 links of one level; operands of any kind, nested chains among them.
            let ops = *tape.one_of(&CHAIN_LEVELS, "chain level");
            let first = sub(tape, depth);
            let mut rest = Vec::new_in(TestHeap);
            for _ in 0..1 + below(tape, 4) {
                let op = *tape.one_of(ops, "chain operator");
                rest.push(ChainLink { op, operand: expr(tape, depth + 1) });
            }
            ExprKind::Chain { first, rest }
        }
        10 => ExprKind::IsNull { operand: sub(tape, depth), negated: coin(tape) },
        11 => ExprKind::InList {
            operand: sub(tape, depth),
            list: exprs(tape, depth, 1, 3),
            negated: coin(tape),
        },
        12 => {
            ExprKind::InParam { operand: sub(tape, depth), list: param(tape), negated: coin(tape) }
        }
        13 => ExprKind::Between {
            operand: sub(tape, depth),
            low: sub(tape, depth),
            high: sub(tape, depth),
            negated: coin(tape),
        },
        14 => ExprKind::Like {
            operand: sub(tape, depth),
            pattern: sub(tape, depth),
            negated: coin(tape),
        },
        15 => {
            let operand = if coin(tape) { Some(sub(tape, depth)) } else { None };
            let mut arms = Vec::new_in(TestHeap);
            for _ in 0..1 + below(tape, 2) {
                arms.push(CaseArm { when: expr(tape, depth + 1), then: expr(tape, depth + 1) });
            }
            let otherwise = if coin(tape) { Some(sub(tape, depth)) } else { None };
            ExprKind::Case { operand, arms, otherwise }
        }
        16 => ExprKind::Cast { operand: sub(tape, depth), to: *tape.one_of(&TYPES, "cast type") },
        17 => {
            let op = *tape.one_of(&COMPARE, "comparison");
            ExprKind::Compare { op, left: sub(tape, depth), right: sub(tape, depth) }
        }
        _ => {
            let function = name(tape);
            let args = if below(tape, 4) == 0 {
                CallArgs::Star
            } else {
                let distinct = coin(tape);
                let args = exprs(tape, depth, if distinct { 1 } else { 0 }, 3);
                CallArgs::List { distinct, args }
            };
            ExprKind::Call { function, args }
        }
    };
    Expr { kind, span: NOWHERE }
}

fn sub(tape: &Tape, depth: u32) -> Box<Ex, TestHeap> {
    Box::new_in(expr(tape, depth + 1), TestHeap)
}

/// `least..=most` expressions one level below `depth`.
fn exprs(tape: &Tape, depth: u32, least: u32, most: u32) -> Vec<Ex, TestHeap> {
    let mut exprs = Vec::new_in(TestHeap);
    for _ in 0..least + below(tape, most - least + 1) {
        exprs.push(expr(tape, depth + 1));
    }
    exprs
}

fn maybe(tape: &Tape) -> Option<Ex> {
    if coin(tape) { Some(expr(tape, 1)) } else { None }
}

fn result_columns(tape: &Tape, least: u32) -> Vec<ResultColumn<'static, TestHeap>, TestHeap> {
    let mut columns = Vec::new_in(TestHeap);
    for _ in 0..least + below(tape, 3 - least + 1) {
        columns.push(match below(tape, 4) {
            0 => ResultColumn::Star { span: NOWHERE },
            1 => ResultColumn::TableStar { table: name(tape) },
            _ => {
                let expr = expr(tape, 1);
                let alias = if coin(tape) { Some(name(tape)) } else { None };
                ResultColumn::Expr { expr, alias }
            }
        });
    }
    columns
}

fn table_ref(tape: &Tape) -> TableRef<'static> {
    let table = name(tape);
    let alias = if coin(tape) { Some(name(tape)) } else { None };
    TableRef { table, alias }
}

fn select(tape: &Tape) -> Select<'static, TestHeap> {
    let distinct = coin(tape);
    let columns = result_columns(tape, 1);
    let from = if coin(tape) {
        let first = table_ref(tape);
        let mut joins = Vec::new_in(TestHeap);
        for _ in 0..below(tape, 3) {
            let kind = if coin(tape) { JoinKind::Inner } else { JoinKind::Left };
            joins.push(Join { kind, table: table_ref(tape), on: expr(tape, 1) });
        }
        Some(ast::From { first, joins })
    } else {
        None
    };
    let filter = maybe(tape);
    let group_by = exprs(tape, 0, 0, 2);
    let having = maybe(tape);
    let mut order_by = Vec::new_in(TestHeap);
    for _ in 0..below(tape, 3) {
        order_by.push(OrderTerm { expr: expr(tape, 1), descending: coin(tape) });
    }
    let limit = maybe(tape);
    // `offset` stands only after `limit`.
    let offset = if limit.is_some() { maybe(tape) } else { None };
    Select { distinct, columns, from, filter, group_by, having, order_by, limit, offset }
}

/// A statement of every form, with every node kind below it.
fn statement(tape: &Tape) -> Tree {
    match below(tape, 4) {
        0 => Statement::Select(select(tape)),
        1 => {
            let table = name(tape);
            let mut columns = Vec::new_in(TestHeap);
            for _ in 0..1 + below(tape, 3) {
                columns.push(name(tape));
            }
            let mut rows = Vec::new_in(TestHeap);
            for _ in 0..1 + below(tape, 2) {
                rows.push(exprs(tape, 0, 1, 3));
            }
            let returning = result_columns(tape, 0);
            Statement::Insert(Insert { table, columns, rows, returning })
        }
        2 => {
            let table = name(tape);
            let mut sets = Vec::new_in(TestHeap);
            for _ in 0..1 + below(tape, 2) {
                sets.push(Assignment { column: name(tape), value: expr(tape, 1) });
            }
            let filter = maybe(tape);
            let returning = result_columns(tape, 0);
            Statement::Update(Update { table, sets, filter, returning })
        }
        _ => {
            let table = name(tape);
            let filter = maybe(tape);
            let returning = result_columns(tape, 0);
            Statement::Delete(Delete { table, filter, returning })
        }
    }
}

// The oracle.

/// Spans of a parsed tree: each name's slices the text to the name as written (with its
/// quotes or `$`), and each expression's lies inside the one around it.
struct Spans<'t> {
    text: &'t str,
    wrong: Vec<String>,
}

impl Spans<'_> {
    fn slice(&mut self, span: Span, want: &str) {
        let start = usize::try_from(span.start).unwrap();
        let end = usize::try_from(span.end).unwrap();
        let got = self.text.get(start..end);
        if got != Some(want) {
            self.wrong.push(format!("{want:?}: span {span:?} slices {got:?}"));
        }
    }

    fn within(&mut self, inner: Span, outer: Span) {
        if !(outer.start <= inner.start && inner.start <= inner.end && inner.end <= outer.end) {
            self.wrong.push(format!("span {inner:?} is not inside {outer:?}"));
        }
    }

    fn name(&mut self, name: &Name<'_>, outer: Span) {
        self.within(name.span, outer);
        if name.quoted {
            let want = format!("\"{}\"", name.text);
            self.slice(name.span, &want);
        } else {
            self.slice(name.span, name.text);
        }
    }

    fn param(&mut self, name: &Name<'_>, outer: Span) {
        self.within(name.span, outer);
        let want = format!("${}", name.text);
        self.slice(name.span, &want);
    }

    fn expr(&mut self, expr: &Expr<'_, TestHeap>, outer: Span) {
        self.within(expr.span, outer);
        let at = expr.span;
        match &expr.kind {
            ExprKind::Null
            | ExprKind::Boolean(_)
            | ExprKind::Integer(_)
            | ExprKind::Real(_)
            | ExprKind::Text(_)
            | ExprKind::Blob(_) => {}
            ExprKind::Column { table, column } => {
                if let Some(table) = table {
                    self.name(table, at);
                }
                self.name(column, at);
            }
            ExprKind::Param(name) => self.param(name, at),
            ExprKind::Unary { operand, .. } | ExprKind::IsNull { operand, .. } => {
                self.expr(operand, at);
            }
            ExprKind::Chain { first, rest } => {
                self.expr(first, at);
                for link in rest {
                    self.expr(&link.operand, at);
                }
            }
            ExprKind::Compare { left, right, .. } => {
                self.expr(left, at);
                self.expr(right, at);
            }
            ExprKind::InList { operand, list, .. } => {
                self.expr(operand, at);
                for entry in list {
                    self.expr(entry, at);
                }
            }
            ExprKind::InParam { operand, list, .. } => {
                self.expr(operand, at);
                self.param(list, at);
            }
            ExprKind::Between { operand, low, high, .. } => {
                self.expr(operand, at);
                self.expr(low, at);
                self.expr(high, at);
            }
            ExprKind::Like { operand, pattern, .. } => {
                self.expr(operand, at);
                self.expr(pattern, at);
            }
            ExprKind::Case { operand, arms, otherwise } => {
                if let Some(operand) = operand {
                    self.expr(operand, at);
                }
                for arm in arms {
                    self.expr(&arm.when, at);
                    self.expr(&arm.then, at);
                }
                if let Some(otherwise) = otherwise {
                    self.expr(otherwise, at);
                }
            }
            ExprKind::Cast { operand, .. } => self.expr(operand, at),
            ExprKind::Call { function, args } => {
                self.name(function, at);
                if let CallArgs::List { args, .. } = args {
                    for arg in args {
                        self.expr(arg, at);
                    }
                }
            }
            // The subset's parser never makes one; the generator does not either.
            ExprKind::Analytic(_) => panic!("a query-grammar form in a subset tree at {at:?}"),
        }
    }

    fn result_columns(&mut self, columns: &[ResultColumn<'_, TestHeap>], whole: Span) {
        for column in columns {
            match column {
                ResultColumn::Star { span } => self.slice(*span, "*"),
                ResultColumn::TableStar { table } => self.name(table, whole),
                ResultColumn::Expr { expr, alias } => {
                    self.expr(expr, whole);
                    if let Some(alias) = alias {
                        self.name(alias, whole);
                    }
                }
            }
        }
    }

    fn table_ref(&mut self, table: &TableRef<'_>, whole: Span) {
        self.name(&table.table, whole);
        if let Some(alias) = &table.alias {
            self.name(alias, whole);
        }
    }

    fn option(&mut self, expr: Option<&Expr<'_, TestHeap>>, whole: Span) {
        if let Some(expr) = expr {
            self.expr(expr, whole);
        }
    }

    fn statement(&mut self, statement: &Statement<'_, TestHeap>) {
        let whole = Span { start: 0, end: u32::try_from(self.text.len()).unwrap() };
        match statement {
            Statement::Select(select) => {
                self.result_columns(&select.columns, whole);
                if let Some(from) = &select.from {
                    self.table_ref(&from.first, whole);
                    for join in &from.joins {
                        self.table_ref(&join.table, whole);
                        self.expr(&join.on, whole);
                    }
                }
                self.option(select.filter.as_ref(), whole);
                for expr in &select.group_by {
                    self.expr(expr, whole);
                }
                self.option(select.having.as_ref(), whole);
                for term in &select.order_by {
                    self.expr(&term.expr, whole);
                }
                self.option(select.limit.as_ref(), whole);
                self.option(select.offset.as_ref(), whole);
            }
            Statement::Insert(insert) => {
                self.name(&insert.table, whole);
                for column in &insert.columns {
                    self.name(column, whole);
                }
                for row in &insert.rows {
                    for expr in row {
                        self.expr(expr, whole);
                    }
                }
                self.result_columns(&insert.returning, whole);
            }
            Statement::Update(update) => {
                self.name(&update.table, whole);
                for set in &update.sets {
                    self.name(&set.column, whole);
                    self.expr(&set.value, whole);
                }
                self.option(update.filter.as_ref(), whole);
                self.result_columns(&update.returning, whole);
            }
            Statement::Delete(delete) => {
                self.name(&delete.table, whole);
                self.option(delete.filter.as_ref(), whole);
                self.result_columns(&delete.returning, whole);
            }
        }
    }
}

fn spans_hold(text: &str, tree: &Statement<'_, TestHeap>) -> Result<(), String> {
    let mut spans = Spans { text, wrong: Vec::new() };
    spans.statement(tree);
    if spans.wrong.is_empty() {
        Ok(())
    } else {
        Err(format!("spans of `{text}`: {}", spans.wrong.join("; ")))
    }
}

/// The printer's text of `tree`; `planted` uses the printer that drops parentheses.
fn printed(tree: &Statement<'_, TestHeap>, planted: bool) -> Result<String, String> {
    let mut text = String::new();
    let done = if planted {
        print::print_without_parentheses(tree, &mut text)
    } else {
        print::print(tree, &mut text)
    };
    done.map_err(|error| format!("the printer refused {tree:#?}: {error}"))?;
    Ok(text)
}

/// `tree` printed parses back to a tree the same as it, which prints to the same text, and
/// whose spans hold.
fn round_trip(tree: &Statement<'_, TestHeap>, planted: bool) -> Result<(), String> {
    let text = printed(tree, planted)?;
    let back = parse(&text, TestHeap).map_err(|error| format!("`{text}` does not parse: {error}"))?;
    if !same(&back, tree) {
        return Err(format!("`{text}` parses to another tree:\n{back:#?}\nnot\n{tree:#?}"));
    }
    let again = printed(&back, planted)?;
    if again != text {
        return Err(format!("`{text}` parsed and printed again is `{again}`"));
    }
    spans_hold(&text, &back)
}

/// The invariant: for every tree of the subset (every statement form and every expression
/// kind, four deep), `same(parse(print(s)), s)`; the reparsed tree prints to the same text;
/// and every name of the reparsed tree has a span that slices the text to the name as
/// written. `BLAZE_SIM_SEEDS=<n>` runs it longer.
#[test]
fn a_printed_tree_parses_back_to_itself() {
    blaze_sim::check(Config::cases(512), |tape| round_trip(&statement(tape), false));
}

/// Control: without its parentheses the printer's text depends on precedence, and the round
/// trip must fail for some generated tree within the same case count.
#[test]
fn the_oracle_catches_a_printer_that_drops_parentheses() {
    blaze_sim::control(Config::cases(512), false, true, "", |tape, planted| {
        round_trip(&statement(tape), planted).map_err(Broke::Oracle)
    });
}

/// Text parses or is refused, never panics; a refusal's span lies in the text and its message
/// is not empty; and a tree that parsed round-trips.
fn parses_or_is_refused(text: &str) {
    match parse(text, TestHeap) {
        Ok(tree) => {
            if let Err(why) = round_trip(&tree, false) {
                panic!("`{text}` parsed, but: {why}");
            }
            if let Err(why) = spans_hold(text, &tree) {
                panic!("{why}");
            }
        }
        Err(error) => {
            let message = format!("{error}");
            assert!(!message.is_empty(), "`{text}`: an empty message for {error:?}");
            let span = error.span;
            assert!(
                text.get(span.range()).is_some(),
                "`{text}`: span {span:?} of {error:?} is outside the text"
            );
        }
    }
}

#[test]
fn any_text_parses_or_is_refused_without_a_panic() {
    blaze_sim::check(Config::cases(1024), |tape| parses_or_is_refused(&tape.text(0..=64, "text")));
}

/// Pieces of the subset and of what it refuses, so random sequences reach deep into the
/// parser rather than stopping at the first byte.
const PIECES: &[&str] = &[
    "select",
    "insert",
    "into",
    "update",
    "set",
    "delete",
    "from",
    "where",
    "group",
    "by",
    "having",
    "order",
    "limit",
    "offset",
    "join",
    "left",
    "inner",
    "outer",
    "on",
    "as",
    "values",
    "returning",
    "and",
    "or",
    "not",
    "is",
    "null",
    "in",
    "between",
    "like",
    "case",
    "when",
    "then",
    "else",
    "end",
    "cast",
    "true",
    "false",
    "distinct",
    "asc",
    "desc",
    "a",
    "t",
    "\"q\"",
    "$p",
    "1",
    "2.5",
    "'s'",
    "x'0f'",
    "(",
    ")",
    ",",
    ".",
    ";",
    "*",
    "+",
    "-",
    "/",
    "%",
    "||",
    "=",
    "<>",
    "!=",
    "<",
    "<=",
    ">",
    ">=",
    "count",
    "integer",
    "?",
    "$1",
    "--",
    "\"",
];

#[test]
fn token_soup_parses_or_is_refused_without_a_panic() {
    blaze_sim::check(Config::cases(2048), |tape| {
        let picks = tape.vec(0..=24, "pieces", |tape| *tape.one_of(PIECES, "piece"));
        let mut text = String::from(if coin(tape) { "select " } else { "" });
        for piece in picks {
            text.push_str(piece);
            text.push(' ');
        }
        parses_or_is_refused(&text);
    });
}

// Named refusals: each its own kind, with a message quoting the token.

fn refused(text: &str) -> (SyntaxErrorKind<'_>, String) {
    match parse(text, TestHeap) {
        Ok(tree) => panic!("`{text}` parsed to {tree:?}"),
        Err(error) => {
            let message = format!("{error}");
            (error.kind, message)
        }
    }
}

#[track_caller]
fn refuses(text: &str, expected: fn(&SyntaxErrorKind<'_>) -> bool, token: &str) {
    let (kind, message) = refused(text);
    assert!(expected(&kind), "`{text}` was refused as {kind:?}");
    assert!(
        message.contains(token),
        "`{text}`: the message `{message}` does not quote {token}"
    );
}

#[test]
fn rejected_source_spans_cover_whole_characters() {
    for (sql, bad) in [("select 'é\0a'", "\0"), ("select \"a\0b\"", "\0"), ("select 𠀀", "𠀀")] {
        let Err(error) = parse(sql, TestHeap) else {
            panic!("accepted {sql:?}");
        };
        assert!(matches!(error.kind, SyntaxErrorKind::UnexpectedByte(_)));
        assert_eq!(sql.get(error.span.range()), Some(bad));
    }
}

#[test]
fn the_printer_refuses_nul_in_hand_built_literals_and_names() {
    for in_alias in [false, true] {
        let Ok(Statement::Select(mut select)) = parse("select 'x' as \"y\"", TestHeap) else {
            panic!("expected a select");
        };
        let Some(ResultColumn::Expr { expr, alias: Some(alias) }) = select.columns.first_mut() else {
            panic!("expected an aliased expression");
        };
        if in_alias {
            alias.text = "a\0b";
        } else {
            expr.kind = ExprKind::Text("a\0b");
        }
        assert!(print::print(&Statement::Select(select), &mut String::new()).is_err());
    }
}

#[test]
fn nested_ctes_and_exists_share_the_query_and_expression_budget() {
    // The innermost SELECT 1 costs two units for the query and one for its expression.
    // A WITH wrapper adds a query, EXISTS adds both a query and an expression.
    let remaining = 2 * MAX_DEPTH + 1 - 3;
    for (prefix, suffix, cost) in [
        ("with t as (", ") select 1", 2),
        ("select exists (", ")", 3),
    ] {
        let mut sql = String::from("select 1");
        for _ in 0..remaining / cost {
            sql = format!("{prefix}{sql}{suffix}");
        }
        assert!(parse_query(&sql, TestHeap).is_ok());
        let over = format!("{prefix}{sql}{suffix}");
        assert!(matches!(
            parse_query(&over, TestHeap),
            Err(error) if matches!(error.kind, SyntaxErrorKind::NestedTooDeeply)
        ));
    }
}

#[test]
fn analytic_joins_and_set_operations_share_a_depth_bound() {
    for suffix in [" cross join t", " union select 1"] {
        let mut sql = String::from("select 1 from t");
        for _ in 0..MAX_DEPTH {
            sql.push_str(suffix);
        }
        assert!(parse_query(&sql, TestHeap).is_ok());
        sql.push_str(" union select 1");
        let Err(error) = parse_query(&sql, TestHeap) else {
            panic!("accepted an excessively deep set tree");
        };
        assert!(matches!(error.kind, SyntaxErrorKind::NestedTooDeeply));
    }
}

#[test]
fn comments_are_refused() {
    refuses(
        "select 1 -- and the rest",
        |kind| matches!(kind, SyntaxErrorKind::Comment("--")),
        "`--`",
    );
    refuses("select /* a */ 1", |kind| matches!(kind, SyntaxErrorKind::Comment("/*")), "`/*`");
}

#[test]
fn a_keyword_as_a_name_is_refused_and_told_to_quote() {
    refuses(
        "select order from t",
        |kind| matches!(kind, SyntaxErrorKind::ReservedWord("order")),
        "`\"order\"`",
    );
    refuses(
        "select a from Select",
        |kind| matches!(kind, SyntaxErrorKind::ReservedWord("Select")),
        "`Select`",
    );
    refuses(
        "select a as from from t",
        |kind| matches!(kind, SyntaxErrorKind::ReservedWord("from")),
        "`from`",
    );
    refuses(
        "insert into t (a, end) values (1, 2)",
        |kind| matches!(kind, SyntaxErrorKind::ReservedWord("end")),
        "`end`",
    );
    assert!(parse("select \"order\" from \"select\"", TestHeap).is_ok());
}

#[test]
fn bad_quoted_names_are_refused() {
    refuses(
        "select \"a\"\"b\" from t",
        |kind| matches!(kind, SyntaxErrorKind::QuoteInName(_)),
        "\"a\"\"b\"",
    );
    refuses("select \"\" from t", |kind| matches!(kind, SyntaxErrorKind::EmptyName), "`\"\"`");
    refuses("select \"abc", |kind| matches!(kind, SyntaxErrorKind::UnterminatedName(_)), "\"abc");
}

#[test]
fn positional_and_foreign_parameters_are_refused_by_name() {
    let (kind, message) = refused("select * from person where id = $1");
    assert!(matches!(kind, SyntaxErrorKind::NumberedDollarParameter("$1")), "{kind:?}");
    assert_eq!(
        message,
        "positional parameter `$1` at byte 32: parameters are named, write `$name`"
    );
    refuses("select ?", |kind| matches!(kind, SyntaxErrorKind::AnonymousParameter("?")), "`?`");
    refuses(
        "select ?1",
        |kind| matches!(kind, SyntaxErrorKind::NumberedQuestionParameter("?1")),
        "`?1`",
    );
    refuses(
        "select :name",
        |kind| matches!(kind, SyntaxErrorKind::ColonParameter(":name")),
        "`:name`",
    );
    refuses(
        "select @name",
        |kind| matches!(kind, SyntaxErrorKind::AtParameter("@name")),
        "`@name`",
    );
    refuses("select $", |kind| matches!(kind, SyntaxErrorKind::NamelessParameter), "`$`");
}

#[test]
fn numbers_out_of_range_or_malformed_are_refused() {
    refuses(
        "select 18446744073709551616",
        |kind| matches!(kind, SyntaxErrorKind::IntegerTooLarge("18446744073709551616")),
        "18446744073709551616",
    );
    refuses(
        "select 1e400",
        |kind| matches!(kind, SyntaxErrorKind::RealNotFinite("1e400")),
        "1e400",
    );
    refuses("select 12ab", |kind| matches!(kind, SyntaxErrorKind::MalformedNumber("12ab")), "12ab");
    refuses("select 1e", |kind| matches!(kind, SyntaxErrorKind::MalformedNumber("1e")), "1e");
    refuses(
        "select 1.2.3",
        |kind| matches!(kind, SyntaxErrorKind::MalformedNumber("1.2.3")),
        "1.2.3",
    );

    let Ok(Statement::Select(select)) =
        parse("select 18446744073709551615, 1.5, 1e300, 2.5e-3", TestHeap)
    else {
        panic!("the literals did not parse");
    };
    let values: Vec<String> = select
        .columns
        .iter()
        .map(|column| match column {
            ResultColumn::Expr { expr, .. } => format!("{:?}", expr.kind),
            other => format!("{other:?}"),
        })
        .collect();
    assert_eq!(
        values,
        ["Integer(18446744073709551615)", "Real(1.5)", "Real(1e300)", "Real(0.0025)"]
    );
}

#[test]
fn bad_text_and_blob_literals_are_refused() {
    refuses("select 'abc", |kind| matches!(kind, SyntaxErrorKind::UnterminatedText(_)), "'abc");
    refuses("select x'abc'", |kind| matches!(kind, SyntaxErrorKind::BlobOddDigits(_)), "x'abc'");
    refuses("select x'zz'", |kind| matches!(kind, SyntaxErrorKind::BlobNotHex(_)), "x'zz'");
    refuses("select x'ab", |kind| matches!(kind, SyntaxErrorKind::UnterminatedBlob(_)), "x'ab");

    let Ok(Statement::Select(select)) = parse("select 'it''s', X'0aFF'", TestHeap) else {
        panic!("the literals did not parse");
    };
    let kinds: Vec<String> = select
        .columns
        .iter()
        .map(|column| match column {
            ResultColumn::Expr { expr, .. } => format!("{:?}", expr.kind),
            other => format!("{other:?}"),
        })
        .collect();
    assert_eq!(kinds, ["Text(\"it''s\")", "Blob(\"0aFF\")"]);
}

#[test]
fn a_byte_outside_the_subset_is_refused_by_name() {
    refuses("select #", |kind| matches!(kind, SyntaxErrorKind::UnexpectedByte(b'#')), "`#`");
    refuses("select a | b", |kind| matches!(kind, SyntaxErrorKind::UnexpectedByte(b'|')), "`|`");
    refuses("select é", |kind| matches!(kind, SyntaxErrorKind::UnexpectedByte(0xC3)), "\\xC3");
    refuses("select \u{1}", |kind| matches!(kind, SyntaxErrorKind::UnexpectedByte(1)), "\\x01");
}

#[test]
fn a_second_statement_is_refused() {
    refuses(
        "select 1; select 2",
        |kind| matches!(kind, SyntaxErrorKind::SecondStatement("select")),
        "second statement",
    );
    refuses("select 1;;", |kind| matches!(kind, SyntaxErrorKind::SecondStatement(";")), "`;`");
    assert!(parse("select 1;", TestHeap).is_ok());
    assert!(parse("select 1 ; ", TestHeap).is_ok());
}

#[test]
fn comparisons_do_not_chain() {
    refuses(
        "select a = b = c",
        |kind| matches!(kind, SyntaxErrorKind::ChainedComparison("=")),
        "parenthesize",
    );
    refuses(
        "select a < b is null",
        |kind| matches!(kind, SyntaxErrorKind::ChainedComparison("is")),
        "`is`",
    );
    refuses(
        "select a like b not in (1)",
        |kind| matches!(kind, SyntaxErrorKind::ChainedComparison("not")),
        "`not`",
    );
    assert!(parse("select (a = b) = c", TestHeap).is_ok());
}

#[test]
fn parentheses_past_the_bound_are_refused() {
    let parens = format!("select {}1{}", "(".repeat(300), ")".repeat(300));
    refuses(&parens, |kind| matches!(kind, SyntaxErrorKind::NestedTooDeeply), "nested too deeply");
}

#[test]
fn a_long_run_of_not_is_refused() {
    let nots = format!("select {}a", "not ".repeat(100_000));
    refuses(&nots, |kind| matches!(kind, SyntaxErrorKind::NestedTooDeeply), "nested too deeply");
}

#[test]
fn a_long_run_of_negation_is_refused() {
    let negations = format!("select {}1", "- ".repeat(100_000));
    refuses(
        &negations,
        |kind| matches!(kind, SyntaxErrorKind::NestedTooDeeply),
        "nested too deeply",
    );
}

/// The texts of the long chains: 20,000 `and`-ed comparisons, and 20,000 additions.
fn long_chains() -> [String; 2] {
    let mut ands = String::from("select a = 1");
    let mut sums = String::from("select 1");
    for _ in 0..20_000 {
        ands.push_str(" and a = 1");
        sums.push_str(" + 1");
    }
    [ands, sums]
}

/// A chain's length costs no nesting: a chain is one level above its deepest operand however
/// long it is, and the parser, printer and [`same`] take its links in a loop.
#[test]
fn a_long_chain_costs_no_nesting() {
    for text in long_chains() {
        let tree = parse(&text, TestHeap).unwrap_or_else(|error| panic!("{error}"));
        let Statement::Select(select) = &tree else {
            panic!("a long chain parsed as another statement");
        };
        let Some(ResultColumn::Expr { expr, .. }) = select.columns.first() else {
            panic!("a long chain is not a column");
        };
        let ExprKind::Chain { rest, .. } = &expr.kind else {
            panic!("a long chain parsed as {:?}", expr.kind);
        };
        assert_eq!(rest.len(), 20_000, "a long chain is not one chain");
        if let Err(why) = round_trip(&tree, false) {
            panic!("{why}");
        }
    }
}

/// A run of one level's operators is one flat chain, in order; a looser operator starts a
/// chain over it, a tighter one is an operand of it, and parentheses keep a chain inside
/// another, never flattened.
#[test]
fn a_run_of_one_level_is_one_chain() {
    fn links(text: &str) -> (bool, Vec<ChainOp>) {
        let tree = parse(text, TestHeap).unwrap_or_else(|error| panic!("`{text}`: {error}"));
        let Statement::Select(select) = &tree else {
            panic!("`{text}` is not a select");
        };
        let Some(ResultColumn::Expr { expr, .. }) = select.columns.first() else {
            panic!("`{text}` has no expression column");
        };
        let ExprKind::Chain { first, rest } = &expr.kind else {
            panic!("`{text}` is not a chain: {:?}", expr.kind);
        };
        let first_is_chain = matches!(first.kind, ExprKind::Chain { .. });
        (first_is_chain, rest.iter().map(|link| link.op).collect())
    }
    assert_eq!(links("select a - b + c"), (false, Vec::from([ChainOp::Sub, ChainOp::Add])));
    assert_eq!(links("select a or b or c"), (false, Vec::from([ChainOp::Or, ChainOp::Or])));
    assert_eq!(links("select a + b * c - d"), (false, Vec::from([ChainOp::Add, ChainOp::Sub])));
    assert_eq!(links("select a * b + c"), (true, Vec::from([ChainOp::Add])));
    assert_eq!(links("select (a + b) + c"), (true, Vec::from([ChainOp::Add])));
    assert_eq!(links("select a = b and c"), (false, Vec::from([ChainOp::And])));
}

/// Text longer than [`TEXT_MOST`] is refused before it is lexed, naming its length and the
/// bound; text of exactly [`TEXT_MOST`] bytes is taken.
#[test]
fn text_over_text_most_is_refused() {
    let long = format!("select 1{}", " ".repeat(TEXT_MOST - "select 1".len() + 1));
    let (kind, message) = refused(&long);
    assert!(
        matches!(kind, SyntaxErrorKind::TextTooLong { bytes } if bytes == TEXT_MOST + 1),
        "{kind:?}"
    );
    let bytes = (TEXT_MOST + 1).to_string();
    let most = TEXT_MOST.to_string();
    assert!(message.contains(&bytes) && message.contains(&most), "{message}");
    assert!(parse(&long[..TEXT_MOST], TestHeap).is_ok());
    assert!(parse_query(&long[..TEXT_MOST], TestHeap).is_ok());
    assert!(parse_script(&long[..TEXT_MOST], TestHeap).is_ok());
    assert!(matches!(
        parse_query(&long, TestHeap),
        Err(error) if matches!(error.kind, SyntaxErrorKind::TextTooLong { .. })
    ));
    assert!(matches!(
        parse_script(&long, TestHeap),
        Err(error) if matches!(error.kind, SyntaxErrorKind::TextTooLong { .. })
    ));
}

#[test]
fn script_token_limit_counts_separators_but_skips_comments_and_eof() {
    let mut text = format!("select 1{} /* done */", ";".repeat(MAX_TOKENS - 2));
    assert!(parse_script(&text, TestHeap).is_ok());
    text.push(';');
    assert!(matches!(
        parse_script(&text, TestHeap),
        Err(error) if matches!(error.kind, SyntaxErrorKind::TooManyTokens)
            && text.get(error.span.range()) == Some(";")
    ));
}

#[test]
fn script_statement_limit_counts_only_nonempty_statements() {
    let mut text = "select 1;;".repeat(MAX_STATEMENTS);
    assert!(matches!(parse_script(&text, TestHeap), Ok(items) if items.len() == MAX_STATEMENTS));
    text.push_str("select 2");
    assert!(matches!(
        parse_script(&text, TestHeap),
        Err(error) if matches!(error.kind, SyntaxErrorKind::TooManyStatements)
            && text.get(error.span.range()) == Some("select")
    ));
}

/// Texts of trees exactly [`MAX_DEPTH`] deep, one of each way of nesting: chains inside
/// parentheses inside chains, prefix runs, `-(` (two calls of the parser's recursion per
/// level, its worst case) and `case` inside `case`.
fn texts_at_the_bound() -> [String; 5] {
    let depth = usize::try_from(MAX_DEPTH).unwrap() - 1;
    let mut cases = String::from("1");
    let mut sums = String::from("1");
    for _ in 0..depth {
        cases = format!("case when {cases} then 1 end");
        sums = format!("1 + ({sums})");
    }
    [
        format!("select {sums}"),
        format!("select {}1", "- ".repeat(depth)),
        format!("select {}a", "not ".repeat(depth)),
        format!("select {}1{}", "-(".repeat(depth), ")".repeat(depth)),
        format!("select {cases}"),
    ]
}

/// The deepest trees the parser takes print to text it takes again, though the printer
/// parenthesizes every level.
#[test]
fn a_tree_as_deep_as_the_bound_round_trips() {
    for text in texts_at_the_bound() {
        let tree = parse(&text, TestHeap).unwrap_or_else(|error| panic!("{error}"));
        if let Err(why) = round_trip(&tree, false) {
            panic!("{why}");
        }
    }
}

#[cfg(target_thread_local)]
/// Parsing, printing, reparsing and comparing each statement at [`MAX_DEPTH`] and each
/// long chain must fit [`crate::parse::STACK_MOST`]. Drop glue does not call the probe.
#[test]
fn a_tree_at_the_bound_uses_at_most_stack_most() {
    let nested = ["nested-sums", "negations", "nots", "neg-parens", "cases"]
        .into_iter()
        .zip(texts_at_the_bound());
    let flat = ["long-and", "long-sum"].into_iter().zip(long_chains());
    let mut failures = Vec::new();
    for (name, text) in nested.chain(flat) {
        let tree = stack::measure(&mut failures, name, "parse", || parse(&text, TestHeap))
            .unwrap_or_else(|error| panic!("{name}: the text did not parse: {error}"));
        let mut printed = String::new();
        stack::measure(&mut failures, name, "print", || print::print(&tree, &mut printed))
            .unwrap_or_else(|error| panic!("{name}: the tree did not print: {error}"));
        let back = stack::measure(&mut failures, name, "reparse", || parse(&printed, TestHeap))
            .unwrap_or_else(|error| panic!("{name}: the printed text did not parse: {error}"));
        assert!(
            stack::measure(&mut failures, name, "same", || same(&back, &tree)),
            "{name}: the printed text reads back as another tree"
        );
    }
    assert!(failures.is_empty(), "{}", failures.join("; "));
}

#[test]
fn other_refusals_name_the_token() {
    refuses("select a in ()", |kind| matches!(kind, SyntaxErrorKind::EmptyInList), "`in ()`");
    refuses(
        "select cast(a as varchar)",
        |kind| matches!(kind, SyntaxErrorKind::UnknownCastType("varchar")),
        "`varchar`",
    );
    refuses(
        "select a from t offset 1",
        |kind| matches!(kind, SyntaxErrorKind::OffsetWithoutLimit),
        "`offset`",
    );
    refuses(
        "select a b from t",
        |kind| matches!(kind, SyntaxErrorKind::Expected { found: "b", .. }),
        "`b`",
    );
    refuses(
        "insert into t values (1)",
        |kind| matches!(kind, SyntaxErrorKind::Expected { found: "values", .. }),
        "`values`",
    );
    refuses(
        "select",
        |kind| matches!(kind, SyntaxErrorKind::Expected { found: "", .. }),
        "the end of the text",
    );
    refuses("", |kind| matches!(kind, SyntaxErrorKind::Expected { found: "", .. }), "a statement");
    refuses(
        "select case end",
        |kind| matches!(kind, SyntaxErrorKind::Expected { found: "end", .. }),
        "`when`",
    );
}

// Accepted spellings and precedence.

fn same_text(a: &str, b: &str) -> bool {
    fn parsed(text: &str) -> Statement<'_, TestHeap> {
        parse(text, TestHeap).unwrap_or_else(|error| panic!("`{text}`: {error}"))
    }
    same(&parsed(a), &parsed(b))
}

#[test]
fn spellings_of_one_statement_are_one_tree() {
    for (a, b) in [
        ("SELECT A FROM T WHERE B IS NOT NULL", "select a from t where b is not null"),
        ("select * from a join b on x", "select * from a inner join b on x"),
        ("select * from a left join b on x", "select * from a left outer join b on x"),
        ("select * from t as u", "select * from t u"),
        ("select a from t where a <> 1", "select a from t where a != 1"),
        ("select a from t order by a asc", "select a from t order by a"),
        ("select 1;", "select 1"),
        ("select x'AB'", "select x'ab'"),
        ("select ((a))", "select a"),
    ] {
        assert!(same_text(a, b), "`{a}` and `{b}` differ");
    }
    for (a, b) in [
        ("select \"A\"", "select a"),
        ("select \"a\"", "select \"A\""),
        ("select $a", "select $A"),
        ("select a in $p", "select a in ($p)"),
        ("select a is null", "select a is (null)"),
        // A chain is flat; parentheses keep a chain inside another.
        ("select a - b - c", "select (a - b) - c"),
        ("select a or b or c", "select (a or b) or c"),
        ("select a + b", "select a - b"),
        ("select a from t order by a desc", "select a from t order by a"),
    ] {
        assert!(!same_text(a, b), "`{a}` and `{b}` are one tree");
    }
}

#[test]
fn precedence_is_the_documented_one() {
    for (a, b) in [
        (
            "select a or b and not c = d + e * f || g",
            "select a or (b and (not (c = (d + (e * (f || g))))))",
        ),
        ("select - a || b", "select (-a) || b"),
        ("select a between 1 and 2 and b", "select (a between 1 and 2) and b"),
        ("select a between b + 1 and c * 2", "select a between (b + 1) and (c * 2)"),
        ("select not a in (1, 2)", "select not (a in (1, 2))"),
        ("select a is not b + 1", "select a is not (b + 1)"),
        ("select a not like b || 'x'", "select a not like (b || 'x')"),
    ] {
        assert!(same_text(a, b), "`{a}` is not `{b}`");
    }
}

#[test]
fn every_name_span_slices_the_name_as_written() {
    for text in [
        "select \"T\".*, t.\"Col\" as \"X y\", count(*), $p from \"order\" as o left outer join u \
         on o.id = u.id where a in $list and b not in ($q, 1) group by a order by a desc limit $n \
         offset 2",
        "insert into \"T\" (a, \"b\") values ($a, 1), (2, $b) returning *",
        "update t set \"a\" = $x where b is not null returning a as \"A\"",
        "delete from t where cast($c as integer) = (1) returning t.*",
        "select CASE $k WHEN 1 THEN Upper(\"N\") ELSE -x END from T",
    ] {
        let tree = parse(text, TestHeap).unwrap_or_else(|error| panic!("`{text}`: {error}"));
        if let Err(why) = spans_hold(text, &tree) {
            panic!("{why}");
        }
    }
}
