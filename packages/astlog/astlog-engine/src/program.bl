//! The rule language: S-expressions lowered into a checked [`Program`] over a fact source's atoms.
//!
//! Three top-level forms:
//!
//! ```text
//! (rule (name vars...) body-atom...)
//! (rewrite name body-atom... action...)
//! (lint relation-name <error|warning> "message template")
//! ```
//!
//! A body atom is a builtin (`text`, `parent`, ...), an atom of the fact source ([`Language`]), a
//! rule-defined relation, `(not (relation args...))` or `(count c (relation args...))`. Arguments
//! are variables (bare atoms), integers (bare numbers) or text (strings). Actions are
//! `(replace v "t")`, `(delete v)`, `(insert-before v "t")`, `(insert-after v "t")` and whatever
//! the source adds. Templates splice bound variables in the source's [`TemplateSyntax`].

use alloc::alloc::Global;
use alloc::{borrow::ToOwned, format, string::String, string::ToString, vec, vec::Vec};
use core::fmt;

use blaze_script::regex;

use blaze_hash::{HashMap, HashSet};

use crate::error::Error;
use crate::sexpr::{self, Sexpr};

/// What a fact source adds to the language: its atoms, its actions and its template syntax.
pub trait Language {
    /// A parsed source atom (a tree-sitter query, a code pattern, a semantic relation).
    type Atom: fmt::Debug;
    /// A parsed source action (a rename through the front end).
    type Action: fmt::Debug;
    /// The source's own failures, carried by [`Error::Source`].
    type Error: core::error::Error + 'static;

    /// How templates splice variables in this source's rules files.
    const TEMPLATE: TemplateSyntax;

    /// Whether `name` is one of this source's atoms or actions, so no rule head may take it.
    fn claims(name: &str) -> bool;

    /// `(head args...)` as one of this source's atoms, or `None` when `head` is not one.
    ///
    /// # Errors
    ///
    /// A malformed atom of this source, named by its line.
    fn parse_atom(
        head: &str,
        args: &[Sexpr],
        line: usize,
    ) -> Result<Option<Parsed<Self::Atom>>, Error<Self::Error>>;

    /// `(head args...)` as one of this source's rewrite actions, or `None`.
    ///
    /// # Errors
    ///
    /// A malformed action of this source, named by its line.
    fn parse_action(
        head: &str,
        args: &[Sexpr],
        line: usize,
    ) -> Result<Option<Parsed<Self::Action>>, Error<Self::Error>>;
}

/// A source atom or action as its [`Language`] parsed it: the value, its argument terms in column
/// order, and the columns that must be bound by atoms to its left.
#[derive(Debug)]
pub struct Parsed<A> {
    pub value: A,
    pub args: Vec<Term>,
    pub needs: Needs,
}

/// Which arguments a source atom is demand-driven on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Needs {
    Nothing,
    /// Every listed column bound.
    All(&'static [usize]),
    /// At least one listed column bound.
    Any(&'static [usize]),
}

/// How a template marks a variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateSyntax {
    /// `{var}`; `{{` and `}}` are literal braces (tree-sitter rules).
    Braces,
    /// `$var`, `${var}` or `$$$var`; `$$` is a literal `$` (Rust code patterns, where braces are
    /// code).
    Dollar,
}

/// The builtins every source has: name, arity, and the arguments that must be bound.
pub(crate) const BUILTINS: &[(&str, usize, &[usize])] = &[
    ("ancestor", 2, &[1]),
    ("parent", 2, &[1]),
    ("precedes", 2, &[0, 1]),
    ("text", 2, &[0]),
    ("kind", 2, &[0]),
    ("same-text", 2, &[0, 1]),
    ("same-file", 2, &[0, 1]),
    ("file-path", 2, &[0]),
    ("text-match", 2, &[0, 1]),
    // Two or more: the text, the pattern, then one variable per capture group.
    ("text-capture", 2, &[0, 1]),
    ("text-replace", 4, &[0, 1, 2]),
    ("case", 3, &[0, 1]),
    ("misgrouped-digits", 2, &[0]),
    ("lt", 2, &[0, 1]),
    ("le", 2, &[0, 1]),
];

/// The actions every source has.
const TEXT_ACTIONS: &[&str] = &["replace", "delete", "insert-before", "insert-after"];

/// A list S-expression destructured into its head atom and remaining items.
type ListForm<'a> = (&'a str, &'a [Sexpr]);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Var(String),
    Text(String),
    Int(i64),
}

#[derive(Debug)]
pub struct AppAtom {
    pub name: String,
    pub args: Vec<Term>,
    pub line: usize,
    /// The compiled pattern of a builtin in [`REGEX_BUILTINS`], compiled once at load.
    pub regex: Option<regex::Regex>,
}

/// The builtins whose second argument is a regex, which must be a string literal.
pub(crate) const REGEX_BUILTINS: &[&str] = &["text-match", "text-capture", "text-replace"];

/// The identifier styles `case` writes.
pub(crate) const CASES: &[&str] = &["snake", "camel", "pascal", "upper-snake", "kebab"];

/// The builtins whose arity is a least: `text-capture` binds one variable per capture group.
const VARIADIC: &[&str] = &["text-capture"];

/// The most instructions one compiled regex may have. The matcher (`blaze_script::regex`) runs
/// in time linear in the text and holds a thread per instruction; this bounds the memory a rules
/// file's pattern takes.
pub(crate) const MAX_REGEX_INSTRUCTIONS: usize = 1 << 14;

// A tiny counted repeat can consume the full per-pattern instruction allowance.
const MAX_REGEXES: usize = 128;
const MAX_REGEX_BYTES: usize = 16 * 1024;
const MAX_TEMPLATE_BYTES: usize = 64 * 1024;
const MAX_BODY_ATOMS: usize = 128;
const MAX_ACTIONS: usize = 128;
const MAX_COLUMNS: usize = 128;
const MAX_EDGE_VISITS: usize = 4_000_000;

/// `pattern` compiled within [`MAX_REGEX_INSTRUCTIONS`].
///
/// # Errors
///
/// [`Error::Regex`] naming the line and the builtin, for a pattern that does not compile or is
/// past the size limit.
fn compile_regex<S: core::error::Error + 'static>(
    name: &str,
    pattern: &str,
    line: usize,
) -> Result<regex::Regex, Error<S>> {
    if pattern.len() > MAX_REGEX_BYTES {
        return Err(Error::Dsl { line, message: format!("regex exceeds {MAX_REGEX_BYTES} bytes") });
    }
    regex::Regex::with_limit(pattern, MAX_REGEX_INSTRUCTIONS)
        .map_err(|source| Error::Regex {
            line,
            name: name.to_owned(),
            pattern: pattern.to_owned(),
            source,
        })
}

#[derive(Debug)]
pub struct SourceAtom<A> {
    pub name: String,
    pub value: A,
    pub args: Vec<Term>,
    pub needs: Needs,
    pub line: usize,
}

/// `(count c (relation args...))`: `c` is the number of rows of a lower-stratum relation that
/// agree with the arguments already bound; the others are local to the count.
#[derive(Debug)]
pub struct CountAtom {
    pub result: Term,
    pub inner: AppAtom,
    pub line: usize,
}

#[derive(Debug)]
pub enum BodyAtom<A> {
    Source(SourceAtom<A>),
    App(AppAtom),
    /// `(not (relation args...))`: succeeds for a binding iff no row of the named relation
    /// unifies with it. Stratified: the negated relation is computed in a lower stratum, so its
    /// rows are final before the negation runs.
    Negation(AppAtom),
    /// `(not (source-atom args...))`: succeeds for a binding iff the source gives no row for
    /// it. Every argument is bound by then, so it is a filter and needs no stratum.
    NegatedSource(SourceAtom<A>),
    Count(CountAtom),
}

#[derive(Debug)]
pub struct Rule<A> {
    pub name: String,
    pub head_vars: Vec<String>,
    pub body: Vec<BodyAtom<A>>,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Segment {
    Lit(String),
    Var(String),
}

#[derive(Debug)]
pub struct Template {
    pub segments: Vec<Segment>,
    pub line: usize,
}

/// Which text edit a [`TextAction`] makes at its target node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TextKind {
    Replace,
    Delete,
    InsertBefore,
    InsertAfter,
}

#[derive(Debug)]
pub struct TextAction {
    pub kind: TextKind,
    pub target: String,
    /// Empty for [`TextKind::Delete`].
    pub template: Template,
    pub line: usize,
}

#[derive(Debug)]
pub struct SourceAction<X> {
    pub name: String,
    pub value: X,
    pub args: Vec<Term>,
    pub line: usize,
}

#[derive(Debug)]
pub enum Action<X> {
    Text(TextAction),
    Source(SourceAction<X>),
}

#[derive(Debug)]
pub struct Rewrite<A, X> {
    pub name: String,
    pub body: Vec<BodyAtom<A>>,
    pub actions: Vec<Action<X>>,
    pub line: usize,
}

/// Severity of a lint declaration: errors gate a scan's exit code, warnings report without
/// failing (unless promoted).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
        }
    }
}

/// A `(lint relation severity "message")` declaration: every row the named relation derives
/// becomes a finding rendered through the message template.
#[derive(Debug)]
pub struct Lint {
    pub relation: String,
    pub severity: Severity,
    pub message: Template,
    pub line: usize,
}

pub struct Program<L: Language> {
    pub rules: Vec<Rule<L::Atom>>,
    pub rewrites: Vec<Rewrite<L::Atom, L::Action>>,
    pub lints: Vec<Lint>,
}

impl<L: Language> fmt::Debug for Program<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Program")
            .field("rules", &self.rules)
            .field("rewrites", &self.rewrites)
            .field("lints", &self.lints)
            .finish()
    }
}

type LError<L> = Error<<L as Language>::Error>;

impl<L: Language> Program<L> {
    /// Parse and check a rules file.
    ///
    /// # Errors
    ///
    /// [`Error::Dsl`] for malformed forms; [`Error::UnknownRelation`] / [`Error::ArityMismatch`]
    /// for applications that resolve to nothing; [`Error::UnboundBuiltinArg`],
    /// [`Error::UnboundSourceArg`], [`Error::UnsafeNegation`], [`Error::UnboundHeadVar`] and
    /// [`Error::TemplateVar`] when a variable is not bound where it is used;
    /// [`Error::LintSeverity`] / [`Error::LintVar`] for a malformed lint;
    /// [`Error::UnstratifiableProgram`] for negation through recursion; and the source's own
    /// errors for its atoms.
    pub fn parse(src: &str) -> Result<Self, LError<L>> {
        let forms = sexpr::parse(src)?;
        let mut rules = Vec::new();
        let mut rewrites = Vec::new();
        let mut lints = Vec::new();
        let mut regexes = MAX_REGEXES;
        for form in forms {
            let (head, items) = expect_list(&form, "top-level form")?;
            match head {
                "rule" => rules.push(parse_rule::<L>(items, form.line(), &mut regexes)?),
                "rewrite" => rewrites.push(parse_rewrite::<L>(items, form.line(), &mut regexes)?),
                "lint" => lints.push(parse_lint::<L>(items, form.line())?),
                other => {
                    return Err(Error::Dsl {
                        line: form.line(),
                        message: format!(
                            "expected (rule ...), (rewrite ...), or (lint ...), got `{other}`"
                        ),
                    });
                }
            }
        }
        let program = Self { rules, rewrites, lints };
        program.check()?;
        Ok(program)
    }

    /// Arity of each defined relation, taken from its first rule head.
    #[must_use]
    pub fn arities(&self) -> HashMap<&str, usize, Global> {
        let mut arities = HashMap::new_in(Global);
        for rule in &self.rules {
            arities.entry(rule.name.as_str()).or_insert(rule.head_vars.len());
        }
        arities
    }

    fn check(&self) -> Result<(), LError<L>> {
        let arities = self.arities();
        for rule in &self.rules {
            if builtin(&rule.name).is_some() || L::claims(&rule.name) || is_form(&rule.name) {
                return Err(Error::Dsl {
                    line: rule.line,
                    message: format!("rule head `{}` shadows a builtin", rule.name),
                });
            }
            let expected = arities.get(rule.name.as_str()).copied();
            if expected != Some(rule.head_vars.len()) {
                return Err(Error::ArityMismatch {
                    name: rule.name.clone(),
                    expected: expected.unwrap_or(rule.head_vars.len()),
                    got: rule.head_vars.len(),
                    line: rule.line,
                });
            }
            check_atoms(&rule.body, &arities)?;
            let bound = check_modes(&rule.body)?;
            for var in &rule.head_vars {
                if !bound.contains(var.as_str()) {
                    return Err(Error::UnboundHeadVar { line: rule.line, var: var.clone() });
                }
            }
        }
        for rewrite in &self.rewrites {
            check_atoms(&rewrite.body, &arities)?;
            let bound = check_modes(&rewrite.body)?;
            for action in &rewrite.actions {
                check_action(action, &bound)?;
            }
        }
        if !self.lints.is_empty() {
            let mut heads = HashMap::new_in(Global);
            for rule in &self.rules {
                heads.entry(rule.name.as_str()).or_insert(rule.head_vars.as_slice());
            }
            for lint in &self.lints {
                let columns = heads.get(lint.relation.as_str()).ok_or_else(|| {
                    Error::UnknownRelation { name: lint.relation.clone(), line: lint.line }
                })?;
                Self::check_lint(lint, columns)?;
            }
        }
        // Reject negation through recursion: the stratification must exist.
        self.strata()?;
        Ok(())
    }

    /// Rules grouped into strata: every relation a rule negates or counts is computed in an
    /// earlier stratum, so negation and count always read a final relation. Returns rule indices
    /// grouped by ascending stratum.
    ///
    /// # Errors
    ///
    /// [`Error::UnstratifiableProgram`] if a relation depends on itself through a negation or a
    /// count, naming the relations on that cycle. An unchecked dependency can also produce
    /// [`Error::UnknownRelation`]. [`Error::Dsl`] on level overflow and [`Error::Limit`] on work exhaustion.
    pub fn strata(&self) -> Result<Vec<Vec<usize>>, LError<L>> {
        let edges = self.edges();
        // Relax stratum levels: a positive edge a->b needs level(a) >= level(b); a negative edge
        // needs level(a) > level(b). A negative edge inside a cycle forces unbounded growth, so
        // if anything still changes after one pass per relation the program is unstratifiable.
        let mut level: HashMap<&str, usize, Global> =
            self.rules.iter().map(|r| (r.name.as_str(), 0)).collect();
        let passes = level.len();
        let mut remaining = MAX_EDGE_VISITS;
        let unknown = |head: &str, name: &str| Error::<L::Error>::UnknownRelation {
            name: name.to_owned(),
            line: self.rules.iter().find(|r| r.name == head).map_or(0, |r| r.line),
        };
        for pass in 0..=passes {
            remaining = remaining.checked_sub(edges.len()).ok_or_else(|| Error::Limit {
                line: self.rules.first().map_or(1, |rule| rule.line),
                resource: "stratification edge visits",
                cap: MAX_EDGE_VISITS,
            })?;
            let mut grew: Option<&str> = None;
            for &(a, b, negative) in &edges {
                let need = level
                    .get(b)
                    .ok_or_else(|| unknown(a, b))?
                    .checked_add(usize::from(negative))
                    .ok_or_else(|| Error::Dsl {
                        line: self.rules.iter().find(|r| r.name == a).map_or(0, |r| r.line),
                        message: format!("stratum overflow for `{a}`"),
                    })?;
                if *level.get(a).ok_or_else(|| unknown(a, a))? < need {
                    level.insert(a, need);
                    grew = Some(a);
                }
            }
            match grew {
                None => break,
                Some(name) if pass == passes => {
                    let line = self.rules.iter().find(|r| r.name == name).map_or(0, |r| r.line);
                    let cycle = negative_cycle(&edges, remaining)
                        .ok_or(Error::Limit {
                            line,
                            resource: "stratification edge visits",
                            cap: MAX_EDGE_VISITS,
                        })?
                        .join(", ");
                    return Err(Error::UnstratifiableProgram { cycle, line });
                }
                Some(_) => {}
            }
        }
        let max_level = level.values().copied().max().unwrap_or(0);
        // After convergence every stratum is bounded by the number of relations.
        let mut strata = (0..=max_level).map(|_| Vec::new()).collect::<Vec<_>>();
        for (index, rule) in self.rules.iter().enumerate() {
            let group = level
                .get(rule.name.as_str())
                .and_then(|&n| strata.get_mut(n))
                .ok_or_else(|| unknown(&rule.name, &rule.name))?;
            group.push(index);
        }
        Ok(strata)
    }

    /// Relation dependency edges (head relation -> referenced relation), flagged when they pass
    /// through `(not ...)` or `(count ...)`.
    fn edges(&self) -> Vec<(&str, &str, bool)> {
        let mut edges = Vec::new();
        for rule in &self.rules {
            for atom in &rule.body {
                match atom {
                    BodyAtom::App(app) if builtin(&app.name).is_none() => {
                        edges.push((rule.name.as_str(), app.name.as_str(), false));
                    }
                    BodyAtom::Negation(neg) if builtin(&neg.name).is_none() => {
                        edges.push((&rule.name, &neg.name, true));
                    }
                    BodyAtom::Count(count) => edges.push((&rule.name, &count.inner.name, true)),
                    BodyAtom::App(_)
                    | BodyAtom::Negation(_)
                    | BodyAtom::Source(_)
                    | BodyAtom::NegatedSource(_) => {}
                }
            }
        }
        edges
    }

    /// A lint must name a defined relation, and its message may only splice that relation's
    /// head variables.
    fn check_lint(lint: &Lint, columns: &[String]) -> Result<(), LError<L>> {
        for segment in &lint.message.segments {
            let Segment::Var(var) = segment else {
                continue;
            };
            if !columns.contains(var) {
                return Err(Error::LintVar {
                    relation: lint.relation.clone(),
                    var: var.clone(),
                    line: lint.message.line,
                });
            }
        }
        Ok(())
    }
}

/// The relations on some cycle that passes through a negative edge, sorted by name: the strongly
/// connected component of a negative edge's two ends.
fn negative_cycle<'a>(
    edges: &[(&'a str, &'a str, bool)],
    mut remaining: usize,
) -> Option<Vec<String>> {
    let mut forward: HashMap<&str, Vec<&str>, Global> = HashMap::new_in(Global);
    let mut reverse: HashMap<&str, Vec<&str>, Global> = HashMap::new_in(Global);
    for &(a, b, _) in edges {
        forward.entry(a).or_insert_with(Vec::new).push(b);
        reverse.entry(b).or_insert_with(Vec::new).push(a);
    }
    let mut reachable = |from: &'a str, graph: &HashMap<&'a str, Vec<&'a str>, Global>| {
        let mut seen: HashSet<&str, Global> = HashSet::new_in(Global);
        let mut stack = vec![from];
        while let Some(node) = stack.pop() {
            remaining = remaining.checked_sub(1)?;
            if seen.insert(node) {
                if let Some(next) = graph.get(node) {
                    stack.extend(next.iter().copied());
                }
            }
        }
        Some(seen)
    };
    for &(a, b, negative) in edges {
        if negative && reachable(b, &forward)?.contains(a) {
            let backward = reachable(a, &reverse)?;
            let mut members: Vec<String> = reachable(a, &forward)?
                .iter()
                .copied()
                .filter(|node| backward.contains(*node))
                .map(|node| format!("`{node}`"))
                .collect();
            members.sort();
            return Some(members);
        }
    }
    None
}

/// A builtin's arity and the arguments it needs bound.
#[must_use]
pub(crate) fn builtin(name: &str) -> Option<(usize, &'static [usize])> {
    BUILTINS.iter().find(|(builtin, ..)| *builtin == name).map(|(_, arity, needs)| (*arity, *needs))
}

/// Names the language itself reads as forms, never as relations.
fn is_form(name: &str) -> bool {
    matches!(name, "not" | "count") || TEXT_ACTIONS.contains(&name)
}

fn check_atoms<A, S: core::error::Error + 'static>(
    atoms: &[BodyAtom<A>],
    arities: &HashMap<&str, usize, Global>,
) -> Result<(), Error<S>> {
    for atom in atoms {
        let (relation, filter) = match atom {
            BodyAtom::Negation(neg) => (neg, "(not ...)"),
            BodyAtom::Count(count) => (&count.inner, "(count ...)"),
            BodyAtom::Source(_) | BodyAtom::NegatedSource(_) => continue,
            BodyAtom::App(app) => {
                if let Some((arity, _)) = builtin(&app.name) {
                    check_builtin(app, arity)?;
                    continue;
                }
                let expected = *arities.get(app.name.as_str()).ok_or_else(|| {
                    Error::UnknownRelation { name: app.name.clone(), line: app.line }
                })?;
                check_arity(app, expected, false)?;
                continue;
            }
        };
        // A negated builtin is a test of bound values (every variable is bound to its left, as
        // `check_modes` requires of any negation), so it holds when the builtin gives no row.
        if let (BodyAtom::Negation(neg), Some((arity, _))) = (atom, builtin(&relation.name)) {
            check_builtin(neg, arity)?;
            continue;
        }
        // A counted atom must name a defined relation (not a builtin: builtins are filters,
        // not finite relations to scan) with matching arity.
        if builtin(&relation.name).is_some() {
            return Err(Error::Dsl {
                line: relation.line,
                message: format!("{filter} cannot read the builtin `{}`", relation.name),
            });
        }
        let expected = *arities.get(relation.name.as_str()).ok_or_else(|| {
            Error::UnknownRelation { name: relation.name.clone(), line: relation.line }
        })?;
        check_arity(relation, expected, false)?;
    }
    Ok(())
}

/// A builtin's arity, and its literal arguments: a regex builtin's pattern is a string literal,
/// compiled at load (a variable pattern would make what matches depend on corpus text, which no
/// rule needs), and `text-capture` binds exactly one variable per capture group.
fn check_builtin<S: core::error::Error + 'static>(app: &AppAtom, arity: usize) -> Result<(), Error<S>> {
    let dsl = |message: String| Err(Error::Dsl { line: app.line, message });
    if VARIADIC.contains(&app.name.as_str()) {
        if app.args.len() < arity {
            return dsl(format!(
                "{} takes the text, a pattern and one variable per capture group",
                app.name
            ));
        }
    } else {
        check_arity(app, arity, true)?;
    }
    if app.name == "case" {
        let Some(style_arg) = app.args.get(1) else {
            return dsl("case requires a style".to_owned());
        };
        return match style_arg {
            Term::Text(style) if CASES.contains(&style.as_str()) => Ok(()),
            Term::Text(_) | Term::Var(_) | Term::Int(_) => dsl(format!(
                "case style `{}` is none of {}: write one as a string literal",
                term_display(style_arg),
                CASES.iter().map(|it| format!("\"{it}\"")).collect::<Vec<_>>().join(", ")
            )),
        };
    }
    if !REGEX_BUILTINS.contains(&app.name.as_str()) {
        return Ok(());
    }
    let (Some(regex), Some(Term::Text(pattern))) = (&app.regex, app.args.get(1)) else {
        return dsl(format!("{} pattern must be a string literal", app.name));
    };
    if app.name == "text-capture" {
        let Some(groups) = regex.captures_len().checked_sub(1) else {
            return dsl("missing whole-match capture".to_owned());
        };
        let Some(vars) = app.args.len().checked_sub(2) else {
            return dsl("text-capture requires text and a pattern".to_owned());
        };
        if groups != vars {
            return dsl(format!(
                "text-capture pattern `{pattern}` has {groups} capture groups, but {vars} \
                 variables follow it: one per group"
            ));
        }
    }
    if app.name == "text-replace" {
        let Some(Term::Text(replacement)) = app.args.get(2) else {
            return dsl("text-replace replacement must be a string literal".to_owned());
        };
        if let Err(message) = check_replacement(regex, replacement) {
            return dsl(format!("text-replace replacement `{replacement}`: {message}"));
        }
    }
    Ok(())
}

/// Split off the ASCII name shared by replacement groups and dollar templates.
fn split_name(text: &str) -> Option<(&str, &str)> {
    let end = text.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(text.len());
    Some((text.get(..end)?, text.get(end..)?))
}

/// Every `$` of a `text-replace` replacement names a group of `regex`, or is `$$`.
///
/// The `regex` crate reads `$name` as the longest run of letters, digits and `_`, and writes
/// empty text for a name no group has: `$1_suffix` is group `1_suffix`, so the replacement
/// would silently drop the group. Here it is refused, naming the group and the `${1}` spelling.
fn check_replacement(regex: &regex::Regex, replacement: &str) -> Result<(), String> {
    if replacement.len() > MAX_TEMPLATE_BYTES {
        return Err(format!("replacement exceeds {MAX_TEMPLATE_BYTES} bytes"));
    }
    let mut names: HashSet<&str, Global> = HashSet::new_in(Global);
    names.extend(regex.capture_names().flatten());
    let named = |name: &str| match name.parse::<usize>() {
        Ok(index) => index < regex.captures_len(),
        Err(_) => names.contains(name),
    };
    let groups = regex.captures_len().checked_sub(1)
        .ok_or_else(|| "missing whole-match capture".to_owned())?;
    let mut rest = replacement;
    while let Some((_, tail)) = rest.split_once('$') {
        rest = tail;
        if let Some(after) = rest.strip_prefix('$') {
            rest = after;
            continue;
        }
        let (name, after, braced) = match rest.strip_prefix('{') {
            Some(inner) => {
                let Some((name, tail)) = inner.split_once('}') else {
                    return Err("`${` has no closing `}`".to_owned());
                };
                (name, tail, true)
            }
            None => {
                let (name, tail) = split_name(rest)
                    .ok_or_else(|| "invalid group name boundary".to_owned())?;
                (name, tail, false)
            }
        };
        if name.is_empty() {
            return Err("a `$` names no group: write `$$` for a literal `$`".to_owned());
        }
        if !named(name) {
            let hint = match name.find(|c: char| !c.is_ascii_digit()) {
                Some(cut) if !braced && cut > 0 => {
                    let (Some(group), Some(suffix)) = (name.get(..cut), name.get(cut..)) else {
                        return Err("invalid group name boundary".to_owned());
                    };
                    format!(": for group {group} followed by `{suffix}`, write `${{{group}}}`")
                }
                Some(_) | None => String::new(),
            };
            return Err(format!(
                "`${name}` names no group of the pattern, which has {groups} groups{hint}"
            ));
        }
        rest = after;
    }
    Ok(())
}

fn check_arity<S: core::error::Error + 'static>(
    app: &AppAtom,
    expected: usize,
    builtin: bool,
) -> Result<(), Error<S>> {
    if app.args.len() == expected {
        return Ok(());
    }
    if builtin {
        return Err(Error::BuiltinArity {
            name: app.name.clone(),
            expected,
            got: app.args.len(),
            line: app.line,
        });
    }
    Err(Error::ArityMismatch { name: app.name.clone(), expected, got: app.args.len(), line: app.line })
}

/// The variables a body binds, checking left to right that every argument an atom needs is bound
/// by the atoms before it: a builtin's inputs, a source atom's demanded columns, every variable of
/// a `(not ...)` (range restriction) and the group keys of a `(count ...)`. The evaluator runs
/// atoms left to right, so a variable first bound later would still be unbound when the atom
/// runs.
///
/// # Errors
///
/// The first atom that uses a variable before it is bound.
pub(crate) fn check_modes<A, S: core::error::Error + 'static>(
    body: &[BodyAtom<A>],
) -> Result<HashSet<&str, Global>, Error<S>> {
    let mut bound: HashSet<&str, Global> = HashSet::new_in(Global);
    let is_bound = |bound: &HashSet<&str, Global>, term: &Term| match term {
        Term::Var(var) => bound.contains(var.as_str()),
        Term::Text(_) | Term::Int(_) => true,
    };
    // Index future uses once instead of rescanning the suffix for each local variable.
    let mut last: HashMap<&str, usize, Global> = HashMap::new_in(Global);
    if body.iter().any(|atom| matches!(atom, BodyAtom::Count(_))) {
        for (index, atom) in body.iter().enumerate() {
            let args = match atom {
                BodyAtom::Source(source) | BodyAtom::NegatedSource(source) => &source.args,
                BodyAtom::App(app) | BodyAtom::Negation(app) => &app.args,
                BodyAtom::Count(count) => {
                    if let Term::Var(name) = &count.result {
                        last.insert(name.as_str(), index);
                    }
                    &count.inner.args
                }
            };
            for name in vars(args) {
                last.insert(name, index);
            }
        }
    }
    for (index, atom) in body.iter().enumerate() {
        match atom {
            BodyAtom::App(app) => {
                if let Some((_, needs)) = builtin(&app.name) {
                    for &need in needs {
                        let term = app.args.get(need).ok_or_else(|| Error::Dsl {
                            line: app.line,
                            message: format!("{} missing required column {need}", app.name),
                        })?;
                        if let Term::Var(var) = term {
                            if !bound.contains(var.as_str()) {
                                return Err(Error::UnboundBuiltinArg {
                                    line: app.line,
                                    name: app.name.clone(),
                                    arg: var.clone(),
                                });
                            }
                        }
                    }
                }
                bound.extend(vars(&app.args));
            }
            BodyAtom::Source(source) => {
                let cols: &[usize] = match source.needs {
                    Needs::All(cols) | Needs::Any(cols) => cols,
                    Needs::Nothing => &[],
                };
                let any = matches!(source.needs, Needs::Any(_));
                let mut ok = !any;
                for &c in cols {
                    let term = source.args.get(c).ok_or_else(|| Error::Dsl {
                        line: source.line,
                        message: format!("{} missing required column {c}", source.name),
                    })?;
                    if any {
                        ok |= is_bound(&bound, term);
                    } else {
                        ok &= is_bound(&bound, term);
                    }
                }
                if !ok {
                    let arg = cols
                        .iter()
                        .filter_map(|&c| source.args.get(c).map(term_display))
                        .collect::<Vec<_>>()
                        .join(if any { "` or `" } else { "`, `" });
                    return Err(Error::UnboundSourceArg {
                        line: source.line,
                        name: source.name.clone(),
                        arg,
                    });
                }
                bound.extend(vars(&source.args));
            }
            BodyAtom::Negation(neg) => {
                for var in vars(&neg.args) {
                    if !bound.contains(var) {
                        return Err(Error::UnsafeNegation { var: var.to_owned(), line: neg.line });
                    }
                }
            }
            BodyAtom::NegatedSource(source) => {
                for var in vars(&source.args) {
                    if !bound.contains(var) {
                        return Err(Error::UnsafeNegation { var: var.to_owned(), line: source.line });
                    }
                }
            }
            BodyAtom::Count(count) => {
                // Unbound inner variables are local to the count; one mentioned again after it
                // would read as a join with nothing it can join.
                for var in vars(&count.inner.args) {
                    if !bound.contains(var) && matches!(last.get(var), Some(&at) if at > index) {
                        return Err(Error::Dsl {
                            line: count.line,
                            message: format!(
                                "`{var}` is local to the (count ...) and cannot be used after it"
                            ),
                        });
                    }
                }
                if let Term::Var(var) = &count.result {
                    // Unbound, it would be both the number and a column counted over. The
                    // column is local to the count and unset once the rows are counted, so the
                    // result has nothing to equal and the rule derives nothing.
                    if !bound.contains(var.as_str()) && vars(&count.inner.args).any(|it| it == var) {
                        return Err(Error::Dsl {
                            line: count.line,
                            message: format!(
                                "`{var}` is the (count ...)'s result and an argument it counts over; \
                                 name the counted column apart"
                            ),
                        });
                    }
                    bound.insert(var);
                }
            }
        }
    }
    Ok(bound)
}

/// The variable names among `args`.
pub(crate) fn vars(args: &[Term]) -> impl Iterator<Item = &str> {
    args.iter().filter_map(|arg| match arg {
        Term::Var(var) => Some(var.as_str()),
        Term::Text(_) | Term::Int(_) => None,
    })
}

pub(crate) fn term_display(term: &Term) -> String {
    match term {
        Term::Var(var) => var.clone(),
        Term::Text(text) => format!("\"{text}\""),
        Term::Int(int) => int.to_string(),
    }
}

fn check_action<X, S: core::error::Error + 'static>(
    action: &Action<X>,
    bound: &HashSet<&str, Global>,
) -> Result<(), Error<S>> {
    let (line, mut used): (usize, Vec<&str>) = match action {
        Action::Text(text) => {
            let template = text.template.segments.iter().filter_map(|segment| match segment {
                Segment::Var(var) => Some(var.as_str()),
                Segment::Lit(_) => None,
            });
            (text.line, template.collect())
        }
        Action::Source(source) => (source.line, vars(&source.args).collect()),
    };
    if let Action::Text(text) = action {
        used.push(&text.target);
    }
    for var in used {
        if !bound.contains(var) {
            return Err(Error::TemplateVar { var: var.to_owned(), line });
        }
    }
    Ok(())
}

fn expect_list<'a, S: core::error::Error + 'static>(
    form: &'a Sexpr,
    what: &str,
) -> Result<ListForm<'a>, Error<S>> {
    let Sexpr::List { items, line } = form else {
        return Err(Error::Dsl { line: form.line(), message: format!("{what} must be a list") });
    };
    let Some((first, rest)) = items.split_first() else {
        return Err(Error::Dsl { line: *line, message: format!("{what} cannot be empty") });
    };
    let Sexpr::Atom { text, .. } = first else {
        return Err(Error::Dsl {
            line: first.line(),
            message: format!("{what} must start with an atom"),
        });
    };
    Ok((text, rest))
}

fn parse_rule<L: Language>(
    items: &[Sexpr],
    line: usize,
    regexes: &mut usize,
) -> Result<Rule<L::Atom>, LError<L>> {
    let Some((head, body)) = items.split_first() else {
        return Err(Error::Dsl { line, message: "(rule ...) needs a head".to_owned() });
    };
    let (name, head_args) = expect_list(head, "rule head")?;
    if let Some(extra) = head_args.get(MAX_COLUMNS) {
        return Err(Error::Dsl {
            line: extra.line(),
            message: format!("rule head exceeds {MAX_COLUMNS} columns"),
        });
    }
    let head_vars = head_args
        .iter()
        .map(|arg| match arg {
            Sexpr::Atom { text, .. } if !is_integer(text) => Ok(text.clone()),
            Sexpr::Atom { .. } | Sexpr::Str { .. } | Sexpr::List { .. } => Err(Error::Dsl {
                line: arg.line(),
                message: "rule head arguments must be variables".to_owned(),
            }),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let body = parse_body::<L>(body, regexes)?;
    Ok(Rule { name: name.to_owned(), head_vars, body, line })
}

fn parse_rewrite<L: Language>(
    items: &[Sexpr],
    line: usize,
    regexes: &mut usize,
) -> Result<Rewrite<L::Atom, L::Action>, LError<L>> {
    let Some((Sexpr::Atom { text: name, .. }, rest)) = items.split_first() else {
        return Err(Error::Dsl { line, message: "(rewrite ...) needs a name".to_owned() });
    };
    // The trailing forms that are actions; everything before them is the body.
    let mut actions = Vec::new();
    let mut body = rest;
    while let Some((form, before)) = body.split_last() {
        let Some(action) = parse_action::<L>(form)? else {
            break;
        };
        if actions.len() == MAX_ACTIONS {
            return Err(Error::Dsl {
                line: form.line(),
                message: format!("rewrite `{name}` exceeds {MAX_ACTIONS} actions"),
            });
        }
        actions.push(action);
        body = before;
    }
    if actions.is_empty() {
        return Err(Error::Dsl {
            line,
            message: "(rewrite ...) needs a final action: (replace var \"template\"), \
                      (delete var), (insert-before var \"template\") or (insert-after var \
                      \"template\")"
                .to_owned(),
        });
    }
    actions.reverse();
    let body = parse_body::<L>(body, regexes)?;
    Ok(Rewrite { name: name.clone(), body, actions, line })
}

fn parse_action<L: Language>(form: &Sexpr) -> Result<Option<Action<L::Action>>, LError<L>> {
    let (head, args) = expect_list(form, "rewrite body atom or action")?;
    let kind = match head {
        "replace" => TextKind::Replace,
        "delete" => TextKind::Delete,
        "insert-before" => TextKind::InsertBefore,
        "insert-after" => TextKind::InsertAfter,
        other => {
            return Ok(L::parse_action(other, args, form.line())?.map(|parsed| {
                Action::Source(SourceAction {
                    name: other.to_owned(),
                    value: parsed.value,
                    args: parsed.args,
                    line: form.line(),
                })
            }));
        }
    };
    let (target, template) = match (kind, args) {
        (TextKind::Delete, [Sexpr::Atom { text: target, .. }]) => {
            (target, Template { segments: Vec::new(), line: form.line() })
        }
        (
            TextKind::Replace | TextKind::InsertBefore | TextKind::InsertAfter,
            [Sexpr::Atom { text: target, .. }, Sexpr::Str { text: template, line }],
        ) => (target, parse_template::<L::Error>(L::TEMPLATE, template, *line)?),
        (TextKind::Delete | TextKind::Replace | TextKind::InsertBefore | TextKind::InsertAfter, _) => {
            let shape = if kind == TextKind::Delete { "var" } else { "var \"template\"" };
            return Err(Error::Dsl {
                line: form.line(),
                message: format!("{head} form is ({head} {shape})"),
            });
        }
    };
    Ok(Some(Action::Text(TextAction { kind, target: target.clone(), template, line: form.line() })))
}

fn parse_lint<L: Language>(items: &[Sexpr], line: usize) -> Result<Lint, LError<L>> {
    let [
        Sexpr::Atom { text: relation, .. },
        Sexpr::Atom { text: severity, line: severity_line },
        Sexpr::Str { text: message, line: message_line },
    ] = items
    else {
        return Err(Error::Dsl {
            line,
            message: "lint form is (lint <relation> <error|warning> \"message\")".to_owned(),
        });
    };
    let severity = match severity.as_str() {
        "error" => Severity::Error,
        "warning" => Severity::Warning,
        other => {
            return Err(Error::LintSeverity { got: other.to_owned(), line: *severity_line });
        }
    };
    Ok(Lint {
        relation: relation.clone(),
        severity,
        message: parse_template(L::TEMPLATE, message, *message_line)?,
        line,
    })
}

fn parse_body<L: Language>(
    atoms: &[Sexpr],
    regexes: &mut usize,
) -> Result<Vec<BodyAtom<L::Atom>>, LError<L>> {
    if let Some(extra) = atoms.get(MAX_BODY_ATOMS) {
        return Err(Error::Dsl {
            line: extra.line(),
            message: format!("body exceeds {MAX_BODY_ATOMS} atoms"),
        });
    }
    atoms.iter().map(|atom| parse_body_atom::<L>(atom, regexes)).collect()
}

fn parse_body_atom<L: Language>(
    form: &Sexpr,
    regexes: &mut usize,
) -> Result<BodyAtom<L::Atom>, LError<L>> {
    let (name, args) = expect_list(form, "body atom")?;
    if name == "not" {
        let [inner] = args else {
            return Err(Error::Dsl {
                line: form.line(),
                message: "not form is (not (<relation> args...))".to_owned(),
            });
        };
        return match parse_positive::<L>(inner, regexes)? {
            BodyAtom::App(app) => Ok(BodyAtom::Negation(app)),
            BodyAtom::Source(source) => Ok(BodyAtom::NegatedSource(source)),
            BodyAtom::Negation(_) | BodyAtom::NegatedSource(_) | BodyAtom::Count(_) => Err(Error::Dsl {
                line: form.line(),
                message: "(not ...) may only negate a relation or a source atom".to_owned(),
            }),
        };
    }
    if name == "count" {
        let [result, inner] = args else {
            return Err(Error::Dsl {
                line: form.line(),
                message: "count form is (count <var> (<relation> args...))".to_owned(),
            });
        };
        let BodyAtom::App(app) = parse_positive::<L>(inner, regexes)? else {
            return Err(Error::Dsl {
                line: form.line(),
                message: "(count ...) may only count a relation atom".to_owned(),
            });
        };
        let result = term::<L::Error>(result)?;
        return Ok(BodyAtom::Count(CountAtom { result, inner: app, line: form.line() }));
    }
    parse_positive::<L>(form, regexes)
}

// Negation and counting may wrap a positive atom only. Never recurse into more wrappers.
fn parse_positive<L: Language>(
    form: &Sexpr,
    regexes: &mut usize,
) -> Result<BodyAtom<L::Atom>, LError<L>> {
    let (name, args) = expect_list(form, "body atom")?;
    let line = form.line();
    if matches!(name, "not" | "count") {
        return Err(Error::Dsl { line, message: "cannot nest not or count".to_owned() });
    }
    if args.len() > MAX_COLUMNS {
        return Err(Error::Dsl { line, message: format!("atom exceeds {MAX_COLUMNS} columns") });
    }
    if builtin(name).is_none() {
        if let Some(parsed) = L::parse_atom(name, args, form.line())? {
            if parsed.args.len() > MAX_COLUMNS {
                return Err(Error::Dsl {
                    line,
                    message: format!("source atom exceeds {MAX_COLUMNS} columns"),
                });
            }
            return Ok(BodyAtom::Source(SourceAtom {
                name: name.to_owned(),
                value: parsed.value,
                args: parsed.args,
                needs: parsed.needs,
                line: form.line(),
            }));
        }
    }
    let args = terms(args)?;
    let regex = match args.get(1) {
        Some(Term::Text(pattern)) if REGEX_BUILTINS.contains(&name) => {
            *regexes = regexes.checked_sub(1).ok_or_else(|| Error::Dsl {
                line,
                message: format!("rules file exceeds {MAX_REGEXES} regexes"),
            })?;
            Some(compile_regex(name, pattern, form.line())?)
        }
        Some(Term::Var(_) | Term::Text(_) | Term::Int(_)) | None => None,
    };
    Ok(BodyAtom::App(AppAtom { name: name.to_owned(), args, line: form.line(), regex }))
}

/// Atom arguments as terms: a bare number is an integer, any other bare atom a variable, a
/// string text.
///
/// # Errors
///
/// [`Error::Dsl`] for a nested list or an integer outside the signed 64-bit range.
pub fn terms<S: core::error::Error + 'static>(args: &[Sexpr]) -> Result<Vec<Term>, Error<S>> {
    args.iter().map(term::<S>).collect()
}

fn term<S: core::error::Error + 'static>(arg: &Sexpr) -> Result<Term, Error<S>> {
    match arg {
        Sexpr::Atom { text, line } if is_integer(text) => {
            text.parse().map(Term::Int).map_err(|error| Error::Dsl {
                line: *line,
                message: format!("invalid integer `{text}`: {error}"),
            })
        }
        Sexpr::Atom { text, .. } => Ok(Term::Var(text.clone())),
        Sexpr::Str { text, .. } => Ok(Term::Text(text.clone())),
        Sexpr::List { line, .. } => Err(Error::Dsl {
            line: *line,
            message: "atom arguments are variables, numbers or strings".to_owned(),
        }),
    }
}

fn is_integer(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// A template in `syntax`.
///
/// # Errors
///
/// [`Error::Dsl`] for an unclosed or stray marker.
pub fn parse_template<S: core::error::Error + 'static>(
    syntax: TemplateSyntax,
    template: &str,
    line: usize,
) -> Result<Template, Error<S>> {
    if template.len() > MAX_TEMPLATE_BYTES {
        return Err(Error::Dsl {
            line,
            message: format!("template exceeds {MAX_TEMPLATE_BYTES} bytes"),
        });
    }
    match syntax {
        TemplateSyntax::Braces => parse_braces(template, line),
        TemplateSyntax::Dollar => parse_dollar(template, line),
    }
}

fn parse_braces<S: core::error::Error + 'static>(
    template: &str,
    line: usize,
) -> Result<Template, Error<S>> {
    let mut segments = Vec::new();
    let mut lit = String::new();
    let mut chars = template.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '{' if chars.peek() == Some(&'{') => {
                chars.next();
                lit.push('{');
            }
            '}' if chars.peek() == Some(&'}') => {
                chars.next();
                lit.push('}');
            }
            '{' => {
                if !lit.is_empty() {
                    segments.push(Segment::Lit(core::mem::take(&mut lit)));
                }
                let mut var = String::new();
                loop {
                    match chars.next() {
                        Some('}') => break,
                        Some(c) => var.push(c),
                        None => {
                            return Err(Error::Dsl {
                                line,
                                message: "unclosed `{` in template".to_owned(),
                            });
                        }
                    }
                }
                segments.push(Segment::Var(var));
            }
            '}' => {
                return Err(Error::Dsl {
                    line,
                    message: "stray `}` in template (escape as `}}`)".to_owned(),
                });
            }
            other => lit.push(other),
        }
    }
    if !lit.is_empty() {
        segments.push(Segment::Lit(lit));
    }
    Ok(Template { segments, line })
}

fn split_ident(text: &str) -> Option<(&str, &str)> {
    if !text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
        return None;
    }
    split_name(text)
}

/// `$name`, `${name}` and `$$$name` splice `name`; `$$` is a literal `$`.
fn parse_dollar<S: core::error::Error + 'static>(
    template: &str,
    line: usize,
) -> Result<Template, Error<S>> {
    let mut segments = Vec::new();
    let mut lit = String::new();
    let mut rest = template;
    while let Some((prefix, tail)) = rest.split_once('$') {
        lit.push_str(prefix);
        rest = tail;
        let (var, after) = if let Some(braced) = rest.strip_prefix('{') {
            let Some(pair) = braced.split_once('}') else {
                return Err(Error::Dsl { line, message: "unclosed `${` in template".to_owned() });
            };
            pair
        } else if let Some(pair) = rest.strip_prefix("$$").and_then(split_ident) {
            pair
        } else if let Some(after) = rest.strip_prefix('$') {
            lit.push('$');
            rest = after;
            continue;
        } else if let Some(pair) = split_ident(rest) {
            pair
        } else {
            return Err(Error::Dsl {
                line,
                message: "stray `$` in template (a literal `$` is `$$`)".to_owned(),
            });
        };
        if !lit.is_empty() {
            segments.push(Segment::Lit(core::mem::take(&mut lit)));
        }
        segments.push(Segment::Var(var.to_owned()));
        rest = after;
    }
    lit.push_str(rest);
    if !lit.is_empty() {
        segments.push(Segment::Lit(lit));
    }
    Ok(Template { segments, line })
}
