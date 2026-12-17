//! Bottom-up semi-naive Datalog evaluation over a fact source.
//!
//! Rules run stratum by stratum. Within a stratum, round 0 evaluates every rule over everything
//! known; each later round evaluates each recursive rule once per body position that names a
//! relation of the stratum, that position reading only the rows new in the last round and every
//! other position reading all rows. A relation's rows are append-only, so "new in the last round"
//! is a range of row numbers. Relation atoms join through hash indexes on the columns bound at
//! that position, registered before evaluation and kept as rows arrive. Variables are slots in a
//! per-rule environment, bound left to right as [`crate::program::check_modes`] proved they can
//! be.

use alloc::alloc::Global;
use alloc::{borrow::Cow, borrow::ToOwned, boxed::Box, collections::BTreeMap, format, rc::Rc, sync::Arc};
use alloc::{string::String, string::ToString, vec, vec::Vec};
use core::cell::{Cell, RefCell};
use core::fmt;
use core::hash::Hash;
use core::ops::Range;

use blaze_hash::{HashMap, HashSet};

use crate::Budget;
use crate::error::Error;
use crate::program::{AppAtom, BodyAtom, CASES, Language, Program, Term};

/// One value in a relation row.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Value<N> {
    /// A node of the fact source: a syntax node, or whatever else the source names (a def, a
    /// type).
    Node(N),
    Text(Arc<str>),
    Int(i64),
}

impl<N> Value<N> {
    fn cost(&self) -> usize {
        match self {
            Self::Text(text) => text.len().saturating_add(32),
            Self::Int(_) | Self::Node(_) => 32,
        }
    }

    /// What kind of value this is, for errors.
    #[must_use]
    pub const fn what(&self) -> &'static str {
        match self {
            Self::Node(_) => "a node",
            Self::Text(_) => "text",
            Self::Int(_) => "a number",
        }
    }
}

pub type Row<N> = Vec<Value<N>>;

pub(crate) fn row_cost<N>(row: &[Value<N>]) -> usize {
    row.iter().fold(32usize, |cost, value| cost.saturating_add(value.cost()))
}

/// One binding of a body's variables, by name.
pub type Binding<N> = HashMap<String, Value<N>, Global>;

type FError<F> = Error<<<F as Facts>::Lang as Language>::Error>;

/// A fact source at evaluation: its atoms' rows and the tree under its nodes.
pub trait Facts {
    type Lang: Language;
    type Node: Copy + Eq + Hash + Ord + fmt::Debug;

    /// Rows of `atom` that agree with `inputs` (one entry per argument, `Some` where it is bound
    /// or literal). Every row has one value per argument.
    ///
    /// # Errors
    ///
    /// The source's own failure, named by the atom.
    fn solve(
        &self,
        atom: &<Self::Lang as Language>::Atom,
        line: usize,
        inputs: &[Option<Value<Self::Node>>],
        out: &mut Vec<Row<Self::Node>>,
    ) -> Result<(), FError<Self>>;

    /// The syntactic parent; `None` at a root and for nodes that are not syntax.
    fn parent(&self, node: Self::Node) -> Option<Self::Node>;
    /// The node's kind (a grammar kind, or a def or type kind).
    fn kind(&self, node: Self::Node) -> Cow<'_, str>;
    /// The node's text: its source slice, or a def's name or a type's display.
    fn text(&self, node: Self::Node) -> Cow<'_, str>;
    /// The file a syntax node is in and its byte range there; `None` for nodes that are not
    /// syntax.
    fn span(&self, node: Self::Node) -> Option<(usize, Range<usize>)>;
    /// A file's path as the source loaded it.
    fn path(&self, file: usize) -> Cow<'_, str>;

    /// Text behind any value.
    fn value_text<'a>(&'a self, value: &'a Value<Self::Node>) -> Cow<'a, str> {
        match value {
            Value::Node(node) => self.text(*node),
            Value::Text(text) => Cow::Borrowed(text),
            Value::Int(int) => Cow::Owned(int.to_string()),
        }
    }
}

/// A derived relation: named columns plus deduplicated rows in derivation order.
pub struct Relation<N> {
    pub columns: Vec<String>,
    rows: Vec<Row<N>>,
    seen: HashSet<Row<N>, Global>,
    indexes: Vec<Index<N>>,
}

/// Row numbers of a relation by the values of some of its columns.
struct Index<N> {
    columns: Vec<usize>,
    rows: HashMap<Vec<Value<N>>, Vec<usize>, Global>,
}

impl<N: fmt::Debug> fmt::Debug for Relation<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Relation")
            .field("columns", &self.columns)
            .field("rows", &self.rows)
            .finish()
    }
}

impl<N: Clone + Eq + Hash> Relation<N> {
    fn new(columns: Vec<String>) -> Self {
        Self { columns, rows: Vec::new(), seen: HashSet::new_in(Global), indexes: Vec::new() }
    }

    #[must_use]
    pub fn rows(&self) -> &[Row<N>] {
        &self.rows
    }

    fn insert(&mut self, row: Row<N>) -> Option<bool> {
        if row.len() != self.columns.len() {
            return None;
        }
        if self.seen.contains(&row) {
            return Some(false);
        }
        let at = self.rows.len();
        for index in &mut self.indexes {
            let key = index.columns.iter().map(|&c| row.get(c).cloned()).collect::<Option<Vec<_>>>()?;
            index.rows.entry(key).or_default().push(at);
        }
        self.seen.insert(row.clone());
        self.rows.push(row);
        Some(true)
    }

    /// The index on `columns`, made (over the rows so far) when it is first asked for.
    fn index(&mut self, columns: &[usize]) -> Option<usize> {
        if let Some(at) = self.indexes.iter().position(|index| index.columns == columns) {
            return Some(at);
        }
        let mut index = Index { columns: columns.to_vec(), rows: HashMap::new_in(Global) };
        for (at, row) in self.rows.iter().enumerate() {
            let key = columns.iter().map(|&c| row.get(c).cloned()).collect::<Option<Vec<_>>>()?;
            index.rows.entry(key).or_default().push(at);
        }
        let at = self.indexes.len();
        self.indexes.push(index);
        Some(at)
    }
}

/// Every relation derived by the program, keyed by name.
#[derive(Debug)]
pub struct Database<N> {
    pub relations: BTreeMap<String, Relation<N>>,
}

/// How an argument meets the environment at its atom.
#[derive(Debug, Clone)]
enum Arg<N> {
    /// A literal, or a variable bound by an atom to the left: an input.
    Const(Value<N>),
    In(usize),
    /// A variable this atom binds (its first occurrence here).
    Out(usize),
    /// A later occurrence, in the same atom, of a variable this atom binds.
    Check(usize),
}

impl<N> Arg<N> {
    const fn is_input(&self) -> bool {
        matches!(self, Self::Const(_) | Self::In(_))
    }
}

#[derive(Debug, Clone, Copy)]
enum Builtin {
    Parent,
    Ancestor,
    Precedes,
    Text,
    Kind,
    SameText,
    SameFile,
    FilePath,
    TextMatch,
    TextCapture,
    TextReplace,
    Case,
    MisgroupedDigits,
    Lt,
    Le,
}

impl Builtin {
    fn of(name: &str) -> Option<Self> {
        Some(match name {
            "parent" => Self::Parent,
            "ancestor" => Self::Ancestor,
            "precedes" => Self::Precedes,
            "text" => Self::Text,
            "kind" => Self::Kind,
            "same-text" => Self::SameText,
            "same-file" => Self::SameFile,
            "file-path" => Self::FilePath,
            "text-match" => Self::TextMatch,
            "text-capture" => Self::TextCapture,
            "text-replace" => Self::TextReplace,
            "case" => Self::Case,
            "misgrouped-digits" => Self::MisgroupedDigits,
            "lt" => Self::Lt,
            "le" => Self::Le,
            _ => return None,
        })
    }
}

enum Step<'p, A, N> {
    Scan { relation: usize, args: Vec<Arg<N>>, index: Option<usize>, recursive: bool },
    Not { relation: usize, args: Vec<Arg<N>>, index: Option<usize> },
    Count { relation: usize, args: Vec<Arg<N>>, index: Option<usize>, result: Arg<N> },
    Builtin { builtin: Builtin, app: &'p AppAtom, args: Vec<Arg<N>> },
    /// `(not (text-match ...))`: every argument bound, it holds when the builtin gives no row
    /// that agrees with them.
    NotBuiltin { builtin: Builtin, app: &'p AppAtom, args: Vec<Arg<N>> },
    /// `occurrence` keys the atom's answers in [`Evaluator::asked`]: one per atom in the program
    /// text, so two occurrences never share answers they might not agree on.
    Source { atom: &'p A, line: usize, args: Vec<Arg<N>>, occurrence: usize },
    NotSource { atom: &'p A, line: usize, args: Vec<Arg<N>>, occurrence: usize },
}

/// A source atom occurrence and the inputs it was asked with.
type Asked<N> = (usize, Vec<Option<Value<N>>>);

/// A body compiled to steps over variable slots.
struct Body<'p, A, N> {
    steps: Vec<Step<'p, A, N>>,
    names: Vec<String>,
}

impl<A, N> Body<'_, A, N> {
    fn slot(&self, name: &str) -> Option<usize> {
        self.names.iter().position(|n| n == name)
    }
}

struct CompiledRule<'p, A, N> {
    relation: usize,
    head: Vec<usize>,
    body: Body<'p, A, N>,
    line: usize,
}

/// The most rows one run holds at once by default ([`Limits::DEFAULT`]). A rule's join can
/// grow as the product of what it joins, and a request names the rules, so the run stops
/// with [`Error::TooManyRows`] before it takes the daemon's memory.
///
/// [`Error::TooManyRows`]: crate::Error::TooManyRows
pub const MAX_ROWS: usize = 10_000_000;

/// How much one run may hold.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// Rows held at once: every derived row, the source rows kept for the run
    /// ([`Evaluator`] asks a source atom each input once), and the rows a rule or a rewrite's
    /// body has made and not yet stored.
    pub rows: usize,
}

impl Limits {
    pub const DEFAULT: Self = Self { rows: MAX_ROWS };
}

/// The program compiled against one fact source, ready to run.
pub struct Evaluator<'p, F: Facts> {
    program: &'p Program<F::Lang>,
    facts: &'p F,
    limits: Limits,
    pub(super) budget: Budget<<F::Lang as Language>::Error>,
    /// Rows stored: derived, and kept in `asked`.
    held: Cell<usize>,
    names: Vec<String>,
    relation_ids: BTreeMap<&'p str, usize>,
    rules: Vec<CompiledRule<'p, <F::Lang as Language>::Atom, F::Node>>,
    relations: Vec<Relation<F::Node>>,
    /// Each source atom's rows by the inputs it was asked with, for the run: a recursive rule
    /// asks again every round, and a join asks once per row to its left.
    asked: RefCell<HashMap<Asked<F::Node>, Rc<Vec<Row<F::Node>>>, Global>>,
    /// The next source atom occurrence [`Self::compile`] numbers.
    occurrences: usize,
}

type Env<N> = Vec<Option<Value<N>>>;

/// Which rows of a relation a scan reads.
struct Window {
    rows: Range<usize>,
}

/// Resume a join without recursing on the number of atoms in the rule.
enum Rows<'a, N> {
    Scan(Box<dyn Iterator<Item = &'a Row<N>> + 'a>),
    Source(Rc<Vec<Row<N>>>, Range<usize>),
    Owned(alloc::vec::IntoIter<Row<N>>),
    Test(bool),
}

impl<N: Clone + PartialEq> Rows<'_, N> {
    fn advance<S: core::error::Error + 'static>(
        &mut self,
        args: &[Arg<N>],
        env: &mut Env<N>,
        budget: &Budget<S>,
        line: usize,
    ) -> Result<Option<Vec<usize>>, Error<S>> {
        let mut attempt = |row: &Row<N>| {
            if let Err(error) = budget.charge(line, row_cost(row)) {
                return Some(Err(error));
            }
            unify(args, row, env).map(Ok)
        };
        match self {
            Self::Scan(rows) => rows.find_map(attempt).transpose(),
            Self::Source(rows, ids) => ids.find_map(|id| attempt(rows.get(id)?)).transpose(),
            Self::Owned(rows) => rows.find_map(|row| attempt(&row)).transpose(),
            Self::Test(passed) => Ok(core::mem::take(passed).then(Vec::new)),
        }
    }
}

impl<'p, F: Facts> Evaluator<'p, F> {
    /// Compile `program` against `facts`, to run within `limits`.
    ///
    /// # Errors
    ///
    /// [`Error::Internal`] for a program [`Program::parse`] did not check.
    pub fn new(
        program: &'p Program<F::Lang>,
        facts: &'p F,
        limits: Limits,
    ) -> Result<Self, FError<F>> {
        let mut names: Vec<String> = Vec::new();
        let mut relation_ids = BTreeMap::new();
        let mut relations = Vec::new();
        for rule in &program.rules {
            if let alloc::collections::btree_map::Entry::Vacant(entry) =
                relation_ids.entry(rule.name.as_str())
            {
                entry.insert(names.len());
                names.push(rule.name.clone());
                relations.push(Relation::new(rule.head_vars.clone()));
            }
        }
        let mut this = Self {
            program,
            facts,
            limits,
            budget: Budget::new(),
            held: Cell::new(0),
            names,
            relation_ids,
            rules: Vec::new(),
            relations,
            asked: RefCell::new(HashMap::new_in(Global)),
            occurrences: 0,
        };
        for rule in &program.rules {
            let relation = this.relation(&rule.name)?;
            let body = this.compile(&rule.body)?;
            let head = rule
                .head_vars
                .iter()
                .map(|var| {
                    body.slot(var).ok_or_else(|| {
                        Error::Internal { what: format!("head variable `{var}` has no slot") }
                    })
                })
                .collect::<Result<_, _>>()?;
            this.rules.push(CompiledRule { relation, head, body, line: rule.line });
        }
        Ok(this)
    }

    fn relation(&self, name: &str) -> Result<usize, FError<F>> {
        self.relation_ids.get(name).copied().ok_or_else(|| {
            Error::Internal { what: format!("relation `{name}` missing from the program") }
        })
    }

    fn compile(
        &mut self,
        atoms: &'p [BodyAtom<<F::Lang as Language>::Atom>],
    ) -> Result<Body<'p, <F::Lang as Language>::Atom, F::Node>, FError<F>> {
        let mut names: Vec<String> = Vec::new();
        let mut steps = Vec::new();
        for atom in atoms {
            let step = match atom {
                BodyAtom::Source(source) => Step::Source {
                    atom: &source.value,
                    line: source.line,
                    args: args(&mut names, &source.args, true),
                    occurrence: self.occurrence()?,
                },
                BodyAtom::NegatedSource(source) => Step::NotSource {
                    atom: &source.value,
                    line: source.line,
                    args: args(&mut names, &source.args, false),
                    occurrence: self.occurrence()?,
                },
                BodyAtom::App(app) => match Builtin::of(&app.name) {
                    Some(builtin) => {
                        Step::Builtin { builtin, app, args: args(&mut names, &app.args, true) }
                    }
                    None => {
                        let relation = self.relation(&app.name)?;
                        let args = args(&mut names, &app.args, true);
                        let index = self.index_of(relation, &args, app.line)?;
                        let recursive = false;
                        Step::Scan { relation, args, index, recursive }
                    }
                },
                BodyAtom::Negation(app) => {
                    let args = args(&mut names, &app.args, false);
                    match Builtin::of(&app.name) {
                        Some(builtin) => Step::NotBuiltin { builtin, app, args },
                        None => {
                            let relation = self.relation(&app.name)?;
                            let index = self.index_of(relation, &args, app.line)?;
                            Step::Not { relation, args, index }
                        }
                    }
                }
                BodyAtom::Count(count) => {
                    let relation = self.relation(&count.inner.name)?;
                    // Local variables get slots that nothing after the count reads.
                    let args = args(&mut names, &count.inner.args, true);
                    let index = self.index_of(relation, &args, count.inner.line)?;
                    let mut result =
                        crate::eval::args(&mut names, core::slice::from_ref(&count.result), true);
                    let result = result.pop().ok_or_else(|| {
                        Error::Internal { what: "count without a result".to_owned() }
                    })?;
                    Step::Count { relation, args, index, result }
                }
            };
            steps.push(step);
        }
        Ok(Body { steps, names })
    }

    fn occurrence(&mut self) -> Result<usize, FError<F>> {
        let at = self.occurrences;
        self.occurrences = at.checked_add(1).ok_or_else(|| Error::Internal {
            what: "source occurrence overflow".to_owned(),
        })?;
        Ok(at)
    }

    /// The rows of a source atom occurrence for `inputs`: asked of the source the first time,
    /// then the same rows for the rest of the run.
    fn source_rows(
        &self,
        occurrence: usize,
        atom: &<F::Lang as Language>::Atom,
        line: usize,
        inputs: Vec<Option<Value<F::Node>>>,
        pending: usize,
    ) -> Result<Rc<Vec<Row<F::Node>>>, FError<F>> {
        // A miss retains a key even if the source returns no rows.
        let cost = inputs.iter().fold(128usize, |sum, input| {
            sum.saturating_add(input.as_ref().map_or(32, Value::cost))
        });
        self.budget.charge(line, cost)?;
        let key = (occurrence, inputs);
        if let Some(rows) = self.asked.borrow().get(&key) {
            return Ok(Rc::clone(rows));
        }
        let mut rows = Vec::new();
        self.facts.solve(atom, line, &key.1, &mut rows)?;
        if rows.iter().any(|row| row.len() != key.1.len()) {
            return Err(Error::Internal { what: format!("invalid source row width at rules:{line}") });
        }
        let held = self.held.get().checked_add(rows.len())
            .ok_or(Error::TooManySourceRows { line, cap: self.limits.rows })?;
        if held > self.limits.rows.saturating_sub(pending) {
            return Err(Error::TooManySourceRows { line, cap: self.limits.rows });
        }
        for row in &rows {
            self.budget.charge(line, row_cost(row))?;
        }
        self.held.set(held);
        let rows = Rc::new(rows);
        self.asked.borrow_mut().insert(key, Rc::clone(&rows));
        Ok(rows)
    }

    fn index_of(&mut self, relation: usize, args: &[Arg<F::Node>], line: usize) -> Result<Option<usize>, FError<F>> {
        let columns: Vec<usize> =
            args.iter().enumerate().filter(|(_, arg)| arg.is_input()).map(|(at, _)| at).collect();
        let rel = self.relations.get_mut(relation).ok_or_else(|| Error::Internal {
            what: format!("missing relation {relation}"),
        })?;
        if args.len() != rel.columns.len() {
            return Err(Error::Internal { what: format!("invalid width for relation {relation}") });
        }
        if columns.is_empty() {
            return Ok(None);
        }
        // Rewrites may request a new index after fixpoint, over an already full table.
        if !rel.indexes.iter().any(|index| index.columns == columns) {
            for row in &rel.rows {
                self.budget.charge(line, row_cost(row).saturating_add(128))?;
            }
        }
        rel.index(&columns).map(Some).ok_or_else(|| Error::Internal {
            what: format!("invalid index columns for relation {relation}"),
        })
    }

    /// Run all rules to a fixpoint.
    ///
    /// # Errors
    ///
    /// Source or builtin errors, row limits, or [`Error::Limit`] on work or round exhaustion.
    pub fn fixpoint(&mut self) -> Result<(), FError<F>> {
        self.fixpoint_with_rounds(crate::MAX_ROUNDS)
    }

    pub(super) fn fixpoint_with_rounds(&mut self, cap: usize) -> Result<(), FError<F>> {
        for stratum in self.program.strata()? {
            self.stratum(&stratum, cap)?;
        }
        Ok(())
    }

    fn stratum(&mut self, stratum: &[usize], cap: usize) -> Result<(), FError<F>> {
        let members = stratum.iter().map(|&rule| self.rules.get(rule).map(|r| r.relation))
            .collect::<Option<alloc::collections::BTreeSet<_>>>().ok_or_else(|| Error::Internal {
                what: "stratum refers to a missing rule".to_owned(),
            })?;
        for &rule in stratum {
            for step in &mut self.rules.get_mut(rule).ok_or_else(|| Error::Internal {
                what: format!("missing rule {rule}"),
            })?.body.steps {
                if let Step::Scan { relation, recursive, .. } = step {
                    *recursive = members.contains(relation);
                }
            }
        }
        let Some(first) = stratum.first().and_then(|&id| self.rules.get(id)) else {
            return Ok(());
        };
        let line = first.line;
        let exhausted = || Error::Limit { line, resource: "fixpoint rounds", cap };
        let mut remaining = cap.checked_sub(1).ok_or_else(exhausted)?;
        // Round 0: everything known.
        let mut before: Vec<usize> = self.relations.iter().map(|r| r.rows.len()).collect();
        let mut staged = Vec::new();
        for &rule in stratum {
            self.run_rule(rule, None, &before, &before, &mut staged)?;
        }
        loop {
            self.budget.charge(line, before.len().saturating_mul(16))?;
            let mut grew = false;
            for (relation, row) in staged.drain(..) {
                if self.relations.get_mut(relation).and_then(|rel| rel.insert(row))
                    .ok_or_else(|| Error::Internal { what: format!("invalid row for relation {relation}") })?
                {
                    grew = true;
                    self.held.set(self.held.get().checked_add(1).ok_or_else(|| Error::Internal {
                        what: "derived row count overflow".to_owned(),
                    })?);
                }
            }
            if !grew {
                return Ok(());
            }
            remaining = remaining.checked_sub(1).ok_or_else(exhausted)?;
            let delta_from = before;
            before = self.relations.iter().map(|r| r.rows.len()).collect();
            for &rule in stratum {
                let body = &self.rules.get(rule).ok_or_else(|| Error::Internal {
                    what: format!("missing rule {rule}"),
                })?.body;
                self.budget.charge(line, body.steps.len())?;
                for (position, step) in body.steps.iter().enumerate() {
                    if let Step::Scan { recursive: true, .. } = step {
                        self.run_rule(rule, Some(position), &delta_from, &before, &mut staged)?;
                    }
                }
            }
        }
    }

    /// Evaluate one rule: `delta` is the step reading only rows `from[r]..to[r]`, every other
    /// scan reads `0..to[r]`.
    fn run_rule(
        &self,
        rule: usize,
        delta: Option<usize>,
        from: &[usize],
        to: &[usize],
        staged: &mut Vec<(usize, Row<F::Node>)>,
    ) -> Result<(), FError<F>> {
        let compiled = self.rules.get(rule).ok_or_else(|| Error::Internal {
            what: format!("missing rule {rule}"),
        })?;
        let (relation, name) = self.relations.get(compiled.relation)
            .zip(self.names.get(compiled.relation)).ok_or_else(|| Error::Internal {
                what: format!("missing relation for rule {rule}"),
            })?;
        self.budget.charge(compiled.line, compiled.body.names.len().saturating_mul(32))?;
        let mut env: Env<F::Node> = vec![None; compiled.body.names.len()];
        let windows = Windows { delta, from, to, line: compiled.line };
        self.solve(&compiled.body, &windows, &mut env, staged, &mut |env, staged| {
            let row: Option<Row<F::Node>> = compiled.head.iter().map(|&slot| env.get(slot).cloned().flatten()).collect::<Option<_>>();
            match row {
                Some(row) => {
                    let cost = row_cost(&row);
                    self.budget.charge(compiled.line, cost)?;
                    if relation.seen.contains(&row) {
                        return Ok(());
                    }
                    let copies = relation.indexes.len().saturating_add(1);
                    self.budget.charge(compiled.line, cost.saturating_add(128).saturating_mul(copies))?;
                    if self.held.get().saturating_add(staged.len()) >= self.limits.rows {
                        return Err(Error::TooManyRows {
                            relation: name.clone(),
                            line: compiled.line,
                            cap: self.limits.rows,
                        });
                    }
                    staged.push((compiled.relation, row));
                    Ok(())
                }
                None => Err(Error::Internal {
                    what: format!(
                        "rule for `{}` left a head slot unbound",
                        name
                    ),
                }),
            }
        })
    }

    fn solve<T>(
        &self,
        body: &Body<'p, <F::Lang as Language>::Atom, F::Node>,
        windows: &Windows<'_>,
        env: &mut Env<F::Node>,
        out: &mut Vec<T>,
        emit: &mut dyn FnMut(&Env<F::Node>, &mut Vec<T>) -> Result<(), FError<F>>,
    ) -> Result<(), FError<F>> {
        let mut stack = Vec::new();
        loop {
            let at = stack.len();
            if let Some(step) = body.steps.get(at) {
                self.budget.charge(windows.line, 32)?;
                let (args, rows) = self.step_rows(step, at, windows, env, out.len())?;
                stack.push((args, rows, Vec::<usize>::new()));
            } else {
                emit(env, out)?;
            }
            loop {
                let Some((args, rows, bound)) = stack.last_mut() else {
                    return Ok(());
                };
                clear(env, bound);
                if let Some(set) = rows.advance(args, env, &self.budget, windows.line)? {
                    *bound = set;
                    break;
                }
                stack.pop();
            }
        }
    }

    fn step_rows<'a>(
        &'a self,
        step: &'a Step<'p, <F::Lang as Language>::Atom, F::Node>,
        at: usize,
        windows: &Windows<'_>,
        env: &mut Env<F::Node>,
        pending: usize,
    ) -> Result<(&'a [Arg<F::Node>], Rows<'a, F::Node>), FError<F>> {
        // Charge argument construction and key hashing even when an index lookup misses.
        let args = match step {
            Step::Scan { args, .. } | Step::Not { args, .. } | Step::Count { args, .. }
            | Step::Source { args, .. } | Step::NotSource { args, .. }
            | Step::Builtin { args, .. } | Step::NotBuiltin { args, .. } => args,
        };
        for arg in args {
            self.budget.charge(windows.line, input(arg, env).as_ref().map_or(16, Value::cost))?;
        }
        let lookup = |id: usize| -> Result<&'a Relation<F::Node>, FError<F>> {
            self.relations.get(id).ok_or_else(|| Error::Internal {
                what: format!("missing relation {id}"),
            })
        };
        Ok(match step {
            Step::Scan { relation, args, index, .. } => {
                let window = windows.of(at, *relation).ok_or_else(|| Error::Internal {
                    what: format!("missing window for relation {relation}"),
                })?;
                let rows = candidates::<_, <F::Lang as Language>::Error>(
                    lookup(*relation)?, *index, args, env, window,
                )?;
                (args.as_slice(), Rows::Scan(rows))
            }
            Step::Not { relation, args, index } => {
                let rel = lookup(*relation)?;
                let window = Window { rows: 0..rel.rows.len() };
                let mut found = false;
                for row in candidates::<_, <F::Lang as Language>::Error>(
                    rel, *index, args, env, window,
                )? {
                    self.budget.charge(windows.line, row_cost(row))?;
                    if let Some(set) = unify(args, row, env) {
                        clear(env, &set);
                        found = true;
                        break;
                    }
                }
                (args.as_slice(), Rows::Test(!found))
            }
            Step::Count { relation, args, index, result } => {
                let rel = lookup(*relation)?;
                let window = Window { rows: 0..rel.rows.len() };
                let mut count = 0i64;
                for row in candidates::<_, <F::Lang as Language>::Error>(
                    rel, *index, args, env, window,
                )? {
                    self.budget.charge(windows.line, row_cost(row))?;
                    if let Some(set) = unify(args, row, env) {
                        clear(env, &set);
                        count = count.checked_add(1).ok_or_else(|| Error::Internal {
                            what: format!("count overflow for relation {relation}"),
                        })?;
                    }
                }
                (core::slice::from_ref(result), Rows::Owned(vec![vec![Value::Int(count)]].into_iter()))
            }
            Step::Source { atom, line, args, occurrence } => {
                let inputs = args.iter().map(|arg| input(arg, env)).collect();
                let rows = self.source_rows(*occurrence, atom, *line, inputs, pending)?;
                let ids = 0..rows.len();
                (args.as_slice(), Rows::Source(rows, ids))
            }
            Step::NotSource { atom, line, args, occurrence } => {
                let inputs: Vec<Option<Value<F::Node>>> =
                    args.iter().map(|arg| input(arg, env)).collect();
                let rows = self.source_rows(*occurrence, atom, *line, inputs.clone(), pending)?;
                let mut any = false;
                for row in rows.iter() {
                    self.budget.charge(*line, row_cost(row))?;
                    if row
                        .iter()
                        .zip(&inputs)
                        .all(|(value, input)| input.as_ref().map_or(true, |it| it == value))
                    {
                        any = true;
                        break;
                    }
                }
                (args.as_slice(), Rows::Test(!any))
            }
            Step::Builtin { builtin, app, args } => {
                (args.as_slice(), Rows::Owned(self.builtin(*builtin, app, args, env)?.into_iter()))
            }
            Step::NotBuiltin { builtin, app, args } => {
                let rows = self.builtin(*builtin, app, args, env)?;
                let mut held = false;
                for row in &rows {
                    self.budget.charge(app.line, row_cost(row))?;
                    if let Some(set) = unify(args, row, env) {
                        clear(env, &set);
                        held = true;
                        break;
                    }
                }
                (args.as_slice(), Rows::Test(!held))
            }
        })
    }

    /// The rows a builtin holds for, given its inputs.
    fn builtin(
        &self,
        builtin: Builtin,
        app: &AppAtom,
        args: &[Arg<F::Node>],
        env: &Env<F::Node>,
    ) -> Result<Vec<Row<F::Node>>, FError<F>> {
        let facts = self.facts;
        let regex = || {
            app.regex.as_ref().ok_or_else(|| {
                Error::Internal { what: format!("{} at rules:{} has no regex", app.name, app.line) }
            })
        };
        // Counted repetitions can compile to far more instructions than their spelling.
        // Otherwise charge the pattern length and the number of live capture groups.
        let search_cost = |bytes: usize, groups: usize| -> Result<usize, FError<F>> {
            let Some(Term::Text(pattern)) = app.args.get(1) else {
                return Err(Error::Internal { what: format!("missing pattern at rules:{}", app.line) });
            };
            let width = if pattern.contains('{') {
                crate::program::MAX_REGEX_INSTRUCTIONS
            } else {
                pattern.len().saturating_add(1)
            };
            Ok(bytes.saturating_add(8).saturating_mul(width).saturating_mul(groups))
        };
        let value = |at: usize| -> Result<Value<F::Node>, FError<F>> {
            args.get(at).and_then(|arg| input(arg, env)).ok_or_else(|| {
                Error::Internal {
                    what: format!(
                        "builtin `{}` at rules:{} ran with an input unbound",
                        app.name, app.line
                    ),
                }
            })
        };
        let display = |at: usize| {
            app.args.get(at).map_or_else(|| format!("argument {at}"), crate::program::term_display)
        };
        let node = |at: usize| -> Result<F::Node, FError<F>> {
            match value(at)? {
                Value::Node(node) => Ok(node),
                other @ (Value::Text(_) | Value::Int(_)) => Err(Error::BuiltinNotNode {
                    line: app.line,
                    name: app.name.clone(),
                    arg: display(at),
                    what: other.what(),
                }),
            }
        };
        let span = |at: usize| -> Result<(usize, Range<usize>), FError<F>> {
            let n = node(at)?;
            facts.span(n).ok_or_else(|| {
                Error::BuiltinNotNode {
                    line: app.line,
                    name: app.name.clone(),
                    arg: display(at),
                    what: "not syntax",
                }
            })
        };
        let int = |at: usize| -> Result<i64, FError<F>> {
            match value(at)? {
                Value::Int(int) => Ok(int),
                other @ (Value::Text(_) | Value::Node(_)) => Err(Error::BuiltinNotNumber {
                    line: app.line,
                    name: app.name.clone(),
                    arg: display(at),
                    what: other.what(),
                }),
            }
        };
        let copied = |text: Cow<'_, str>| -> Result<Value<F::Node>, FError<F>> {
            self.budget.charge(app.line, text.len())?;
            Ok(Value::Text(Arc::from(text.as_ref())))
        };
        let holds = |yes: bool, row: Row<F::Node>| if yes { vec![row] } else { Vec::new() };
        Ok(match builtin {
            Builtin::Parent => {
                let child = node(1)?;
                facts
                    .parent(child)
                    .map(|p| vec![Value::Node(p), Value::Node(child)])
                    .into_iter()
                    .collect()
            }
            Builtin::Ancestor => {
                let descendant = node(1)?;
                let mut rows = Vec::new();
                let mut seen: HashSet<F::Node, Global> = HashSet::new_in(Global);
                seen.insert(descendant);
                let mut current = facts.parent(descendant);
                while let Some(up) = current {
                    self.budget.charge(app.line, 128)?;
                    if !seen.insert(up) {
                        return Err(Error::Internal { what: format!("parent cycle at rules:{}", app.line) });
                    }
                    rows.push(vec![Value::Node(up), Value::Node(descendant)]);
                    current = facts.parent(up);
                }
                rows
            }
            Builtin::Precedes => {
                let (first_file, first) = span(0)?;
                let (second_file, second) = span(1)?;
                holds(
                    first_file == second_file && first.end <= second.start,
                    vec![value(0)?, value(1)?],
                )
            }
            Builtin::Text => {
                let n = node(0)?;
                vec![vec![Value::Node(n), copied(facts.text(n))?]]
            }
            Builtin::Kind => {
                let n = node(0)?;
                vec![vec![Value::Node(n), copied(facts.kind(n))?]]
            }
            Builtin::SameText => {
                let (first, second) = (value(0)?, value(1)?);
                let left = facts.value_text(&first);
                let right = facts.value_text(&second);
                self.budget.charge(app.line, left.len().min(right.len()))?;
                let equal = left == right;
                holds(equal, vec![first, second])
            }
            Builtin::SameFile => {
                let (first, _) = span(0)?;
                let (second, _) = span(1)?;
                holds(first == second, vec![value(0)?, value(1)?])
            }
            Builtin::FilePath => {
                let (file, _) = span(0)?;
                vec![vec![value(0)?, copied(facts.path(file))?]]
            }
            Builtin::TextMatch => {
                let subject = value(0)?;
                let text = facts.value_text(&subject);
                let regex = regex()?;
                self.budget.charge(app.line, search_cost(text.len(), 1)?)?;
                let matched = regex.is_match(&text);
                holds(matched, vec![subject, value(1)?])
            }
            Builtin::TextCapture => {
                let subject = value(0)?;
                let pattern = value(1)?;
                let text = facts.value_text(&subject);
                // The first match; a group that took no part in it binds empty text, as `$n`
                // of a replacement writes it.
                let regex = regex()?;
                self.budget.charge(app.line, search_cost(text.len(), regex.captures_len())?)?;
                let row = regex.captures(&text).map(|groups| {
                    let mut row = Vec::new();
                    row.push(subject.clone());
                    row.push(pattern);
                    row.extend(groups.iter().skip(1).map(|group| {
                        Value::Text(Arc::from(group.map_or("", |it| it.as_str())))
                    }));
                    row
                });
                row.into_iter().collect()
            }
            Builtin::TextReplace => {
                let subject = value(0)?;
                let replacement = value(2)?;
                let text = facts.value_text(&subject);
                let regex = regex()?;
                let expansion = facts.value_text(&replacement);
                let mut out = String::new();
                let mut last = 0;
                let invalid = || -> FError<F> {
                    Error::Internal { what: format!("invalid regex span at rules:{}", app.line) }
                };
                let mut matches = regex.captures_iter(&text);
                loop {
                    // A search can read the entire remaining suffix even on a short match.
                    let tail = text.get(last..).ok_or_else(invalid)?;
                    let cost = search_cost(tail.len(), regex.captures_len())?;
                    self.budget.charge(app.line, cost)?;
                    let Some(groups) = matches.next() else {
                        out.push_str(tail);
                        break;
                    };
                    let whole = groups.get(0).ok_or_else(invalid)?;
                    // Every reference expands to at most the length of the whole match.
                    let upper = expansion.len().saturating_mul(whole.as_str().len().max(1));
                    self.budget.charge(app.line, upper)?;
                    out.push_str(text.get(last..whole.start()).ok_or_else(invalid)?);
                    groups.expand(&expansion, &mut out);
                    last = whole.end();
                }
                drop(matches);
                let replaced = copied(Cow::Borrowed(&out))?;
                vec![vec![subject, value(1)?, replacement, replaced]]
            }
            Builtin::Case => {
                let subject = value(0)?;
                let style = value(1)?;
                let text = facts.value_text(&subject);
                let Some(&case) = CASES.iter().find(|it| **it == facts.value_text(&style)) else {
                    return Err(Error::Internal {
                        what: format!("case at rules:{} ran with a style load did not check", app.line),
                    });
                };
                self.budget.charge(app.line, text.len().saturating_mul(4))?;
                let cased = recase(&text, case).ok_or_else(|| {
                    Error::CaseNotIdentifier { line: app.line, text: text.to_string() }
                })?;
                vec![vec![subject, style, Value::Text(Arc::from(cased.as_str()))]]
            }
            Builtin::MisgroupedDigits => {
                let subject = value(0)?;
                let text = facts.value_text(&subject);
                self.budget.charge(app.line, text.len().saturating_mul(4))?;
                let fixed = regroup_digits(&text);
                fixed
                    .map(|fixed| vec![subject, Value::Text(Arc::from(fixed.as_str()))])
                    .into_iter()
                    .collect()
            }
            Builtin::Lt => holds(int(0)? < int(1)?, vec![value(0)?, value(1)?]),
            Builtin::Le => holds(int(0)? <= int(1)?, vec![value(0)?, value(1)?]),
        })
    }

    /// All variable bindings satisfying a rewrite body against a finished database.
    ///
    /// # Errors
    ///
    /// Same conditions as rule bodies during [`Self::fixpoint`], and
    /// [`Error::TooManyBindings`] naming `line`, the rewrite's.
    pub fn bindings(
        &mut self,
        atoms: &'p [BodyAtom<<F::Lang as Language>::Atom>],
        line: usize,
    ) -> Result<Vec<Binding<F::Node>>, FError<F>> {
        let body = self.compile(atoms)?;
        let mut out = Vec::new();
        let ends: Vec<usize> = self.relations.iter().map(|r| r.rows.len()).collect();
        let windows = Windows { delta: None, from: &ends, to: &ends, line };
        let mut env: Env<F::Node> = vec![None; body.names.len()];
        let cap = self.limits.rows;
        self.solve(&body, &windows, &mut env, &mut out, &mut |env, out| {
            if self.held.get().saturating_add(out.len()) >= cap {
                return Err(Error::TooManyBindings { line, cap });
            }
            for name in &body.names {
                self.budget.charge(line, name.len().saturating_add(128))?;
            }
            let binding = body
                .names
                .iter()
                .zip(env)
                .filter_map(|(name, value)| value.clone().map(|value| (name.clone(), value)))
                .collect();
            out.push(binding);
            Ok(())
        })?;
        Ok(out)
    }

    /// The derived relations, by name.
    #[must_use]
    pub fn into_database(self) -> Database<F::Node> {
        let relations = self.names.into_iter().zip(self.relations).collect();
        Database { relations }
    }
}

/// Which rows each scan of the rule being run reads.
struct Windows<'a> {
    line: usize,
    delta: Option<usize>,
    from: &'a [usize],
    to: &'a [usize],
}

impl Windows<'_> {
    fn of(&self, step: usize, relation: usize) -> Option<Window> {
        let end = *self.to.get(relation)?;
        let start = if self.delta == Some(step) { *self.from.get(relation)? } else { 0 };
        Some(Window { rows: start..end })
    }
}

/// Lower one atom's terms to arguments, giving each new variable a slot. With `binds` false (a
/// negation), every variable is already bound.
fn args<N>(names: &mut Vec<String>, terms: &[Term], binds: bool) -> Vec<Arg<N>> {
    let before = names.len();
    terms
        .iter()
        .map(|term| match term {
            Term::Text(text) => Arg::Const(Value::Text(Arc::from(text.as_str()))),
            Term::Int(int) => Arg::Const(Value::Int(*int)),
            Term::Var(var) => match names.iter().position(|n| n == var) {
                Some(slot) if slot < before => Arg::In(slot),
                Some(slot) => Arg::Check(slot),
                None => {
                    let slot = names.len();
                    names.push(var.clone());
                    if binds { Arg::Out(slot) } else { Arg::Check(slot) }
                }
            },
        })
        .collect()
}

fn input<N: Clone>(arg: &Arg<N>, env: &Env<N>) -> Option<Value<N>> {
    match arg {
        Arg::Const(value) => Some(value.clone()),
        Arg::In(slot) => env.get(*slot).cloned().flatten(),
        Arg::Out(_) | Arg::Check(_) => None,
    }
}

/// The rows of `window` that may agree with the bound arguments: through the index when there is
/// one, else every row.
fn candidates<'r, N: Clone + Eq + Hash, E: core::error::Error + 'static>(
    relation: &'r Relation<N>,
    index: Option<usize>,
    args: &[Arg<N>],
    env: &Env<N>,
    window: Window,
) -> Result<Box<dyn Iterator<Item = &'r Row<N>> + 'r>, Error<E>> {
    let rows = relation.rows.get(window.rows.clone()).ok_or_else(|| Error::Internal {
        what: format!("invalid scan window {:?}", window.rows),
    })?;
    let Some(index) = index else {
        return Ok(Box::new(rows.iter()));
    };
    let index = relation.indexes.get(index).ok_or_else(|| Error::Internal {
        what: format!("missing relation index {index}"),
    })?;
    let key = index.columns.iter().map(|&c| args.get(c).and_then(|arg| input(arg, env)))
        .collect::<Option<Vec<_>>>();
    let Some(ids) = key.and_then(|key| index.rows.get(&key)) else {
        return Ok(Box::new(core::iter::empty()));
    };
    let start = ids.partition_point(|&id| id < window.rows.start);
    let rows = &relation.rows;
    let end = window.rows.end;
    Ok(Box::new(
        ids.iter().skip(start)
            .take_while(move |&&id| id < end)
            .filter_map(move |&id| rows.get(id)),
    ))
}

/// Unify a row with the arguments, binding `Out` slots. Returns the slots it set, or `None` when
/// the row disagrees (leaving the environment as it was).
fn unify<N: Clone + PartialEq>(
    args: &[Arg<N>],
    row: &[Value<N>],
    env: &mut Env<N>,
) -> Option<Vec<usize>> {
    if args.len() != row.len() {
        return None;
    }
    let mut set = Vec::new();
    for (arg, value) in args.iter().zip(row) {
        let ok = match arg {
            Arg::Const(expected) => expected == value,
            Arg::In(slot) | Arg::Check(slot) => env.get(*slot).and_then(Option::as_ref) == Some(value),
            Arg::Out(slot) => match env.get_mut(*slot) {
                Some(binding) => {
                    *binding = Some(value.clone());
                    set.push(*slot);
                    true
                }
                None => false,
            },
        };
        if !ok {
            clear(env, &set);
            return None;
        }
    }
    Some(set)
}

fn clear<N>(env: &mut Env<N>, set: &[usize]) {
    for &slot in set {
        if let Some(binding) = env.get_mut(slot) {
            *binding = None;
        }
    }
}

/// `text`, an identifier, in `case` (one of [`CASES`]), or `None` when it is not one (a
/// character other than an ASCII letter, digit, `_` or `-`, a raw `r#` included).
///
/// Words split at `_` and `-` and at case boundaries: before an upper-case letter after a
/// lower-case letter or a digit (`fooBar`, `utf8Error`), and before the last upper-case letter
/// of a run followed by a lower-case one (`HTTPServer` is `HTTP` `Server`). Digits stay with
/// the word before them (`v2`). Leading and trailing `_` are kept, so `_unused` stays private
/// and `type_` keeps its keyword escape.
pub(crate) fn recase(text: &str, case: &str) -> Option<String> {
    if !text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
        return None;
    }
    let separator = match case {
        "snake" | "upper-snake" => Some('_'),
        "kebab" => Some('-'),
        "pascal" | "camel" => None,
        _ => return None,
    };
    let rest = text.trim_start_matches('_');
    let lead = text.strip_suffix(rest)?;
    let core = rest.trim_end_matches('_');
    let trail = rest.strip_prefix(core)?;
    let mut out = String::new();
    if out.try_reserve(text.len()).is_err() {
        return None;
    }
    out.push_str(lead);
    let mut first_word = true;
    for chunk in core.split(['_', '-']).filter(|it| !it.is_empty()) {
        let mut chars = chunk.chars().peekable();
        let mut before: Option<char> = None;
        while let Some(c) = chars.next() {
            let start = before.map_or(true, |b| {
                c.is_ascii_uppercase()
                    && (b.is_ascii_lowercase()
                        || b.is_ascii_digit()
                        || (b.is_ascii_uppercase() && chars.peek().is_some_and(char::is_ascii_lowercase)))
            });
            let sep = separator.filter(|_| start && !first_word);
            if out.try_reserve(1 + usize::from(sep.is_some())).is_err() {
                return None;
            }
            if let Some(sep) = sep {
                out.push(sep);
            }
            let upper = case == "upper-snake"
                || (start && (case == "pascal" || (case == "camel" && !first_word)));
            out.push(if upper { c.to_ascii_uppercase() } else { c.to_ascii_lowercase() });
            before = Some(c);
            first_word = false;
        }
    }
    if out.try_reserve(trail.len()).is_err() {
        return None;
    }
    out.push_str(trail);
    Some(out)
}

/// Canonical underscore digit grouping for a numeric-literal text, following the Rust convention:
/// a digit run of five or more digits is grouped in threes with `_` (integer part and exponent
/// from the right, fractional part from the left of the decimal point), and a run that already
/// carries separators must use exactly that grouping. Returns `Some(canonical)` iff `text` is a
/// decimal numeric literal (underscores between digits allowed, like `10000`, `1_0000`,
/// `1_000.000_1`, `2.5e1_0`) whose canonical grouping DIFFERS from `text` -- i.e. the literal is
/// ungrouped or misgrouped -- and `None` for well-grouped literals and non-numeric text alike.
/// Backs the `misgrouped-digits` builtin.
fn regroup_digits(text: &str) -> Option<String> {
    /// Longest digit run that may stay bare; five or more digits must group.
    const MAX_UNGROUPED: usize = 4;
    // Split off an exponent (`e`/`E`, optional sign), then the fraction.
    let (mantissa, exponent) = match text.find(['e', 'E']) {
        Some(at) => (text.get(..at)?, Some(text.get(at..)?)),
        None => (text, None),
    };
    let (int_part, frac_part) = match mantissa.split_once('.') {
        Some((int, frac)) => (int, Some(frac)),
        None => (mantissa, None),
    };
    // A digit run is digits with underscores strictly between digits. The integer part may be
    // absent (`.5`) and the fraction empty (`1.`), but the mantissa needs at least one digit.
    let run_ok = |run: &str| {
        !run.is_empty()
            && run.starts_with(|c: char| c.is_ascii_digit())
            && run.ends_with(|c: char| c.is_ascii_digit())
            && run.chars().all(|c| c.is_ascii_digit() || c == '_')
    };
    if int_part.is_empty() && frac_part.map_or(true, str::is_empty) {
        return None;
    }
    if !(int_part.is_empty() || run_ok(int_part)) {
        return None;
    }
    if frac_part.is_some_and(|frac| !frac.is_empty() && !run_ok(frac)) {
        return None;
    }
    let exp_run = match exponent {
        None => None,
        Some(exp) => {
            let body = exp.strip_prefix(['e', 'E'])?;
            let run = body.strip_prefix(['+', '-']).unwrap_or(body);
            if !run_ok(run) {
                return None;
            }
            Some(run)
        }
    };
    // Regroup a run iff it already carries separators or is long enough to need them; four
    // digits or fewer stay bare (`1000` is fine as-is).
    let canonical = |run: &str, from_left: bool| {
        let digits: String = run.chars().filter(|c| *c != '_').collect();
        if run.contains('_') || digits.len() > MAX_UNGROUPED {
            group_digits(&digits, from_left)
        } else {
            Some(digits)
        }
    };
    let mut fixed = canonical(int_part, false)?;
    if let Some(frac) = frac_part {
        let fraction = canonical(frac, true)?;
        if fixed.try_reserve(fraction.len().checked_add(1)?).is_err() {
            return None;
        }
        fixed.push('.');
        fixed.push_str(&fraction);
    }
    if let (Some(exp), Some(run)) = (exponent, exp_run) {
        let marker_and_sign = exp.strip_suffix(run)?;
        let digits = canonical(run, false)?;
        if fixed.try_reserve(marker_and_sign.len().checked_add(digits.len())?).is_err() {
            return None;
        }
        fixed.push_str(marker_and_sign);
        fixed.push_str(&digits);
    }
    (fixed != text).then_some(fixed)
}

/// Insert `_` group separators into a bare digit string, every three digits counted from the
/// right (integer part, exponent) or from the left of the decimal point (fractional part).
fn group_digits(digits: &str, from_left: bool) -> Option<String> {
    const GROUP: usize = 3;
    let separators = digits.len().saturating_sub(1) / GROUP;
    let mut grouped = String::new();
    if grouped.try_reserve(digits.len().checked_add(separators)?).is_err() {
        return None;
    }
    for (index, c) in digits.chars().enumerate() {
        let at_boundary = if from_left {
            index % GROUP == 0
        } else {
            (digits.len() % GROUP) == (index % GROUP)
        };
        if index > 0 && at_boundary {
            grouped.push('_');
        }
        grouped.push(c);
    }
    Some(grouped)
}
