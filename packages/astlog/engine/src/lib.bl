//! astlog's language and evaluator, generic over a fact source.
//!
//! A rules file is read ([`sexpr`]), checked into a [`Program`] over a [`Language`]'s atoms, and
//! run to a fixpoint against that source's [`Facts`] by the semi-naive [`Evaluator`]. Rewrites
//! become [`Planned`] actions the source turns into edits; lints become rows the source locates.
//! The tree-sitter source is `astlog-core`; blaze's own front end is `blaze-astlog`. See
//! `packages/astlog/README.md` for the language.
//!
//! The crate is `no_std`: nothing here reads the file system, the clock or the environment. Its
//! values still live on Rust's `alloc` heap (`String`, `Vec`, `Arc`, `Rc`, `Global` tables); the
//! move to a handed allocator changes [`Value`], [`Binding`] and [`Facts`], so it lands together
//! with astlog-core and the languages that implement them.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

mod error;
mod eval;
mod program;
mod sexpr;

#[cfg(test)]
mod naive;
#[cfg(test)]
mod tests;

use alloc::alloc::Global;
use alloc::{borrow::Cow, format, string::String, sync::Arc, vec::Vec};

pub use crate::error::Error;
pub use crate::eval::{
    Binding, Database, Evaluator, Facts, Limits, MAX_ROWS, Relation, Row, Value,
};
pub use crate::program::{
    Action, AppAtom, BodyAtom, CountAtom, Language, Lint, Needs, Parsed, Program, Rewrite, Rule,
    Segment, Severity, SourceAction, SourceAtom, Template, TemplateSyntax, Term, TextAction,
    TextKind, parse_template, terms,
};
pub use crate::sexpr::{MAX_RULE_BYTES, Sexpr};

type FError<F> = Error<<<F as Facts>::Lang as Language>::Error>;

/// Per stratum, including the initial pass and the pass proving convergence.
const MAX_ROUNDS: usize = 65_536;

/// One shared allowance for work and allocation, including failed joins and duplicate rows.
/// Charge in byte-sized units, with a minimum per operation so even empty rows cost fuel.
struct Budget<S> {
    remaining: core::cell::Cell<usize>,
    cap: usize,
    marker: core::marker::PhantomData<fn() -> S>,
}

impl<S: core::error::Error + 'static> Budget<S> {
    fn new() -> Self {
        Self::with_cap(256 * 1024 * 1024)
    }

    fn with_cap(cap: usize) -> Self {
        Self { remaining: core::cell::Cell::new(cap), cap, marker: core::marker::PhantomData }
    }

    fn charge(&self, line: usize, units: usize) -> Result<(), Error<S>> {
        let left = self.remaining.get().checked_sub(units.max(16)).ok_or(Error::Limit {
            line,
            resource: "evaluation work or allocation",
            cap: self.cap,
        })?;
        self.remaining.set(left);
        Ok(())
    }
}

/// One action of one rewrite for one binding, its templates rendered.
#[derive(Debug)]
pub struct Planned<'p, N, X> {
    /// The rewrite's name.
    pub rule: &'p str,
    pub line: usize,
    pub action: PlannedAction<'p, N, X>,
}

#[derive(Debug)]
pub enum PlannedAction<'p, N, X> {
    /// `text` is the template with each variable's text spliced in as it is. A source whose
    /// language has precedence renders again from `template` and `binding` (blaze's
    /// parenthesizes a spliced expression where its new place would read it otherwise).
    Text { kind: TextKind, node: N, text: String, template: &'p Template, binding: Binding<N> },
    Source { name: &'p str, value: &'p X, args: Vec<Value<N>> },
}

/// The two results of one run: the derived relations and every rewrite action.
type Ran<'p, F> = (
    Database<<F as Facts>::Node>,
    Vec<Planned<'p, <F as Facts>::Node, <<F as Facts>::Lang as Language>::Action>>,
);

/// Run `program` against `facts` within [`Limits::DEFAULT`]: the derived relations and every
/// rewrite action, in rewrite order and then binding order.
///
/// # Errors
///
/// A source's failure, a builtin given the wrong kind of value, a rewrite target bound to
/// something other than a node, a run past [`MAX_ROWS`] rows, or a rewrite whose output
/// cannot fit in memory. A shared work budget also limits intermediate evaluation, including
/// failed matches, duplicate candidates and rewrite expansion.
pub fn run<'p, F: Facts>(program: &'p Program<F::Lang>, facts: &'p F) -> Result<Ran<'p, F>, FError<F>> {
    run_with(program, facts, Limits::DEFAULT)
}

/// [`run`] within `limits`.
///
/// # Errors
///
/// As [`run`], with `limits.rows` for the cap.
pub fn run_with<'p, F: Facts>(
    program: &'p Program<F::Lang>,
    facts: &'p F,
    limits: Limits,
) -> Result<Ran<'p, F>, FError<F>> {
    let mut evaluator = Evaluator::new(program, facts, limits)?;
    evaluator.fixpoint()?;
    let mut planned = Vec::new();
    for rewrite in &program.rewrites {
        for binding in evaluator.bindings(&rewrite.body, rewrite.line)? {
            evaluator.budget.charge(rewrite.line, rewrite.actions.len().saturating_mul(192))?;
            planned.try_reserve(rewrite.actions.len()).map_err(|error| Error::Dsl {
                line: rewrite.line,
                message: format!("cannot reserve space for rewrite actions: {error}"),
            })?;
            for action in &rewrite.actions {
                planned.push(plan(facts, rewrite, action, &binding, &evaluator.budget)?);
            }
        }
    }
    Ok((evaluator.into_database(), planned))
}

fn plan<'p, F: Facts>(
    facts: &F,
    rewrite: &'p Rewrite<<F::Lang as Language>::Atom, <F::Lang as Language>::Action>,
    action: &'p Action<<F::Lang as Language>::Action>,
    binding: &Binding<F::Node>,
    budget: &Budget<<F::Lang as Language>::Error>,
) -> Result<Planned<'p, F::Node, <F::Lang as Language>::Action>, FError<F>> {
    let action = match action {
        Action::Text(text) => {
            let target = binding.get(&text.target).ok_or_else(|| {
                Error::TemplateVar { var: text.target.clone(), line: text.line }
            })?;
            let Value::Node(node) = target else {
                return Err(Error::ReplaceNotNode {
                    name: rewrite.name.clone(),
                    var: text.target.clone(),
                    what: target.what(),
                });
            };
            for name in binding.keys() {
                budget.charge(text.line, name.len().saturating_add(128))?;
            }
            PlannedAction::Text {
                kind: text.kind,
                node: *node,
                text: render_with(facts, &text.template, binding, budget)?,
                template: &text.template,
                binding: binding.clone(), // clone: one binding per planned action
            }
        }
        Action::Source(source) => {
            for term in &source.args {
                let len = match term {
                    Term::Text(text) | Term::Var(text) => text.len(),
                    Term::Int(_) => 0,
                };
                budget.charge(source.line, len.saturating_add(64))?;
            }
            let args = source
                .args
                .iter()
                .map(|term| match term {
                    Term::Var(var) => binding.get(var).cloned().ok_or_else(|| {
                        Error::TemplateVar { var: var.clone(), line: source.line }
                    }),
                    Term::Text(text) => Ok(Value::Text(Arc::from(text.as_str()))),
                    Term::Int(int) => Ok(Value::Int(*int)),
                })
                .collect::<Result<_, FError<F>>>()?;
            PlannedAction::Source { name: &source.name, value: &source.value, args }
        }
    };
    Ok(Planned { rule: &rewrite.name, line: rewrite.line, action })
}

/// A template with each variable replaced by its value's text.
///
/// # Errors
///
/// [`Error::TemplateVar`] for a variable the binding lacks, or [`Error::Dsl`] if the rendered
/// text exceeds 16 MiB or cannot fit in memory.
pub fn render<F: Facts>(
    facts: &F,
    template: &Template,
    binding: &Binding<F::Node>,
) -> Result<String, FError<F>> {
    render_with(facts, template, binding, &Budget::new())
}

fn render_with<F: Facts>(
    facts: &F,
    template: &Template,
    binding: &Binding<F::Node>,
    budget: &Budget<<F::Lang as Language>::Error>,
) -> Result<String, FError<F>> {
    let mut out = String::new();
    for segment in &template.segments {
        let text = match segment {
            Segment::Lit(lit) => Cow::Borrowed(lit.as_str()),
            Segment::Var(var) => {
                let value = binding.get(var).ok_or_else(|| {
                    Error::TemplateVar { var: var.clone(), line: template.line }
                })?;
                facts.value_text(value)
            }
        };
        budget.charge(template.line, text.len())?;
        if out.len().saturating_add(text.len()) > 16 * 1024 * 1024 {
            return Err(Error::Dsl {
                line: template.line,
                message: String::from("rendered text exceeds 16 MiB"),
            });
        }
        out.try_reserve(text.len()).map_err(|error| Error::Dsl {
            line: template.line,
            message: format!("cannot reserve space for rendered text: {error}"),
        })?;
        out.push_str(&text);
    }
    Ok(out)
}

/// One relation row as a binding of its columns, for rendering a lint message.
#[must_use]
pub fn row_binding<N: Clone>(columns: &[String], row: &[Value<N>]) -> Binding<N> {
    let mut binding = Binding::new_in(Global);
    for (column, value) in columns.iter().zip(row) {
        binding.insert(column.clone(), value.clone());
    }
    binding
}
