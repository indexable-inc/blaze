//! The evaluator astlog started with, kept as the reference model for the semi-naive one: naive
//! iteration per stratum, nested-loop joins over every row, variables in a map by name. It knows
//! relations, source atoms, negation, count and the `lt` builtin, which is what the property test
//! generates.

use std::alloc::Global;
use std::collections::{BTreeMap, BTreeSet};
use std::string::String;
use std::vec::Vec;

use blaze_hash::HashMap;

use crate::eval::{Facts, Row, Value, row_cost};
use crate::program::{BodyAtom, Language, Program, Term, term_display};
use crate::{Budget, Error, FError, MAX_ROUNDS, MAX_ROWS};

type Env<N> = HashMap<String, Value<N>, Global>;

/// Every relation's rows as a set.
pub(crate) type Sets<N> = BTreeMap<String, BTreeSet<Row<N>>>;

pub(crate) fn fixpoint<F: Facts>(
    program: &Program<F::Lang>,
    facts: &F,
) -> Result<Sets<F::Node>, FError<F>> {
    let budget = Budget::new();
    let mut db: Sets<F::Node> = BTreeMap::new();
    let mut held = 0usize;
    for rule in &program.rules {
        db.entry(rule.name.clone()).or_default();
    }
    for stratum in program.strata()? {
        let mut rounds = MAX_ROUNDS;
        loop {
            let mut staged = Vec::new();
            for &index in &stratum {
                let rule = program.rules.get(index).ok_or_else(|| Error::Internal {
                    what: String::from("missing rule in naive stratum"),
                })?;
                if rounds == 0 {
                    return Err(Error::Limit {
                        line: rule.line,
                        resource: "fixpoint rounds",
                        cap: MAX_ROUNDS,
                    });
                }
                budget.charge(rule.line, 64)?;
                let mut envs = std::vec![Env::new_in(Global)];
                for atom in &rule.body {
                    let mut next = Vec::new();
                    for env in envs {
                        solve(facts, &db, atom, env, &mut next, &budget)?;
                    }
                    envs = next;
                }
                for env in envs {
                    if staged.len() >= MAX_ROWS.saturating_sub(held) {
                        return Err(Error::TooManyRows {
                            relation: rule.name.clone(),
                            line: rule.line,
                            cap: MAX_ROWS,
                        });
                    }
                    let row = rule
                        .head_vars
                        .iter()
                        .map(|var| {
                            env.get(var).cloned().ok_or_else(|| Error::UnboundHeadVar {
                                line: rule.line,
                                var: var.clone(),
                            })
                        })
                        .collect::<Result<Row<F::Node>, FError<F>>>()?;
                    budget.charge(rule.line, row_cost(&row).saturating_add(128))?;
                    staged.push((&rule.name, row));
                }
            }
            let before = held;
            for (name, row) in staged {
                let relation = db.get_mut(name).ok_or_else(|| Error::Internal {
                    what: String::from("missing naive head relation"),
                })?;
                held += usize::from(relation.insert(row));
            }
            if held == before {
                break;
            }
            rounds -= 1;
        }
    }
    Ok(db)
}

fn solve<F: Facts>(
    facts: &F,
    db: &Sets<F::Node>,
    atom: &BodyAtom<<F::Lang as Language>::Atom>,
    env: Env<F::Node>,
    out: &mut Vec<Env<F::Node>>,
    budget: &Budget<<F::Lang as Language>::Error>,
) -> Result<(), FError<F>> {
    match atom {
        BodyAtom::Source(source) | BodyAtom::NegatedSource(source) => {
            let line = source.line;
            let mut inputs = Vec::new();
            for term in &source.args {
                let cost = match term {
                    Term::Text(text) => text.len().saturating_add(32),
                    Term::Var(name) => name.len().saturating_add(32),
                    Term::Int(_) => 32,
                };
                budget.charge(line, cost)?;
                inputs.push(bound(term, &env));
            }
            let mut rows = Vec::new();
            facts.solve(&source.value, line, &inputs, &mut rows)?;
            if rows.len() > MAX_ROWS {
                return Err(Error::TooManySourceRows { line, cap: MAX_ROWS });
            }
            let negative = matches!(atom, BodyAtom::NegatedSource(_));
            for row in rows {
                if let Some(next) = unify_all(&env, &source.args, &row, line, budget)? {
                    if negative {
                        return Ok(());
                    }
                    out.push(next);
                }
            }
            if negative {
                out.push(env);
            }
        }
        BodyAtom::App(app) if app.name == "lt" => {
            let [left, right] = app.args.as_slice() else {
                return Err(Error::BuiltinArity {
                    line: app.line,
                    name: app.name.clone(),
                    expected: 2,
                    got: app.args.len(),
                });
            };
            let number = |term: &Term| -> Result<i64, FError<F>> {
                budget.charge(app.line, 32)?;
                match bound(term, &env) {
                    Some(Value::Int(n)) => Ok(n),
                    Some(value) => Err(Error::BuiltinNotNumber {
                        line: app.line,
                        name: app.name.clone(),
                        arg: term_display(term),
                        what: value.what(),
                    }),
                    None => Err(Error::UnboundBuiltinArg {
                        line: app.line,
                        name: app.name.clone(),
                        arg: term_display(term),
                    }),
                }
            };
            if number(left)? < number(right)? {
                out.push(env);
            }
        }
        BodyAtom::App(app)
        | BodyAtom::Negation(app)
        | BodyAtom::Count(crate::CountAtom { inner: app, .. }) => {
            budget.charge(app.line, app.name.len())?;
            let rows = db.get(&app.name).ok_or_else(|| Error::UnknownRelation {
                line: app.line,
                name: app.name.clone(),
            })?;
            let mut count = 0i64;
            for row in rows {
                if let Some(next) = unify_all(&env, &app.args, row, app.line, budget)? {
                    if matches!(atom, BodyAtom::Negation(_)) {
                        return Ok(());
                    }
                    if matches!(atom, BodyAtom::App(_)) {
                        out.push(next);
                    }
                    // The database holds at most MAX_ROWS rows.
                    count += 1;
                }
            }
            if let BodyAtom::Count(c) = atom {
                let result = core::slice::from_ref(&c.result);
                if let Some(next) = unify_all(&env, result, &[Value::Int(count)], c.line, budget)? {
                    out.push(next);
                }
            } else if matches!(atom, BodyAtom::Negation(_)) {
                out.push(env);
            }
        }
    }
    Ok(())
}

fn bound<N: Clone>(term: &Term, env: &Env<N>) -> Option<Value<N>> {
    match term {
        Term::Var(var) => env.get(var).cloned(),
        Term::Text(text) => Some(Value::Text(std::sync::Arc::from(text.as_str()))),
        Term::Int(int) => Some(Value::Int(*int)),
    }
}

fn unify_all<N: Clone + PartialEq, S: core::error::Error + 'static>(
    env: &Env<N>,
    terms: &[Term],
    row: &[Value<N>],
    line: usize,
    budget: &Budget<S>,
) -> Result<Option<Env<N>>, Error<S>> {
    if terms.len() != row.len() {
        return Err(Error::Internal { what: std::format!("invalid row width at rules:{line}") });
    }
    // Charge even a failed match, before copying the environment.
    let cost = env.keys().fold(row_cost(row).saturating_add(64), |cost, name| {
        cost.saturating_add(96).saturating_add(name.len())
    });
    budget.charge(line, cost)?;
    let mut next = env.clone();
    for (term, value) in terms.iter().zip(row) {
        match term {
            Term::Var(var) => {
                budget.charge(line, var.len().saturating_add(96))?;
                if let Some(bound) = next.get(var) {
                    if bound != value {
                        return Ok(None);
                    }
                } else {
                    next.insert(var.clone(), value.clone());
                }
            }
            Term::Text(text) => {
                if !matches!(value, Value::Text(actual) if actual.as_ref() == text.as_str()) {
                    return Ok(None);
                }
            }
            Term::Int(n) => {
                if !matches!(value, Value::Int(actual) if actual == n) {
                    return Ok(None);
                }
            }
        }
    }
    Ok(Some(next))
}
