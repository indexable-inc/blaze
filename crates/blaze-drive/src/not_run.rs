//! What did not run, grouped by the failure that stopped it (drive.md, D115).
//!
//! A task that failed `Why::Waited { on }` names only the need that stopped it directly. The
//! answer says what was not checked by CAUSE: each waited task is put under the first task down
//! its `on` chain that failed for a reason of its own (not `Waited`). A worker answers `Waited`
//! for any need that settled with no record, which includes a name DROPPED this run (its home
//! re-made without it: no failure entry); such an `on` is a cause of its own, `Cause::Dropped`.
//!
//! The caller names each cause by its item and maps each waited task to its crate (blaze-cli,
//! main.rs's failure printing); this file only groups, sans IO.

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use crate::key::Name;
use crate::task::{TaskFailure, Why};

/// The task a group of waited tasks comes down to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Cause {
    /// It failed this command for a reason of its own (its failure is in the list).
    Failed(Name),
    /// It was needed but dropped this run: no task of that name exists any more.
    Dropped(Name),
}

/// The tasks that did not run because of one cause, sorted by name (so by kind first).
#[blaze::linear]
#[derive(Debug)]
pub struct NotRun {
    pub cause: Cause,
    pub waited: Vec<Name>,
}

impl<'a> DropWith<Alloc<'a>> for NotRun {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.waited.drop_with(alloc);
    }
}

/// The failures cannot be grouped: a chain of `Waited` that comes back to itself. A drive
/// never makes one (a task waits only on a need that settled before it); it is refused by
/// name, never broken at a guess (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotRunError {
    Cycle { at: Name },
}

impl core::fmt::Display for NotRunError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NotRunError::Cycle { at } => {
                write!(f, "the failed tasks wait on each other in a ring through {at}: no cause can be named (not_run.rs, rule 3)")
            }
        }
    }
}

/// The waited tasks of `failures`, grouped by cause: groups sorted by cause, each group's tasks
/// sorted and without repeats. A cause with no waited task makes no group. `O(n log n)`
/// for `n` failures regardless of chain depth.
/// Release the returned groups with `drop_with_alloc_elems(alloc)` to free each waited list.
pub fn by_cause(failures: &[TaskFailure], alloc: Alloc<'_>) -> Result<Vec<NotRun>, NotRunError> {
    let sorted = with alloc = alloc { waited_pairs(failures) }?;
    let pairs = LinearGuard::new(sorted, |v: Vec<(Cause, Name)>| v.drop_with(alloc));
    let same_cause = |a: &(Cause, Name), b: &(Cause, Name)| a.0 == b.0;
    let mut result = LinearGuard::new(
        with alloc = alloc { Vec::with_capacity(pairs.chunk_by(same_cause).count()) },
        |v: Vec<NotRun>| v.drop_with_alloc_elems(alloc),
    );
    for group in pairs.chunk_by(same_cause) {
        let mut waited = with alloc = alloc { Vec::with_capacity(group.len()) };
        for (_, name) in group {
            if waited.last() != Some(name) {
                with alloc = alloc { waited.push(*name); }
            }
        }
        with alloc = alloc { result.push(NotRun { cause: group[0].0, waited }); }
    }
    Ok(LinearGuard::dismiss(result))
}

fn waited_pairs(failures: &[TaskFailure]) -> Result<Vec<(Cause, Name)>, NotRunError> using alloc: Alloc<'_> {
    #[derive(Clone, Copy)]
    enum State {
        Unvisited,
        Visiting,
        Done(Cause),
    }

    // (name, what it waited on), sorted by name: `None` for a failure of its own.
    let mut on = LinearGuard::new(Vec::with_capacity(failures.len()), |v: Vec<(Name, Option<Name>)>| v.drop_with(alloc));
    for failure in failures {
        let waited = match failure.why {
            Why::Waited { on } => Some(on),
            Why::NotBuilt | Why::Panicked { .. } | Why::Refused { .. } | Why::Changed => None,
        };
        on.push((failure.name, waited));
    }
    // A chain entering a repeated name follows its own failure first, then the
    // least waited-on name. Keep every reported edge for grouping below.
    on.sort_unstable();
    let mut state = LinearGuard::new(Vec::from_elem(State::Unvisited, on.len()), |v: Vec<State>| v.drop_with(alloc));
    let mut path = LinearGuard::new(Vec::new(), |v: Vec<usize>| v.drop_with(alloc));
    // (cause, waited task), one a waited failure.
    let waited_count = on.iter().filter(|(_, w)| w.is_some()).count();
    let mut pairs = LinearGuard::new(Vec::with_capacity(waited_count), |v: Vec<(Cause, Name)>| v.drop_with(alloc));
    for i in 0..on.len() {
        let (name, first) = on[i];
        let Some(mut next) = first else {
            state[i] = State::Done(Cause::Failed(name));
            continue;
        };
        let cause = match state[i] {
            State::Done(cause) => cause,
            State::Visiting => return Err(NotRunError::Cycle { at: name }),
            State::Unvisited => {
                path.clear();
                path.push(i);
                state[i] = State::Visiting;
                let resolved = loop {
                    let j = on.partition_point(|(name, _)| *name < next);
                    if j == on.len() || on[j].0 != next {
                        break Cause::Dropped(next);
                    }
                    match state[j] {
                        State::Done(cause) => break cause,
                        State::Visiting => return Err(NotRunError::Cycle { at: next }),
                        State::Unvisited => match on[j].1 {
                            None => {
                                let cause = Cause::Failed(on[j].0);
                                state[j] = State::Done(cause);
                                break cause;
                            }
                            Some(after) => {
                                state[j] = State::Visiting;
                                path.push(j);
                                next = after;
                            }
                        },
                    }
                };
                for &idx in path.iter() {
                    state[idx] = State::Done(resolved);
                }
                resolved
            }
        };
        pairs.push((cause, name));
    }
    pairs.sort_unstable();
    Ok(LinearGuard::dismiss(pairs))
}

#[cfg(test)]
#[path = "not_run_tests.rs"]
mod tests;
