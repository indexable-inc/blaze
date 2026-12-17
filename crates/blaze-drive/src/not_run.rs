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
    let mut result = LinearGuard::new(Vec::new(), |v: Vec<NotRun>| v.drop_with_alloc_elems(alloc));
    let mut remaining = pairs.iter().copied().peekable();
    while let Some((cause, name)) = remaining.next() {
        let mut waited = Vec::new();
        with alloc = alloc { waited.push(name); }
        while matches!(remaining.peek(), Some(pair) if pair.0 == cause) {
            if let Some((_, next)) = remaining.next() {
                if waited.last() != Some(&next) {
                    with alloc = alloc { waited.push(next); }
                }
            }
        }
        with alloc = alloc { result.push(NotRun { cause, waited }); }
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

    // Keep traversal state with its edge. The sorted edge array stays fixed
    // throughout the walk, so the path can hold direct references to its cells.
    type Edge = (Name, Option<Name>, core::cell::Cell<State>);
    let mut on = LinearGuard::new(Vec::new(), |v: Vec<Edge>| v.drop_with(alloc));
    for failure in failures {
        let waited = match failure.why {
            Why::Waited { on } => Some(on),
            Why::NotBuilt | Why::Panicked { .. } | Why::Refused { .. } | Why::Changed => None,
        };
        on.push((failure.name, waited, core::cell::Cell::new(State::Unvisited)));
    }
    // Prefer a failure of its own, then the least waited-on name.
    on.sort_unstable_by_key(|edge| (edge.0, edge.1));
    let mut path = LinearGuard::new(Vec::new(), |v: Vec<&core::cell::Cell<State>>| v.drop_with(alloc));
    let mut pairs = LinearGuard::new(Vec::new(), |v: Vec<(Cause, Name)>| v.drop_with(alloc));
    for (name, first, state) in on.iter() {
        let Some(mut next) = *first else {
            state.set(State::Done(Cause::Failed(*name)));
            continue;
        };
        let cause = match state.get() {
            State::Done(cause) => cause,
            State::Visiting => return Err(NotRunError::Cycle { at: *name }),
            State::Unvisited => {
                path.clear();
                path.push(state);
                state.set(State::Visiting);
                let resolved = loop {
                    let j = on.partition_point(|edge| edge.0 < next);
                    let Some((_, after, target)) = on.get(j).filter(|edge| edge.0 == next) else {
                        break Cause::Dropped(next);
                    };
                    match target.get() {
                        State::Done(cause) => break cause,
                        State::Visiting => return Err(NotRunError::Cycle { at: next }),
                        State::Unvisited => match *after {
                            None => {
                                let cause = Cause::Failed(next);
                                target.set(State::Done(cause));
                                break cause;
                            }
                            Some(following) => {
                                target.set(State::Visiting);
                                path.push(target);
                                next = following;
                            }
                        },
                    }
                };
                for visited in path.iter() {
                    visited.set(State::Done(resolved));
                }
                resolved
            }
        };
        pairs.push((cause, *name));
    }
    pairs.sort_unstable();
    Ok(LinearGuard::dismiss(pairs))
}

#[cfg(test)]
#[path = "not_run_tests.rs"]
mod tests;
