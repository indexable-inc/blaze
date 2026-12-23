//! A child `Cx` never has a later deadline than its parent: whatever tree of `until`, `span`,
//! scopes and tasks a plan grows from the root, each context's deadline is at or before the one
//! it was made from, so by induction before the root's.
//!
//! Plant: [`Plant::UntilWidens`], `until` taking the deadline it is given.

use std::time::Duration;

use blaze_mem::Frame;
use blaze_sim::{Config, Tape};

use super::{check, control, root, world};
use crate::{Plant, cx::Cx};

/// A task's frame in this test: small, as its tasks allocate nothing.
const FRAME: usize = 1 << 16;

#[derive(Clone, Copy, Debug)]
enum Make {
    /// `until` this many milliseconds from now.
    Until(u64),
    Span,
    Scope,
    Task,
}

#[derive(Debug)]
struct Plan {
    seed: u64,
    /// Each context made: how, and from which earlier one (an index into those made so far,
    /// the root first).
    makes: Vec<(Make, usize)>,
}

fn plan(tape: &Tape) -> Plan {
    let seed = tape.next_u64("sim seed");
    let budget_ms = u64::try_from(super::BUDGET.as_millis()).expect("test budget in milliseconds");
    let makes = (0..tape.int_in(1..=32u64, "makes"))
        .enumerate()
        .map(|(made, _)| {
            let make = match tape.int_in(0..=3u64, "make") {
                // Up to twice the root's budget: some later than it.
                0 => Make::Until(tape.int_in(0..=2 * budget_ms, "until ms")),
                1 => Make::Span,
                2 => Make::Scope,
                _ => Make::Task,
            };
            (make, tape.int_in(0..=made, "from"))
        })
        .collect();
    Plan { seed, makes }
}

fn run(plan: &Plan, plant: Plant) -> Result<(), String> {
    let io = world(plan.seed, plant);
    let clock = io.need_clock().map_err(|e| format!("harness: {e}"))?;
    let mut made: Vec<Cx> = vec![root(&io)];
    for (at, &(make, from)) in plan.makes.iter().enumerate() {
        let parent = &made[from];
        let child = match make {
            Make::Until(ms) => parent.until(clock.after(Duration::from_millis(ms))),
            Make::Span => parent.span("child"),
            Make::Scope => parent.scoped(),
            Make::Task => {
                let frame = Frame::with_reserve(FRAME, blaze_mem::Tag::Frames).map_err(|e| format!("harness: {e:?}"))?;
                parent.task("task", frame, u32::try_from(at).expect("at most 32 contexts") + 1)
            }
        };
        if child.deadline() > parent.deadline() {
            return Err(format!(
                "context {at} ({make:?} of context {from}) has deadline {:?}, later than its parent's {:?}",
                child.deadline(),
                parent.deadline()
            ));
        }
        if child.cancelled() != parent.cancelled() {
            return Err(format!("context {at} ({make:?}) is cancelled where its parent is not, or the other way"));
        }
        made.push(child);
        // Time passes between makes, as it does in a program.
        io.with_sim(|sim| sim.advance(Duration::from_millis(7)));
    }
    Ok(())
}

/// The invariant: a child `Cx` never has a later deadline than its parent. Whatever tree of
/// `until`, `span`, scopes and tasks grows from the root, each context's deadline is at or
/// before the one it was made from.
#[test]
fn a_child_context_never_has_a_later_deadline() {
    blaze_sim::check(Config::cases(200), |tape| check(plan(tape), run));
}

#[test]
fn the_oracle_catches_until_that_widens() {
    control(Plant::UntilWidens, plan, run);
}
