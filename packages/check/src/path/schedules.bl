//! The path's side of `explore::search` (test.md, S6 SCHEDULES): what a strategy needs from a
//! path's branches that only this module may read. Nothing here changes how [`Path`] explores
//! for `Builder::check`: the preemption-bounded search drives [`Mode::Prefix`] paths (a prefix
//! of choices, then each thread going on as far as it can), and a priority run is a
//! [`Mode::Random`] path built with [`super::Pct::new`].
//!
//! THE PREEMPTION-BOUNDED SEARCH ([`Bounded`]): a depth-first walk over every schedule with at
//! most `bound` preemptions, with no reduction. An execution replays a prefix and then runs
//! with no choice of its own (the running thread goes on; a load reads the newest store it may;
//! a timed wait does not time out). [`Bounded::absorb`] keeps one [`Frame`] per branch the
//! execution took: at a thread branch, the other threads that could run there and that the bound
//! lets it switch to. [`Bounded::next`] takes the deepest frame with an alternative left and
//! writes the prefix of the next execution as a schedule text ([`Path::trail`]'s form).
//!
//! A PREEMPTION is a switch away from a thread that could go on: at a branch whose `initial`
//! (the thread that ran at the branch before, if it can still run) is `Some` and is not the
//! thread chosen. A switch where the running thread cannot go on (blocked, ended) is free.
//! A thread that yielded is not offered (it runs when no other can, as everywhere in this crate:
//! `pct_choose`, `Mark::explore`), so a spin loop does not multiply the schedules.

use super::{Branch, Eligibility, Mode, Path};
use crate::rt::thread_id;

/// A bug planted in the preemption-bounded search, for the test that shows the search's own
/// test catches it (rule 8). Only `explore::search::tests` names anything but `None`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    /// The search as it is meant to be.
    None,
    /// Never preempts thread 0 (the closure's own thread, the first thread): a schedule that
    /// needs a switch away from it while it could go on is never run.
    SpareFirstThread,
}

/// One branch an execution took, with what is left to try there.
#[derive(Clone, Copy, Debug)]
enum Frame {
    Schedule {
        /// The thread run here; `None`: no thread could run.
        chosen: Option<u8>,
        /// The thread that goes on here without a preemption, when one does.
        initial: Option<u8>,
        /// Preemptions on the way to this branch, before its own choice.
        before: u8,
        /// Replay must offer the same choices, even those already explored.
        eligibility: Eligibility,
        /// The threads still to try here, one bit each.
        left: u8,
    },
    Load {
        pos: u16,
        len: u16,
    },
    Spurious(bool),
}

impl Frame {
    /// Preemptions up to and including this branch's choice; `None` for a branch that is not a
    /// thread switch (it adds nothing: the caller carries the count past it).
    fn after(&self) -> Option<u8> {
        match *self {
            Frame::Schedule { chosen, initial, before, .. } => match initial {
                Some(initial) if chosen != Some(initial) => Some(before.saturating_add(1)),
                Some(_) | None => Some(before),
            },
            Frame::Load { .. } | Frame::Spurious(_) => None,
        }
    }
}

/// The state of a preemption-bounded search between executions.
pub(crate) struct Bounded {
    bound: u8,
    plant: Plant,
    frames: Vec<Frame>,
    /// The prefix of the next execution, as `Path::replay` reads it.
    trail: String,
}

impl Bounded {
    pub(crate) fn new(bound: u8, plant: Plant) -> Bounded {
        // alloc: the search's frames and prefix, once per model, reused by every execution
        Bounded { bound, plant, frames: Vec::with_capacity(256), trail: String::with_capacity(256) }
    }

    /// The prefix the next execution replays (empty for the first).
    pub(crate) fn trail(&self) -> &str {
        &self.trail
    }

    /// Keeps a frame for each branch the execution on `path` took past the frames already kept
    /// (the prefix it replayed).
    pub(crate) fn absorb(&mut self, path: &Path) -> Result<(), String> {
        let mut preemptions = self.frames.iter().rev().find_map(Frame::after).unwrap_or(0);
        let suffix = path.branches.get(self.frames.len()..path.pos)
            .ok_or_else(|| String::from("blaze-check: incomplete DFS prefix"))?;
        // The serialized prefix carries choices only. A new alternative at a
        // replayed branch would never enter the frontier built on the first run.
        for (at, (frame, branch)) in self.frames.iter().zip(&path.branches).enumerate() {
            let same = match (frame, branch) {
                (Frame::Schedule { eligibility, .. }, Branch::Schedule(schedule)) => {
                    *eligibility == schedule.eligibility
                }
                (Frame::Load { len, .. }, Branch::Load { len: now, .. }) => len == now,
                (Frame::Spurious(_), Branch::Spurious(_)) => true,
                (Frame::Schedule { .. }, Branch::Load { .. } | Branch::Spurious(_))
                | (Frame::Load { .. }, Branch::Schedule(_) | Branch::Spurious(_))
                | (Frame::Spurious(_), Branch::Schedule(_) | Branch::Load { .. }) => false,
            };
            if !same {
                return Err(format!("blaze-check: DFS alternatives changed at branch {at}"));
            }
        }
        for branch in suffix {
            let frame = match branch {
                Branch::Schedule(schedule) => {
                    let chosen = schedule.active().map(thread_id);
                    let initial = schedule.initial;
                    let free = initial.is_none();
                    let spared = self.plant == Plant::SpareFirstThread && initial == Some(0);
                    let may_switch = free || (preemptions < self.bound && !spared);
                    let eligibility = schedule.eligibility;
                    let mut left = if may_switch { eligibility.eligible() } else { 0 };
                    if let Some(thread) = chosen {
                        left &= !(1 << thread);
                    }
                    let frame = Frame::Schedule {
                        chosen, initial, before: preemptions, eligibility, left,
                    };
                    if let Some(after) = frame.after() {
                        preemptions = after;
                    }
                    frame
                }
                &Branch::Load { pos, len } => Frame::Load { pos, len },
                &Branch::Spurious(spur) => Frame::Spurious(spur),
            };
            self.frames.push(frame);
        }
        Ok(())
    }

    /// Readies the next execution's prefix: the deepest frame with an alternative left takes
    /// it, the frames after it go. `false`: every schedule under the bound has run.
    pub(crate) fn next(&mut self) -> bool {
        while let Some(last) = self.frames.last_mut() {
            let took = match last {
                Frame::Schedule { chosen, left, .. } if *left != 0 => {
                    let thread = u8::try_from(left.trailing_zeros())
                        .unwrap_or_else(|_| crate::fail("blaze-check: invalid thread mask"));
                    *left &= !(1 << thread);
                    *chosen = Some(thread);
                    true
                }
                Frame::Schedule { .. } => false,
                Frame::Load { pos, len } => {
                    if *pos + 1 < *len {
                        *pos += 1;
                        true
                    } else {
                        false
                    }
                }
                Frame::Spurious(spur) => {
                    if *spur {
                        false
                    } else {
                        *spur = true;
                        true
                    }
                }
            };
            if took {
                self.write_trail();
                return true;
            }
            self.frames.pop();
        }
        false
    }

    /// The kept frames as `Path::replay` reads them (`Path::trail`'s form).
    fn write_trail(&mut self) {
        self.trail.clear();
        for frame in &self.frames {
            match *frame {
                Frame::Schedule { chosen: Some(thread), .. } => {
                    self.trail.push(char::from(b'0' + thread));
                }
                Frame::Schedule { chosen: None, .. } => self.trail.push('.'),
                Frame::Load { pos, .. } if pos < 26 => self.trail.push(super::load_letter(pos)),
                Frame::Load { pos, .. } => {
                    self.trail.push('{');
                    push_decimal(&mut self.trail, u64::from(pos));
                    self.trail.push('}');
                }
                Frame::Spurious(spur) => self.trail.push(if spur { '+' } else { '-' }),
            }
        }
    }
}

/// `n` in decimal, with no formatting machinery.
fn push_decimal(out: &mut String, n: u64) {
    let mut digits = [0u8; 20];
    let mut len = 0;
    let mut n = n;
    for digit in &mut digits {
        *digit = b'0' + u8::try_from(n % 10).unwrap_or_else(|_| crate::fail("invalid decimal digit"));
        len += 1;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for &digit in digits.iter().take(len).rev() {
        out.push(char::from(digit));
    }
}

/// The thread choices the random or priority run on `path` made (PCT's `k` once it ended);
/// 0 in any other mode.
pub(crate) fn random_steps(path: &Path) -> u32 {
    match &path.mode {
        Mode::Random(pct) => pct.steps,
        Mode::Explore | Mode::Prefix | Mode::Replay | Mode::Invalid => 0,
    }
}
