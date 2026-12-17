//! The measures D161 is judged by (step 4): one asker's [`Counts`], and a body task's
//! [`Census`], which both the restart path and the ask path fill so one test reads them side by
//! side. Targets: `restarted_goals` 0, `entered_again` 0, `made_again` 0; `deepest` reported.
//! A measurement only: no answer, key or record depends on it.

use crate::gate::After;
use crate::need::{FACTS, Fact};

pub(crate) fn increment(counts: &mut [u64; FACTS], fact: Fact) {
    if let Some(count) = counts.get_mut(fact.index()) {
        *count = count.saturating_add(1);
    }
}

fn add_counts(counts: &mut [u64; FACTS], other: &[u64; FACTS]) {
    for (count, &n) in counts.iter_mut().zip(other.iter()) {
        *count = count.saturating_add(n);
    }
}

fn increases(mut counts: [u64; FACTS], before: &[u64; FACTS]) -> [u64; FACTS] {
    for (count, &n) in counts.iter_mut().zip(before.iter()) {
        *count = count.saturating_sub(n);
    }
    counts
}

/// What one asker did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Root asks, by fact.
    pub asked: [u64; FACTS],
    /// Needs met inside a maker's step, by fact.
    pub needed: [u64; FACTS],
    /// Facts this asker made, by fact.
    pub made: [u64; FACTS],
    pub failed: u64,
    /// Needs found published (read, not made).
    pub read: u64,
    /// Waits that parked.
    pub parked: u64,
    /// Maker steps taken.
    pub steps: u64,
    /// The deepest work stack.
    pub deepest: u32,
}

impl Counts {
    pub fn add(&mut self, o: &Counts) {
        add_counts(&mut self.asked, &o.asked);
        add_counts(&mut self.needed, &o.needed);
        add_counts(&mut self.made, &o.made);
        self.failed = self.failed.saturating_add(o.failed);
        self.read = self.read.saturating_add(o.read);
        self.parked = self.parked.saturating_add(o.parked);
        self.steps = self.steps.saturating_add(o.steps);
        self.deepest = self.deepest.max(o.deepest);
    }
}

/// A body task's census: how it met its facts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Census {
    /// Facts met after the body was entered, by fact. Of an item record ([`Fact::gated`]) one
    /// is a gap of the gate; the rest are expected and go through the one ask.
    pub after_entry: [u64; FACTS],
    /// Of those, the gate's gaps: item facts its set does not name ([`After::Gap`]).
    pub gaps: [u64; FACTS],
    /// Of those, item facts the gate's set names but did not settle before entry
    /// ([`After::Named`]): what settling the set takes away.
    pub named: [u64; FACTS],
    /// Entries into a body's check (every one, the first included), and of those the entries
    /// again after a need (target 0: on the restart path one per round past the first).
    pub entered: u64,
    pub entered_again: u64,
    /// Solver goals solved again after a fill (target 0; blaze-typeck `Solve::refills`).
    pub restarted_goals: u64,
    /// Facts made a second time under one key in one task (target 0): a restart's redone work.
    pub made_again: u64,
    /// The deepest work stack.
    pub deepest: u32,
}

impl Census {
    /// A need of `fact` met after entry, classed by the gate ([`GateSet::after_entry`](crate::GateSet::after_entry)).
    pub fn met_after_entry(&mut self, fact: Fact, after: After) {
        increment(&mut self.after_entry, fact);
        match after {
            After::Expected => {}
            After::Named => increment(&mut self.named, fact),
            After::Gap => increment(&mut self.gaps, fact),
        }
    }

    /// Increases since `before` (zero for counters that decreased, `deepest` is this one's).
    pub fn since(&self, before: &Census) -> Census {
        Census {
            after_entry: increases(self.after_entry, &before.after_entry),
            gaps: increases(self.gaps, &before.gaps),
            named: increases(self.named, &before.named),
            entered: self.entered.saturating_sub(before.entered),
            entered_again: self.entered_again.saturating_sub(before.entered_again),
            restarted_goals: self.restarted_goals.saturating_sub(before.restarted_goals),
            made_again: self.made_again.saturating_sub(before.made_again),
            deepest: self.deepest,
        }
    }

    pub fn add(&mut self, o: &Census) {
        add_counts(&mut self.after_entry, &o.after_entry);
        add_counts(&mut self.gaps, &o.gaps);
        add_counts(&mut self.named, &o.named);
        self.entered = self.entered.saturating_add(o.entered);
        self.entered_again = self.entered_again.saturating_add(o.entered_again);
        self.restarted_goals = self.restarted_goals.saturating_add(o.restarted_goals);
        self.made_again = self.made_again.saturating_add(o.made_again);
        self.deepest = self.deepest.max(o.deepest);
    }
}
