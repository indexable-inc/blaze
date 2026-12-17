//! An execution's path: its branches in order, which the next execution replays up to the last
//! one with an alternative left. A port of loom's `rt/path.rs` (loom 0.7.2), with loads branching
//! on a candidate's position (the candidates are a function of the path before them) and with a
//! replay and a random mode over the same branches.

use crate::{
    clock::{MAX_THREADS, Tid},
    rng::Rng,
};

pub(crate) mod schedules;

/// What a thread is at a schedule branch (loom's `path::Thread`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mark {
    /// It cannot run: blocked or ended.
    Disabled,
    /// It could run; nothing asks to explore it here.
    Skip,
    /// It could run but yielded.
    Yield,
    /// To be explored here.
    Pending,
    /// The one this execution runs.
    Active,
    /// Explored here already.
    Visited,
}

impl Mark {
    fn explore(&mut self) {
        if *self == Mark::Skip {
            *self = Mark::Pending;
        }
    }
}

/// Capture both sets before the scheduler promotes a yielder or DPOR changes the marks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Eligibility {
    ready: u8,
    yielded: u8,
}

const _: () = assert!(MAX_THREADS <= core::mem::size_of::<u8>() * 8, "one eligibility bit per thread");

impl Eligibility {
    fn from_marks(marks: &[Mark; MAX_THREADS]) -> Self {
        let mut sets = Self::default();
        for (thread, mark) in marks.iter().enumerate() {
            match mark {
                Mark::Disabled => {}
                Mark::Yield => sets.yielded |= 1 << thread,
                Mark::Active | Mark::Skip | Mark::Visited | Mark::Pending => sets.ready |= 1 << thread,
            }
        }
        sets
    }

    fn eligible(self) -> u8 {
        if self.ready == 0 { self.yielded } else { self.ready }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Schedule {
    /// Preemptions before this branch.
    preemptions: u8,
    /// The thread that runs here without a preemption, when one does.
    initial: Option<u8>,
    eligibility: Eligibility,
    threads: [Mark; MAX_THREADS],
    /// The schedule branch before this one.
    prev: Option<u32>,
    /// The first schedule branch of the run this one is in: the latest at or before it, along
    /// `prev`, that is the first or runs another thread than the one before it. Bounded DPOR
    /// backtracks there; kept per branch so that is one load, not a walk back.
    start: u32,
}

fn branch_index(at: usize) -> u32 {
    u32::try_from(at).unwrap_or_else(|_| crate::fail("blaze-check: branch position exceeds u32"))
}

fn load_letter(pos: u16) -> char {
    char::from_u32(u32::from(b'a') + u32::from(pos))
        .unwrap_or_else(|| crate::fail("blaze-check: invalid load letter"))
}

/// [`Schedule::start`] of a branch at `at` running `active`, after the schedule `prev`.
fn run_start(branches: &[Branch], at: u32, active: Option<usize>, prev: Option<u32>) -> u32 {
    let Some(prev) = prev else { return at };
    match branches.get(crate::index(prev)) {
        Some(Branch::Schedule(before)) if before.active() == active => before.start,
        Some(Branch::Schedule(_) | Branch::Load { .. } | Branch::Spurious(_)) => at,
        None => crate::fail("blaze-check: missing preceding branch"),
    }
}

impl Schedule {
    fn active(&self) -> Option<usize> {
        self.threads.iter().position(|&it| it == Mark::Active)
    }

    /// Preemptions up to and including this branch.
    fn preemptions(&self) -> u8 {
        match self.initial {
            Some(initial) if Some(usize::from(initial)) != self.active() => self.preemptions.saturating_add(1),
            Some(_) | None => self.preemptions,
        }
    }

    fn backtrack(&mut self, thread: Tid, bound: Option<u8>) {
        if self.initial.is_some() && bound.is_some_and(|bound| self.preemptions >= bound) {
            return;
        }
        let Some(mark) = self.threads.get_mut(thread) else { return };
        // A yielded thread cannot be chosen while another is runnable.
        // Backtrack through the alternatives that can make it runnable again.
        if !matches!(*mark, Mark::Disabled | Mark::Yield) {
            mark.explore();
        } else {
            for mark in &mut self.threads {
                mark.explore();
            }
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Branch {
    Schedule(Schedule),
    /// The store a load reads: `pos` of `len` candidates, newest first. `len` 0: not yet known
    /// (a replayed choice).
    Load {
        pos: u16,
        len: u16,
    },
    /// Whether a wait returns spuriously.
    Spurious(bool),
}

/// How the next branch is chosen.
pub(crate) enum Mode {
    /// Every alternative, depth first, as DPOR asks.
    Explore,
    /// The branches given, then stop.
    Replay,
    // Internal prefix used to extend a bounded DFS path.
    Prefix,
    // A replay branch failed validation.
    Invalid,
    /// Shuttle's PCT: threads by priority, `depth - 1` priority drops at random steps.
    Random(Pct),
}

pub(crate) struct Pct {
    rng: Rng,
    /// Each thread's priority; higher runs first.
    priority: [usize; MAX_THREADS],
    /// Schedule branches at which the running thread's priority drops below every other's.
    drops: Vec<u32>,
    steps: u32,
    lowest: usize,
}

impl Pct {
    /// A run's priorities and drops from `seed`, its drops kept in `drops` (a buffer reused
    /// across runs).
    pub(crate) fn new(seed: u64, depth: usize, steps: u32, mut drops: Vec<u32>) -> Pct {
        let mut rng = Rng::new(seed);
        // Reserve one strictly lower rank per requested drop, even for deep searches.
        let lowest = depth.saturating_sub(1);
        let mut priority = [0; MAX_THREADS];
        for (at, it) in priority.iter_mut().enumerate() {
            *it = lowest.checked_add(at)
                .unwrap_or_else(|| crate::fail("PCT depth exceeds the priority range"));
        }
        rng.shuffle(&mut priority);
        drops.clear();
        for _ in 1..depth {
            let step = u32::try_from(rng.below(u64::from(steps.max(1))))
                .unwrap_or_else(|_| crate::fail("blaze-check: invalid PCT drop"));
            drops.push(step + 1);
        }
        Pct { rng, priority, drops, steps: 0, lowest }
    }
}

/// Why a path cannot go on.
pub(crate) enum Stuck {
    /// More branches than the bound: a loop that waits without yielding, or a model too long.
    TooLong(usize),
    /// The execution differs from the one before it at the same point.
    Nondeterministic(usize, &'static str),
    /// A replayed choice that cannot be taken.
    BadReplay(usize, String),
}

/// A terminal `!` records that one more branch was requested after the last choice.
/// An ordinary trail of exactly the same length makes no such claim.
enum Limit {
    None,
    Expected,
    Reached,
}

pub(crate) struct Path {
    pub(crate) mode: Mode,
    bound: Option<u8>,
    max: usize,
    pos: usize,
    branches: Vec<Branch>,
    limit: Limit,
}

impl Path {
    pub(crate) fn new(mode: Mode, bound: Option<u8>, max: usize) -> Path {
        Path {
            mode, bound, max, pos: 0,
            branches: Vec::with_capacity(max.min(1 << 16)),
            limit: Limit::None,
        }
    }

    /// A path that replays `schedule` (as [`Path::trail`] wrote it).
    pub(crate) fn replay(schedule: &str, max: usize) -> Result<Path, String> {
        // alloc: a replayed path, once per model
        let mut branches = Vec::new();
        let (schedule, limit) = match schedule.strip_suffix('!') {
            Some("") => return Err(String::from("a branch limit before any choice is `@!`")),
            Some(trail) => (trail, Limit::Expected),
            None => (schedule, Limit::None),
        };
        let mut chars = if schedule == "@" { "" } else { schedule }.chars();
        let mut prev = None;
        while let Some(char) = chars.next() {
            // Count decoded branches, not bytes: "{30}" is one choice and "!" is a marker.
            if branches.len() == max {
                return Err(format!("schedule exceeds the configured limit of {max} branches"));
            }
            if branches.len() == crate::index(u32::MAX) {
                return Err(String::from("schedule length exceeds the u32 position range"));
            }
            let branch = match char {
                '0'..='7' | '.' => {
                    let mut threads = [Mark::Skip; MAX_THREADS];
                    if char != '.' {
                        let index = crate::index(u32::from(char) - u32::from('0'));
                        *threads.get_mut(index).ok_or_else(|| format!("invalid thread {char}"))? =
                            Mark::Active;
                    }
                    let at = u32::try_from(branches.len())
                        .map_err(|error| format!("schedule branch index exceeds u32: {error}"))?;
                    let active = threads.iter().position(|&it| it == Mark::Active);
                    let start = run_start(&branches, at, active, prev);
                    let schedule = Schedule {
                        preemptions: 0,
                        initial: None,
                        eligibility: Eligibility::default(),
                        threads,
                        prev,
                        start,
                    };
                    prev = Some(at);
                    Branch::Schedule(schedule)
                }
                'a'..='z' => Branch::Load {
                    pos: u16::try_from(u32::from(char) - u32::from('a'))
                        .map_err(|error| format!("invalid load letter: {error}"))?,
                    len: 0,
                },
                '{' => {
                    // alloc: parsing a replayed path, once per model
                    let mut digits = String::new();
                    loop {
                        match chars.next() {
                            Some('}') => break,
                            Some(chr) if chr.is_ascii_digit() => digits.push(chr),
                            Some(chr) => return Err(format!("invalid load choice digit {chr}")),
                            None => return Err(String::from("unterminated load choice")),
                        }
                    }
                    let pos = digits
                        .parse()
                        // alloc: a finding's or an error's text, made once, when the model stops
                        .map_err(|error| {
                            format!("`{{{digits}}}` in a schedule is not a load choice: {error}")
                        })?;
                    Branch::Load { pos, len: 0 }
                }
                '+' => Branch::Spurious(true),
                '-' => Branch::Spurious(false),
                // alloc: a finding's or an error's text, made once, when the model stops
                other => return Err(format!("`{other}` is not a branch of a schedule")),
            };
            branches.push(branch);
        }
        Ok(Path { mode: Mode::Replay, bound: None, max, pos: 0, branches, limit })
    }

    pub(crate) fn prefix(schedule: &str, max: usize) -> Result<Path, String> {
        let mut path = Self::replay(schedule, max)?;
        if matches!(path.limit, Limit::Expected) {
            return Err(String::from("a search prefix cannot end at a branch limit"));
        }
        path.mode = Mode::Prefix;
        Ok(path)
    }

    /// Readies the path for the random run `seed`, keeping its buffers: the same run as a new
    /// `Path::new(Mode::Random(Pct::new(seed, depth, steps, ..)), None, max)`.
    pub(crate) fn random(&mut self, seed: u64, depth: usize, steps: u32) {
        let drops = match &mut self.mode {
            Mode::Random(pct) => core::mem::take(&mut pct.drops),
            // alloc: the first random run's priority drops; later runs reuse them
            Mode::Replay | Mode::Invalid | Mode::Prefix | Mode::Explore => Vec::new(),
        };
        self.mode = Mode::Random(Pct::new(seed, depth, steps, drops));
        self.limit = Limit::None;
        self.bound = None;
        self.pos = 0;
        self.branches.clear();
    }

    pub(crate) fn pos(&self) -> usize {
        self.pos
    }

    pub(crate) fn len(&self) -> usize {
        self.branches.len()
    }

    fn traversed(&self) -> bool {
        self.pos == self.branches.len()
    }

    pub(crate) fn replay_complete(&self) -> bool {
        matches!(self.mode, Mode::Replay)
            && self.traversed()
            && !matches!(self.limit, Limit::Expected)
    }

    fn push(&mut self, branch: Branch) -> Result<(), Stuck> {
        if matches!(self.mode, Mode::Replay) {
            if matches!(self.limit, Limit::Expected) {
                self.limit = Limit::Reached;
                return Err(Stuck::TooLong(self.pos));
            }
            self.mode = Mode::Invalid;
            return Err(Stuck::BadReplay(self.pos, String::from("schedule ended early")));
        }
        if self.branches.len() >= self.max || self.branches.len() >= crate::index(u32::MAX) {
            self.limit = Limit::Reached;
            return Err(Stuck::TooLong(self.branches.len()));
        }
        self.branches.push(branch);
        Ok(())
    }

    fn last_schedule(&self) -> Option<u32> {
        self.branches.iter().rposition(|it| matches!(it, Branch::Schedule(_))).map(branch_index)
    }

    fn schedule(&self, at: u32) -> &Schedule {
        match self.branches.get(crate::index(at)) {
            Some(Branch::Schedule(it)) => it,
            Some(Branch::Load { .. } | Branch::Spurious(_)) | None => {
                crate::fail("blaze-check: invalid schedule link")
            }
        }
    }

    fn schedule_mut(&mut self, at: u32) -> &mut Schedule {
        match self.branches.get_mut(crate::index(at)) {
            Some(Branch::Schedule(it)) => it,
            Some(Branch::Load { .. } | Branch::Spurious(_)) | None => {
                crate::fail("blaze-check: invalid schedule link")
            }
        }
    }

    /// The thread to run next, from each thread's mark: the current one `Active` if it can
    /// run, else the first that can. `None`: no thread can run.
    pub(crate) fn branch_thread(
        &mut self,
        marks: [Mark; MAX_THREADS],
    ) -> Result<Option<Tid>, Stuck> {
        let eligibility = Eligibility::from_marks(&marks);
        if self.traversed() {
            let prev = self.last_schedule();
            let mut threads = marks;
            let mut active = threads.iter().position(|&it| it == Mark::Active);
            if let Mode::Random(pct) = &mut self.mode {
                let chosen = pct_choose(pct, eligibility.eligible(), self.pos)?;
                if let Some(at) = active {
                    let mark = threads.get_mut(at)
                        .ok_or(Stuck::Nondeterministic(self.pos, "invalid active thread"))?;
                    *mark = Mark::Skip;
                }
                if let Some(chosen) = chosen {
                    let mark = threads.get_mut(chosen)
                        .ok_or(Stuck::Nondeterministic(self.pos, "invalid PCT choice"))?;
                    *mark = Mark::Active;
                }
                active = chosen;
            } else if active.is_none() {
                if let Some(at) = threads.iter().position(|&it| it == Mark::Yield) {
                    // With no ready thread every yielder is eligible. Keep the
                    // alternatives visible to both DFS and DPOR backtracking.
                    for mark in &mut threads {
                        if *mark == Mark::Yield {
                            *mark = Mark::Skip;
                        }
                    }
                    let mark = threads.get_mut(at)
                        .ok_or(Stuck::Nondeterministic(self.pos, "invalid yielder"))?;
                    *mark = Mark::Active;
                    active = Some(at);
                }
            }
            // Thread zero starts the model. Even the first branch may follow a block.
            let current = prev.map_or(Some(0), |at| self.schedule(at).active());
            let initial = active.filter(|&it| Some(it) == current && marks.get(it) == Some(&Mark::Active))
                .map(crate::rt::thread_id);
            let preemptions = prev.map_or(0, |prev| self.schedule(prev).preemptions());
            let start = run_start(&self.branches, branch_index(self.branches.len()), active, prev);
            self.push(Branch::Schedule(Schedule {
                preemptions, initial, eligibility, threads, prev, start,
            }))?;
        }
        let at = self.pos;
        let replaying = matches!(self.mode, Mode::Replay | Mode::Prefix);
        let Some(Branch::Schedule(schedule)) = self.branches.get_mut(at) else {
            return Err(Stuck::Nondeterministic(at, "a thread switch where the path has a load"));
        };
        if replaying {
            schedule.eligibility = eligibility;
        } else if schedule.eligibility != eligibility {
            return Err(Stuck::Nondeterministic(at, "the set of runnable threads changed"));
        }
        let active = schedule.active();
        match active {
            Some(thread) if eligibility.eligible() & (1 << thread) == 0 => {
                if replaying {
                    // alloc: a finding's or an error's text, made once, when the model stops
                    return Err(Stuck::BadReplay(at, format!("thread {thread} cannot run here")));
                }
                Err(Stuck::Nondeterministic(at, "the thread the path runs here cannot run"))
            }
            None if eligibility.eligible() != 0 => {
                Err(Stuck::Nondeterministic(at, "no thread runs where one could"))
            }
            Some(_) | None => {
                if replaying {
                    // A replayed branch knows only its choice: the marks are this run's, but
                    // only the replayed thread may stay `Active`.
                    for (mark, &now) in schedule.threads.iter_mut().zip(&marks) {
                        if *mark != Mark::Active {
                            *mark = if now == Mark::Active { Mark::Skip } else { now };
                        }
                    }
                }
                self.pos += 1;
                Ok(active)
            }
        }
    }

    /// Which of `len` candidate stores a load reads.
    pub(crate) fn branch_load(&mut self, len: u16) -> Result<usize, Stuck> {
        if len == 0 {
            return Err(Stuck::Nondeterministic(self.pos, "a read with no eligible store"));
        }
        if len == 1 {
            return Ok(0);
        }
        if self.traversed() {
            let pos = match &mut self.mode {
                Mode::Random(pct) => u16::try_from(pct.rng.below(u64::from(len)))
                    .map_err(|_| Stuck::Nondeterministic(self.pos, "invalid load choice"))?,
                Mode::Explore | Mode::Replay | Mode::Invalid | Mode::Prefix => 0,
            };
            self.push(Branch::Load { pos, len })?;
        }
        let at = self.pos;
        match self.branches.get_mut(at).ok_or(Stuck::Nondeterministic(at, "missing load branch"))? {
            Branch::Load { pos, len: known } if *known == 0 => {
                if *pos >= len {
                    // alloc: a finding's or an error's text, made once, when the model stops
                    let why = format!("load choice {pos} of {len} stores");
                    return Err(Stuck::BadReplay(at, why));
                }
                self.pos += 1;
                *known = len;
                Ok(usize::from(*pos))
            }
            Branch::Load { pos, len: known } if *known == len => {
                self.pos += 1;
                Ok(usize::from(*pos))
            }
            Branch::Load { .. } => Err(Stuck::Nondeterministic(at, "a load with other stores")),
            Branch::Schedule(_) | Branch::Spurious(_) => Err(Stuck::Nondeterministic(at, "a load where the path switches threads")),
        }
    }

    /// Whether a wait returns spuriously here.
    pub(crate) fn branch_spurious(&mut self) -> Result<bool, Stuck> {
        if self.traversed() {
            let spur = match &mut self.mode {
                Mode::Random(pct) => pct.rng.one_in(2),
                Mode::Explore | Mode::Replay | Mode::Invalid | Mode::Prefix => false,
            };
            self.push(Branch::Spurious(spur))?;
        }
        let at = self.pos;
        match self.branches.get(at).ok_or(Stuck::Nondeterministic(at, "missing wake branch"))? {
            Branch::Spurious(spur) => {
                self.pos += 1;
                Ok(*spur)
            }
            Branch::Schedule(_) | Branch::Load { .. } => Err(Stuck::Nondeterministic(at, "a timed wait where the path has another branch")),
        }
    }

    /// Asks to explore `thread` at the schedule branch `point` (loom's `Path::backtrack`), and,
    /// with a preemption bound, at the last branch before it where the running thread changed:
    /// bounded DPOR must add that point to cover what the bound cuts.
    pub(crate) fn backtrack(&mut self, point: usize, thread: Tid) {
        if !matches!(self.mode, Mode::Explore) {
            return;
        }
        let bound = self.bound;
        let Some(point) = self.branches.iter().take(point.saturating_add(1))
            .rposition(|it| matches!(it, Branch::Schedule(_)))
        else {
            return;
        };
        let point = branch_index(point);
        self.schedule_mut(point).backtrack(thread, bound);
        if bound.is_none() {
            return;
        }
        // Loom's walk back from `point`'s previous schedule to the first that is the first or
        // runs another thread than the one before it: that branch's `start`.
        let Some(prev) = self.schedule(point).prev else { return };
        let start = self.schedule(prev).start;
        self.schedule_mut(start).backtrack(thread, bound);
    }

    /// Readies the next execution: the deepest branch with an alternative left takes it and
    /// the branches after it are dropped. `false`: every execution has been explored.
    pub(crate) fn step(&mut self) -> bool {
        self.pos = 0;
        self.limit = Limit::None;
        match &mut self.mode {
            Mode::Explore => {}
            Mode::Replay | Mode::Invalid | Mode::Prefix => return false,
            Mode::Random(_) => {
                self.branches.clear();
                return true;
            }
        }
        while let Some(last) = self.branches.last_mut() {
            match last {
                Branch::Schedule(schedule) => {
                    if let Some(active) = schedule.threads.iter_mut().find(|it| **it == Mark::Active) {
                        *active = Mark::Visited;
                    }
                    if let Some((next, mark)) = schedule.threads.iter_mut().enumerate()
                        .find(|(_, it)| **it == Mark::Pending)
                    {
                        *mark = Mark::Active;
                        let prev = schedule.prev;
                        let at = branch_index(self.branches.len()) - 1;
                        let start = run_start(&self.branches, at, Some(next), prev);
                        self.schedule_mut(at).start = start;
                        return true;
                    }
                }
                Branch::Load { pos, len } => {
                    *pos += 1;
                    if *pos < *len {
                        return true;
                    }
                }
                Branch::Spurious(spur) => {
                    if !*spur {
                        *spur = true;
                        return true;
                    }
                }
            }
            self.branches.pop();
        }
        false
    }

    /// The choices of this execution so far, as [`Path::replay`] reads them: a digit per
    /// thread switch, a letter per load (`a` the newest store; `{n}` past `z`), `+`/`-` per spurious
    /// wake choice. A finding before the first branch uses `@`. A branch limit appends `!`.
    pub(crate) fn trail(&self) -> String {
        let mut out = String::with_capacity(self.pos.min(1 << 16));
        if self.pos == 0 {
            out.push('@');
        }
        for branch in self.branches.iter().take(self.pos) {
            match branch {
                Branch::Schedule(schedule) => match schedule.active() {
                    Some(at) => out.push(char::from(b'0' + crate::rt::thread_id(at))),
                    None => out.push('.'),
                },
                Branch::Load { pos, .. } if *pos < 26 => out.push(load_letter(*pos)),
                // alloc: a finding's replayable trail, made once, when the model stops
                Branch::Load { pos, .. } => out.push_str(&format!("{{{pos}}}")),
                Branch::Spurious(spur) => out.push(if *spur { '+' } else { '-' }),
            }
        }
        if matches!(self.limit, Limit::Reached) {
            out.push('!');
        }
        out
    }
}

/// The enabled thread of highest priority, after this step's priority drop. A thread that
/// yielded runs only when no other can, so a spin loop lets the others on.
fn pct_choose(pct: &mut Pct, eligible: u8, pos: usize) -> Result<Option<Tid>, Stuck> {
    pct.steps = pct.steps.checked_add(1).ok_or(Stuck::TooLong(pos))?;
    let best = |pct: &Pct| {
        pct.priority.iter().enumerate()
            .filter(|(at, _)| eligible & (1 << *at) != 0)
            .max_by_key(|(_, priority)| **priority)
            .map(|(at, _)| at)
    };
    let Some(chosen) = best(pct) else { return Ok(None) };
    if pct.drops.contains(&pct.steps) {
        pct.lowest = pct.lowest.checked_sub(1)
            .ok_or(Stuck::Nondeterministic(pos, "PCT priority exhausted"))?;
        *pct.priority.get_mut(chosen)
            .ok_or(Stuck::Nondeterministic(pos, "invalid PCT thread"))? = pct.lowest;
        return Ok(best(pct));
    }
    Ok(Some(chosen))
}

#[cfg(test)]
mod tests {
    use super::{Branch, Mark, Mode, Path};
    use crate::{clock::MAX_THREADS, rng::Rng};

    impl Path {
        /// Loom's walk from schedule `at` back to the first schedule of its run: what
        /// `Schedule::start` keeps.
        fn walk_start(&self, at: u32) -> u32 {
            let mut curr = at;
            loop {
                match self.schedule(curr).prev {
                    Some(prev) if self.schedule(curr).active() == self.schedule(prev).active() => {
                        curr = prev
                    }
                    Some(_) | None => return curr,
                }
            }
        }

        fn check_starts(&self) {
            for (at, branch) in self.branches.iter().enumerate() {
                if let Branch::Schedule(schedule) = branch {
                    assert_eq!(
                        schedule.start,
                        self.walk_start(super::branch_index(at)),
                        "the start of schedule {at}"
                    );
                }
            }
        }
    }

    /// The threads at branch `pos` of every execution: a function of the position, as a
    /// deterministic model's are of the path before it.
    fn marks(seed: u64, pos: usize) -> [Mark; MAX_THREADS] {
        let mut rng = Rng::new(blaze_rng::mix(seed ^ (u64::from(super::branch_index(pos)) << 20)));
        let mut marks = [Mark::Disabled; MAX_THREADS];
        for mark in &mut marks[..3] {
            *mark = match rng.below(5) {
                0 => Mark::Disabled,
                1 => Mark::Yield,
                _ => Mark::Skip,
            };
        }
        let first = rng.index(3);
        if let Some(at) = (0..3).map(|it| (first + it) % 3).find(|&it| marks[it] == Mark::Skip) {
            marks[at] = Mark::Active;
        }
        marks
    }

    /// Every schedule's `start` is loom's walk, through branches, loads, backtracks and steps.
    #[test]
    fn a_schedule_keeps_the_start_of_its_run() {
        for seed in 0..64 {
            let mut path = Path::new(Mode::Explore, Some(2), 1000);
            let mut rng = Rng::new(seed);
            for _ in 0..200 {
                for _ in 0..24 {
                    let pos = path.pos();
                    if path.branch_thread(marks(seed, pos)).is_err() {
                        panic!("the path does not fit its marks at {pos}");
                    }
                    if blaze_rng::mix(seed ^ u64::from(super::branch_index(pos))) % 3 == 0 {
                        assert!(path.branch_load(2).is_ok());
                    }
                    let point = rng.index(path.pos());
                    if matches!(path.branches[point], Branch::Schedule(_)) {
                        path.backtrack(point, rng.index(3));
                    }
                    path.check_starts();
                }
                if !path.step() {
                    break;
                }
                path.check_starts();
            }
        }
    }
}
