//! The shrinker: from a failing tape to the simplest tape that still fails the same way
//! (docs/plan/design/sim.md, "The design").
//!
//! A tape is simpler when it is shorter, and of two of one length, when its value at the first
//! difference is smaller ([`simpler`]); trailing zeros do not count, since a calm tail gives
//! them anyway. The [`Shrinker`] is a sans-IO state machine: `next` proposes a candidate, `ran`
//! takes the record its run made and whether it failed the same way. It runs passes in a fixed
//! order, as a round, until a whole round keeps nothing or its budget of runs is spent: cut the
//! tape, delete spans, delete blocks, zero blocks, lower each value, sort neighbours. It keeps
//! the candidate's record, never the candidate as proposed, and never proposes a tape twice.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::ops::Range;

use blaze_own::{Alloc, DropWith, Erased, cap::Vec, replace_linear, swap_linear};
use blaze_rng::{GAMMA, mix};

use crate::{Root, cap_slice};
use crate::board::u64_of;
use crate::tape::{Record, RecordIn, Span};

/// A bug a control plants in the shrinker, for a test's oracle to catch (rule dst-not-review).
/// Passed in by value through [`Shrinker::planted`].
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// The shrinker keeps a simpler candidate whether or not it failed.
    KeepsPassing,
    /// The shrinker keeps a failing candidate without asking whether its record is simpler.
    KeepsNotSimpler,
}

/// Whether tape `a` is simpler than `b`: trailing zeros cut from both, the shorter is simpler,
/// and of two of one length the one with the smaller value at the first difference.
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn simpler(a: &[u64], b: &[u64]) -> bool {
    let (a, b) = (trimmed(a), trimmed(b));
    match a.len().cmp(&b.len()) {
        core::cmp::Ordering::Less => true,
        core::cmp::Ordering::Greater => false,
        core::cmp::Ordering::Equal => a < b,
    }
}

/// `values` with its trailing zeros cut.
fn trimmed(mut values: &[u64]) -> &[u64] {
    while let Some((&0, rest)) = values.split_last() {
        values = rest;
    }
    values
}

/// The start of a fingerprint's low chain, mixed with the tape's length: the first 64 bits of
/// pi's fraction, a constant with no structure of its own to line up with a tape's values.
const LOW_START: u64 = 0x243f_6a88_85a3_08d3;

/// The start of a fingerprint's high chain, mixed with the low chain's first value: the next
/// 64 bits of pi's fraction, so the two chains start apart.
const HIGH_START: u64 = 0x1319_8a2e_0370_7344;

/// The rotation of the high chain before each value: odd, so over the steps it moves every bit
/// to every position, and far from 0 and 32, so the high chain does not track the low one.
const HIGH_ROTATION: u32 = 23;

/// A tape's 128-bit fingerprint: two SplitMix64 chains over its length and values, so two
/// tapes the shrinker proposed are told apart without keeping them.
fn fingerprint(values: &[u64]) -> u128 {
    let len = u64_of(values.len());
    let mut low = mix(len ^ LOW_START);
    let mut high = mix(low ^ HIGH_START);
    for &value in values {
        low = mix(low ^ value).wrapping_add(GAMMA);
        high = mix(high.rotate_left(HIGH_ROTATION) ^ value ^ low);
    }
    (u128::from(high) << u64::BITS) | u128::from(low)
}

/// The block sizes the block passes try at each position, largest first.
const BLOCKS: [usize; 4] = [8, 4, 2, 1];

/// The shrinker's passes, in the order a round runs them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pass {
    /// The best's first `len / 2`, then `len - 1` values.
    Cut,
    /// Each span of the best, longest first, its values removed.
    DeleteSpans,
    /// At each position from the back, blocks of [`BLOCKS`] values removed.
    DeleteBlocks,
    /// At each position, blocks of [`BLOCKS`] values set to 0.
    ZeroBlocks,
    /// Each nonzero value: 0, then a binary search for the least that still fails, then one less.
    Lower,
    /// Each neighbouring pair with the larger first, swapped.
    Sort,
}

/// Where the lowering of one value is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lowering {
    /// Try 0.
    Zero,
    /// `lo` is known not to fail the same way, `hi` (the best's value) does: try between.
    Between { lo: u64, hi: u64 },
    /// Try the value less one.
    MinusOne,
}

/// Whether some value lies strictly between the ends of `between`, so a binary search between
/// them has a value to try: `between.start` is a value known not to fail the same way,
/// `between.end` one that does.
const fn has_room(between: Range<u64>) -> bool {
    between.end > between.start.saturating_add(1)
}

/// Where a round is: the pass, the position in it (from the back for [`Pass::DeleteBlocks`]),
/// the block size, and for [`Pass::Lower`], the step at that position.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Cursor {
    pass: Pass,
    at: usize,
    size: usize,
    lowering: Lowering,
}

impl Cursor {
    const START: Cursor = Cursor::of(Pass::Cut);

    const fn of(pass: Pass) -> Cursor {
        Cursor { pass, at: 0, size: 0, lowering: Lowering::Zero }
    }
}

/// What building the candidate at the cursor gave.
enum Built {
    /// `candidate` holds the tape at the cursor.
    Candidate,
    /// The cursor moved on with no candidate (a block already zero, a pair in order).
    Moved,
    /// The pass has no position left.
    PassOver,
}

/// What one turn of `step`'s loop came to.
enum Turn {
    /// The cursor moved on: take another turn.
    Again,
    /// A candidate is ready in `candidate`, and proposed.
    Ready,
    /// The shrinker is done.
    Done,
}

/// How a candidate's run ended, against the failure being shrunk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Fails {
    /// It failed the same way: its record may become the best.
    TheSameWay,
    /// It passed, or failed another way.
    Otherwise,
}

/// What became of the candidate at the cursor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Fate {
    /// Its record became the best.
    Kept,
    /// It ran and was not kept, or was passed over unrun.
    Dropped,
}

/// The shrinker of the test engine (search.rs), in its root ([`Root`]).
pub type Shrinker = ShrinkerIn<Root>;

/// The shrinker of one failing case, its buffers in the allocator `A` its caller hands
/// ([`ShrinkerIn::new_in`]). `next` proposes, `ran` takes the result; it runs nothing.
pub struct ShrinkerIn<A: Allocator> {
    /// One owner for all five buffers, including across swaps of the best and last run.
    alloc: Erased<A>,
    /// The simplest failing tape so far, as its run recorded it, trailing zeros cut.
    best: Vec<u64>,
    /// The best's spans, longest first.
    spans: Vec<Span>,
    candidate: Vec<u64>,
    /// The last run's values, swapped into `best` when it is kept.
    values: Vec<u64>,
    /// Fingerprints of every tape proposed (and of each best), sorted: a sorted list, one
    /// allocation, searched by halves.
    seen: Vec<u128>,
    budget: u32,
    runs: u32,
    cursor: Cursor,
    /// Whether this round kept a candidate, so another round is worth running.
    kept_in_round: bool,
    /// A candidate was proposed and its run has not come back.
    waiting: bool,
    done: bool,
    #[cfg(test)]
    plant: Plant,
}

#[blaze::nonblocking(trusted = "Erased::handle uses Alloc::of to borrow the allocator header without invoking A")]
fn handle<A: Allocator>(owner: &Erased<A>) -> Alloc<'_> {
    owner.handle()
}

#[blaze::nonblocking(trusted = "The usize RawParts candidate buffer is reset and filled by copying words with the supplied allocator")]
fn rebuild<'a>(
    out: &'a mut Vec<u64>,
    left: &[u64],
    right: &[u64],
) -> &'a mut [u64] using alloc: Alloc<'_> {
    out.clear();
    out.extend_from_slice(left);
    out.extend_from_slice(right);
    out.as_mut_slice()
}

impl<A: Allocator> Drop for ShrinkerIn<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = handle(&self.alloc);
        replace_linear(&mut self.best, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.spans, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.candidate, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.values, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.seen, Vec::new()).drop_with(alloc);
    }
}

impl Shrinker {
    /// `new_in` in the test engine's root: the search's shrinker.
    #[blaze::nonblocking]
    pub fn new(record: &Record, runs: u32) -> Shrinker {
        ShrinkerIn::new_in(record, runs, Root::default())
    }

    /// `new` with a bug planted, for a control.
    #[cfg(test)]
    pub(crate) fn planted(record: &Record, runs: u32, plant: Plant) -> Shrinker {
        let mut shrinker = Shrinker::new(record, runs);
        shrinker.plant = plant;
        shrinker
    }
}

impl<A: Allocator + Clone> ShrinkerIn<A> {
    /// From the failing case's record (its values and spans), with a budget of runs, its
    /// buffers in `alloc`.
    #[blaze::nonblocking]
    pub fn new_in<B: Allocator>(record: &RecordIn<B>, runs: u32, alloc: A) -> ShrinkerIn<A> {
        let mut shrinker = ShrinkerIn {
            alloc: Erased::new(alloc),
            best: Vec::new(),
            spans: Vec::new(),
            candidate: Vec::new(),
            values: Vec::new(),
            seen: Vec::new(),
            budget: runs,
            runs: 0,
            cursor: Cursor::START,
            kept_in_round: false,
            waiting: false,
            done: false,
            #[cfg(test)]
            plant: Plant::None,
        };
        with alloc = handle(&shrinker.alloc) {
            record.values_cap(&mut shrinker.best);
        }
        shrinker.take_spans(record);
        let first = fingerprint(shrinker.best());
        shrinker.remember(first);
        shrinker
    }
}

impl<A: Allocator> ShrinkerIn<A> {
    /// The next candidate, or `None` when a whole round of passes kept nothing or the budget is
    /// spent. Never proposes a tape it proposed before, nor one that is not simpler than the best.
    /// Called again before `ran`, it gives the same candidate.
    #[blaze::nonblocking]
    pub fn next(&mut self) -> Option<&[u64]> {
        if self.step() { Some(self.candidate()) } else { None }
    }

    /// The candidate's run. It becomes the best when `same` and its recorded values are simpler
    /// than the best's; its spans replace the best's.
    /// An unsolicited or inconsistent result ends shrinking and keeps the last verified best.
    #[blaze::nonblocking]
    #[expect(
        blaze::bool_param,
        reason = "public API of the crate, kept as it is: `same` is the caller's comparison of failure origins, and it becomes `Fails` at once"
    )]
    pub fn ran<B: Allocator>(&mut self, record: &RecordIn<B>, same: bool) {
        let fails = if same { Fails::TheSameWay } else { Fails::Otherwise };
        if self.consider(record, fails).is_err() {
            self.waiting = false;
            self.done = true;
        }
    }

    /// Let the search keep the full trace of exactly the candidate the shrinker accepted.
    #[blaze::nonblocking]
    pub(crate) fn consider<B: Allocator>(
        &mut self,
        record: &RecordIn<B>,
        fails: Fails,
    ) -> Result<Fate, &'static str> {
        if !self.waiting {
            return Err("blaze-sim: ShrinkerIn::ran without a pending candidate");
        }
        #[cfg(test)]
        match self.plant {
            // This control deliberately runs the candidate on a seeded tail.
            Plant::KeepsNotSimpler => record.check_prefix(self.candidate())?,
            Plant::None | Plant::KeepsPassing => record.check_replay(self.candidate())?,
        }
        #[cfg(not(test))]
        record.check_replay(self.candidate())?;
        self.waiting = false;
        self.runs += 1;
        with alloc = handle(&self.alloc) {
            record.values_cap(&mut self.values);
        }
        let fate = self.keeps(fails);
        if fate == Fate::Kept {
            swap_linear(&mut self.best, &mut self.values);
            self.take_spans(record);
            self.kept_in_round = true;
            let best = fingerprint(self.best());
            self.remember(best);
        }
        self.move_on(fate);
        Ok(fate)
    }

    /// The simplest failing tape so far, as recorded, trailing zeros cut.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn best(&self) -> &[u64] {
        cap_slice(&self.best)
    }

    /// The runs spent.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn runs(&self) -> u32 {
        self.runs
    }

    /// The candidate `step` made ready.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn candidate(&self) -> &[u64] {
        cap_slice(&self.candidate)
    }

    /// Makes the next candidate ready in `candidate`; false when the shrinker is done. Bounded:
    /// every turn of its loop moves the cursor on or starts the one new round a call may start,
    /// so two rounds' positions bound it.
    #[blaze::nonblocking]
    pub(crate) fn step(&mut self) -> bool {
        if self.waiting {
            return true;
        }
        if self.done {
            return false;
        }
        let bound = round_bound(self.best.len(), self.spans.len())
            .saturating_mul(2)
            .saturating_add(STEP_MARGIN);
        for _ in 0..bound {
            match self.turn() {
                Turn::Again => {}
                Turn::Ready => return true,
                Turn::Done => return false,
            }
        }
        // Treat exhaustion of the work budget like exhaustion of the run budget.
        self.done = true;
        false
    }

    /// One turn of `step`: the budget, then the candidate at the cursor.
    fn turn(&mut self) -> Turn {
        if self.runs >= self.budget {
            self.done = true;
            return Turn::Done;
        }
        match self.build() {
            Built::Moved => Turn::Again,
            Built::PassOver => self.pass_over(),
            Built::Candidate => self.offer(),
        }
    }

    /// On to the next pass; after the last, a new round if this one kept a candidate, else done.
    fn pass_over(&mut self) -> Turn {
        if self.next_pass() {
            return Turn::Again;
        }
        if !self.kept_in_round {
            self.done = true;
            return Turn::Done;
        }
        self.kept_in_round = false;
        self.cursor = Cursor::START;
        Turn::Again
    }

    #[blaze::nonblocking(trusted = "Truncating usize RawParts for u64 only shortens the initialized prefix")]
    fn trim_candidate(&mut self) {
        let kept = trimmed(self.candidate()).len();
        self.candidate.truncate(kept);
    }

    /// Proposes the built candidate, trailing zeros cut, when it is simpler than the best and
    /// was not proposed before; else drops it and moves on.
    fn offer(&mut self) -> Turn {
        self.trim_candidate();
        if !self.proposes() {
            self.move_on(Fate::Dropped);
            return Turn::Again;
        }
        let print = fingerprint(self.candidate());
        if !self.remember(print) {
            // Proposed before, and not kept then: it does not fail the same way.
            self.move_on(Fate::Dropped);
            return Turn::Again;
        }
        self.waiting = true;
        Turn::Ready
    }

    /// Whether the candidate may be proposed: it is simpler than the best.
    fn proposes(&self) -> bool {
        simpler(self.candidate(), self.best())
    }

    /// Whether the run in `values` is kept: it failed the same way and is simpler than the best.
    fn keeps(&self, fails: Fails) -> Fate {
        let simpler = simpler(cap_slice(&self.values), self.best());
        #[cfg(test)]
        let (fails, simpler) = match self.plant {
            Plant::KeepsPassing => (Fails::TheSameWay, simpler),
            Plant::KeepsNotSimpler => (fails, true),
            Plant::None => (fails, simpler),
        };
        match fails {
            Fails::TheSameWay if simpler => Fate::Kept,
            Fails::TheSameWay | Fails::Otherwise => Fate::Dropped,
        }
    }

    /// Adds a fingerprint; false when it was there already.
    #[blaze::nonblocking(trusted = "Inserting a fingerprint shifts u128 words in usize RawParts using the shrinker's allocator for growth")]
    fn remember(&mut self, print: u128) -> bool {
        let Err(at) = cap_slice(&self.seen).binary_search(&print) else { return false };
        with alloc = handle(&self.alloc) {
            self.seen.insert_shift(at, print);
        }
        true
    }

    /// The record's spans as the best's, longest first, then by start.
    #[blaze::pure(trusted = "slice::sort_unstable_by on Span with a pure comparator never blocks, suspends, or mutates ambient state")]
    fn take_spans<B: Allocator>(&mut self, record: &RecordIn<B>) {
        self.spans.clear();
        with alloc = handle(&self.alloc) {
            self.spans.extend_from_slice(&record.spans);
        }
        self.spans.sort_unstable_by(|a, b| {
            let (a_len, b_len) = (a.end.saturating_sub(a.start), b.end.saturating_sub(b.start));
            b_len.cmp(&a_len).then(a.start.cmp(&b.start)).then(a.end.cmp(&b.end))
        });
    }

    /// The candidate at the cursor, into `candidate`.
    fn build(&mut self) -> Built {
        let Cursor { pass, at, size, lowering } = self.cursor;
        match pass {
            Pass::Cut => self.build_cut(at),
            Pass::DeleteSpans => self.build_delete_span(at),
            Pass::DeleteBlocks => self.build_delete_block(at, size),
            Pass::ZeroBlocks => self.build_zero_block(at, size),
            Pass::Lower => self.build_lower(at, lowering),
            Pass::Sort => self.build_sort(at),
        }
    }

    /// [`Pass::Cut`]: the best's first half at position 0, all but its last value at 1.
    fn build_cut(&mut self, at: usize) -> Built {
        let len = self.best.len();
        let keep = match at {
            0 => len / 2,
            1 => len.saturating_sub(1),
            2.. => return Built::PassOver,
        };
        self.remove(keep..len)
    }

    /// [`Pass::DeleteSpans`]: the best with span `at` removed, cut to the best's length.
    fn build_delete_span(&mut self, at: usize) -> Built {
        let len = self.best.len();
        let Some(span) = cap_slice(&self.spans).get(at) else { return Built::PassOver };
        let covered = span.range();
        let (start, end) = (covered.start.min(len), covered.end.min(len));
        if start >= end {
            self.move_on(Fate::Dropped);
            return Built::Moved;
        }
        self.remove(start..end)
    }

    /// [`Pass::DeleteBlocks`]: the best with the block of size `BLOCKS[size]` that ends `at`
    /// values from its back removed.
    fn build_delete_block(&mut self, at: usize, size: usize) -> Built {
        let len = self.best.len();
        if at >= len {
            return Built::PassOver;
        }
        let end = len - at;
        let Some(&width) = BLOCKS.get(size) else { return Built::PassOver };
        let start = end.saturating_sub(width);
        self.remove(start..end)
    }

    fn copy_best(&mut self) -> &mut [u64] {
        with alloc = handle(&self.alloc) {
            rebuild(&mut self.candidate, cap_slice(&self.best), &[])
        }
    }

    /// [`Pass::ZeroBlocks`]: the best with the block of size `BLOCKS[size]` at `at` set to 0,
    /// unless it is 0 already.
    fn build_zero_block(&mut self, at: usize, size: usize) -> Built {
        let len = self.best.len();
        if at >= len {
            return Built::PassOver;
        }
        let Some(&width) = BLOCKS.get(size) else { return Built::PassOver };
        let end = at.saturating_add(width).min(len);
        let Some(block) = self.best().get(at..end) else { return Built::PassOver };
        let mut all_zero = true;
        for &value in block {
            if value != 0 {
                all_zero = false;
                break;
            }
        }
        if all_zero {
            self.move_on(Fate::Dropped);
            return Built::Moved;
        }
        let Some(block) = self.copy_best().get_mut(at..end) else { return Built::PassOver };
        block.fill(0);
        Built::Candidate
    }

    /// [`Pass::Lower`]: the best with its value at `at` lowered as `lowering` says.
    fn build_lower(&mut self, at: usize, lowering: Lowering) -> Built {
        let Some(&value) = self.best().get(at) else { return Built::PassOver };
        if value == 0 {
            self.cursor.at += 1;
            self.cursor.lowering = Lowering::Zero;
            return Built::Moved;
        }
        let to = match lowering {
            Lowering::Zero => 0,
            Lowering::Between { lo, hi } => {
                if !has_room(lo..hi) {
                    self.cursor.lowering = Lowering::MinusOne;
                    return Built::Moved;
                }
                lo + (hi - lo) / 2
            }
            Lowering::MinusOne => value - 1,
        };
        let Some(slot) = self.copy_best().get_mut(at) else { return Built::PassOver };
        *slot = to;
        Built::Candidate
    }

    /// [`Pass::Sort`]: the best with the pair at `at` swapped, when its larger value is first.
    fn build_sort(&mut self, at: usize) -> Built {
        let (Some(&left), Some(&right)) = (self.best().get(at), self.best().get(at + 1)) else {
            return Built::PassOver;
        };
        if left <= right {
            self.move_on(Fate::Dropped);
            return Built::Moved;
        }
        self.copy_best().swap(at, at + 1);
        Built::Candidate
    }

    /// The best with `cut` removed, into `candidate`.
    fn remove(&mut self, cut: Range<usize>) -> Built {
        let best = cap_slice(&self.best);
        let (Some(left), Some(right)) = (best.get(..cut.start), best.get(cut.end..)) else {
            return Built::PassOver;
        };
        with alloc = handle(&self.alloc) {
            rebuild(&mut self.candidate, left, right);
        }
        Built::Candidate
    }

    /// The cursor after the candidate at it ran (or was passed over, as dropped). A kept
    /// candidate leaves the cursor where it was, so the pass goes on from the same position
    /// against the new best; one dropped moves it to the next.
    fn move_on(&mut self, fate: Fate) {
        match self.cursor.pass {
            Pass::Cut | Pass::DeleteSpans | Pass::Sort => match fate {
                Fate::Kept => {}
                Fate::Dropped => self.cursor.at += 1,
            },
            Pass::DeleteBlocks | Pass::ZeroBlocks => match fate {
                Fate::Kept => {}
                Fate::Dropped => {
                    self.cursor.size += 1;
                    if self.cursor.size == BLOCKS.len() {
                        self.cursor.size = 0;
                        self.cursor.at += 1;
                    }
                }
            },
            Pass::Lower => self.lowered(fate),
        }
    }

    /// The lowering of the value at the cursor after a try.
    fn lowered(&mut self, fate: Fate) {
        let at = self.cursor.at;
        let next = match self.cursor.lowering {
            Lowering::Zero => match fate {
                Fate::Kept => None,
                Fate::Dropped => match self.best().get(at) {
                    Some(&value) if has_room(0..value) => {
                        Some(Lowering::Between { lo: 0, hi: value })
                    }
                    Some(_) | None => None,
                },
            },
            Lowering::Between { lo, hi } => {
                let (lo, hi) = match fate {
                    // The best now holds what the run recorded there, at most the try.
                    Fate::Kept => (lo, self.best().get(at).copied().unwrap_or(0)),
                    Fate::Dropped => (lo + (hi - lo) / 2, hi),
                };
                match has_room(lo..hi) {
                    false => Some(Lowering::MinusOne),
                    true => Some(Lowering::Between { lo, hi }),
                }
            }
            Lowering::MinusOne => None,
        };
        match next {
            Some(lowering @ (Lowering::Zero | Lowering::Between { .. } | Lowering::MinusOne)) => {
                self.cursor.lowering = lowering;
            }
            None => {
                self.cursor.at += 1;
                self.cursor.lowering = Lowering::Zero;
            }
        }
    }

    /// On to the next pass of the round; false after the last.
    fn next_pass(&mut self) -> bool {
        let next = match self.cursor.pass {
            Pass::Cut => Pass::DeleteSpans,
            Pass::DeleteSpans => Pass::DeleteBlocks,
            Pass::DeleteBlocks => Pass::ZeroBlocks,
            Pass::ZeroBlocks => Pass::Lower,
            Pass::Lower => Pass::Sort,
            Pass::Sort => return false,
        };
        self.cursor = Cursor::of(next);
        true
    }
}

/// Turns a call of `step` may take past two rounds' bound: a margin over [`round_bound`]'s
/// count, so that count being exact is not what keeps `step` from its panic.
const STEP_MARGIN: u64 = 4;

/// The turns of [`Pass::Cut`]: its two tries (half the tape, all but its last value) and its
/// pass-over.
const CUT_TURNS: u64 = 3;

/// The most turns [`Pass::Lower`] takes at one position: the try of 0, at most 64 halvings of
/// the range (one per bit of a `u64`), the move to `Lowering::MinusOne` and the try of one
/// less: 67, and one to spare.
const LOWER_TURNS: u64 = 68;

/// One pass-over for each of a round's six passes (the variants of [`Pass`]).
const PASS_OVERS: u64 = 6;

/// The most turns one round of passes takes over a tape of `len` values with `spans` spans:
/// each position's tries and moves in each pass, and a pass-over per pass.
fn round_bound(len: usize, spans: usize) -> u64 {
    let positions = u64_of(len).saturating_add(1);
    let block_sizes = u64_of(BLOCKS.len());
    // Spans: a try or a move each. Blocks, twice: each size a position. Sort: a try or a move a
    // position.
    CUT_TURNS
        .saturating_add(u64_of(spans).saturating_mul(2))
        .saturating_add((2 * block_sizes + LOWER_TURNS + 1).saturating_mul(positions))
        .saturating_add(PASS_OVERS)
}
