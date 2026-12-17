//! The search: the sans-IO engine of a check (docs/plan/design/sim.md, "The design").
//!
//! A [`Search`] proposes the cases of a run and takes back what each drew and how it ended; it
//! runs nothing itself. It runs a given tape alone, or a given seed alone, or the seeds
//! `first..first + cases`. On the first failure it hands the failing tape to the
//! [`Shrinker`](crate::shrink::Shrinker), runs the least tape it found once more on a calm tail,
//! and ends on a [`Verdict`]. Every phase is bounded: by the cases, by the shrinker's runs, and
//! by the choices one case may draw.

#![blaze::sans_io]

use blaze_own::{DropWith, cap::Vec as CapVec, replace_linear};
use blaze_rng::SplitMix64;

use crate::board::u64_of;
#[cfg(test)]
use crate::shrink;
use crate::limits::{Point, PointId};
use crate::observe::{ObserveMode, Tally};
use crate::shrink::{Fails, Fate, Shrinker};
use crate::tape::{Choice, Record, Tail, Tape};
use crate::text::{self, TextError};

/// The setting that gives one seed to run alone.
pub const SEED: &str = "BLAZE_SIM_SEED";
/// The setting that gives how many cases to run.
pub const SEEDS: &str = "BLAZE_SIM_SEEDS";
/// The setting that gives one tape to run alone.
pub const TAPE: &str = "BLAZE_SIM_TAPE";

/// What a search runs and how far it may go.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    /// Cases to run: seeds `first..first + cases`.
    pub cases: u32,
    pub first: u64,
    /// Runs the shrinker may spend; 0 reports the first failure as it was found.
    pub shrink_runs: u32,
    pub most_choices: u32,
    pub given: Given,
    /// Points some case has to reach, or the check fails, as text. Deprecated (D165): a point is
    /// a typed value now, required with `must_reach_points`.
    pub must_reach: &'static [&'static str],
    /// Typed reach points (limits.rs, [`points!`](crate::points)) some passing case has to reach,
    /// or the run ends `Verdict::Unreached` naming each missed point's path.
    pub must_reach_points: &'static [PointId],
    /// What the search does with what it observed of its passing cases (observe.rs): print it
    /// (`ObserveMode::Observe`, the default) or, once built, fail on it.
    pub observe: ObserveMode,
}

impl Config {
    /// 256 cases from seed 0, 1,000 shrink runs, `Tape::MOST_CHOICES`, nothing given, observed.
    pub const DEFAULT: Config = Config {
        cases: 256,
        first: 0,
        shrink_runs: 1000,
        most_choices: Tape::MOST_CHOICES,
        given: Given::NOTHING,
        must_reach: &[],
        must_reach_points: &[],
        observe: ObserveMode::Observe,
    };

    /// What the search does with what it observed (observe.rs).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn observe(mut self, mode: ObserveMode) -> Config {
        self.observe = mode;
        self
    }

    /// [`Config::DEFAULT`] with `cases` cases.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn cases(cases: u32) -> Config {
        let mut config = Config::DEFAULT;
        config.cases = cases;
        config
    }

    /// The first seed of the run.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn first(mut self, seed: u64) -> Config {
        self.first = seed;
        self
    }

    /// The runs the shrinker may spend.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn shrink_runs(mut self, runs: u32) -> Config {
        self.shrink_runs = runs;
        self
    }

    /// The most choices one case may draw.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn most_choices(mut self, most: u32) -> Config {
        self.most_choices = most;
        self
    }

    /// Points some passing case has to reach, as text. Deprecated (D165): declare the points with
    /// [`points!`](crate::points), note them with `Tape::reach` and require them with
    /// [`Config::must_reach_points`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn must_reach(mut self, points: &'static [&'static str]) -> Config {
        self.must_reach = points;
        self
    }

    /// Typed reach points some passing case has to reach: `&[LogPoint::Full.id()]`, or every
    /// point of an enum with `<LogPoint as Point>::IDS`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn must_reach_points(mut self, points: &'static [PointId]) -> Config {
        self.must_reach_points = points;
        self
    }

    /// What the person gave from outside, in place of what this config had.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::nonblocking]
    pub fn given(mut self, given: Given) -> Config {
        self.given = given;
        self
    }
}

/// What the person gave from outside. At most one of a tape, a seed or a positive count.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Given {
    /// Run this seed alone (and shrink it if it fails).
    pub seed: Option<u64>,
    /// Run this many cases in place of `Config::cases`.
    pub seeds: Option<u32>,
    /// Run this tape alone, calm past its end, with no shrinking.
    pub tape: Option<Vec<u64>>,
}

impl Given {
    pub const NOTHING: Given = Given { seed: None, seeds: None, tape: None };

    /// From the three settings' texts (`BLAZE_SIM_SEED`, `BLAZE_SIM_SEEDS`, `BLAZE_SIM_TAPE`).
    /// A number is decimal digits only; a count of 0 is refused, as is a tape with a seed or a
    /// count, and a seed with a count (the seed runs alone, so the count would mean nothing).
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn parse(
        seed: Option<&str>,
        seeds: Option<&str>,
        tape: Option<&str>,
    ) -> Result<Given, GivenError> {
        let seed = match seed {
            Some(value) => Some(number_u64(SEED, value)?),
            None => None,
        };
        let seeds = match seeds {
            Some(value) => {
                let n = number_u64(SEEDS, value)?;
                let n = u32::try_from(n).map_err(|_| GivenError::NotANumber {
                    setting: SEEDS,
                    value: value.to_owned(),
                })?;
                Some(n)
            }
            None => None,
        };
        Self::validate_selection(seed, seeds, tape.is_some())?;
        let tape = match tape {
            Some(text) => Some(text::parse(text).map_err(|error| GivenError::Tape { error })?),
            None => None,
        };
        Ok(Given { seed, seeds, tape })
    }

    // Public fields let callers construct the same selection without parsing the environment.
    #[blaze::pure]
    #[blaze::nonblocking]
    fn validate_selection(
        seed: Option<u64>,
        seeds: Option<u32>,
        has_tape: bool,
    ) -> Result<(), GivenError> {
        if seeds == Some(0) {
            return Err(GivenError::ZeroSeeds);
        }
        if has_tape && seed.is_some() {
            return Err(GivenError::TapeWith { setting: SEED });
        }
        if has_tape && seeds.is_some() {
            return Err(GivenError::TapeWith { setting: SEEDS });
        }
        if seed.is_some() && seeds.is_some() {
            return Err(GivenError::SeedWithSeeds);
        }
        Ok(())
    }
}

/// A setting's value as a decimal `u64`: digits only, no sign, no space.
fn number_u64(setting: &'static str, value: &str) -> Result<u64, GivenError> {
    let refused = || GivenError::NotANumber { setting, value: value.to_owned() };
    let bytes = value.as_bytes();
    if bytes.is_empty() {
        return Err(refused());
    }
    let mut out = 0u64;
    for &byte in bytes {
        if !byte.is_ascii_digit() {
            return Err(refused());
        }
        out = out
            .checked_mul(10)
            .and_then(|n| n.checked_add(u64::from(byte - b'0')))
            .ok_or_else(refused)?;
    }
    Ok(out)
}

/// Names the setting and its value, and why it was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GivenError {
    /// The setting is not a decimal number its type holds.
    NotANumber { setting: &'static str, value: String },
    /// `BLAZE_SIM_TAPE` is not a tape.
    Tape { error: TextError },
    /// `BLAZE_SIM_TAPE` was given with `setting`, which it excludes.
    TapeWith { setting: &'static str },
    /// `BLAZE_SIM_SEEDS` is 0.
    ZeroSeeds,
    /// `BLAZE_SIM_SEED` was given with `BLAZE_SIM_SEEDS`, which it excludes.
    SeedWithSeeds,
}

impl core::fmt::Display for GivenError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            GivenError::NotANumber { setting, value } => {
                write!(f, "`{setting}` is `{value}`, which is not a decimal number in range")
            }
            GivenError::Tape { error } => write!(f, "`{TAPE}` is not a tape: {error}"),
            GivenError::TapeWith { setting } => {
                write!(f, "`{TAPE}` is a whole case, so it excludes `{setting}`: give one of them")
            }
            GivenError::ZeroSeeds => write!(f, "`{SEEDS}` is 0: a check of no cases tests nothing"),
            GivenError::SeedWithSeeds => {
                write!(
                    f,
                    "`{SEED}` runs one seed alone, so it excludes `{SEEDS}`: give one of them"
                )
            }
        }
    }
}

impl core::error::Error for GivenError {}

/// How a case ended, as the driver saw it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ended {
    Passed,
    Failed(Failure),
    Discarded,
}

impl Ended {
    pub(crate) fn check_record(&self, record: &Record, most: u32) -> Result<(), &'static str> {
        if !u32::try_from(record.choices.len()).is_ok_and(|len| len <= most) {
            return Err("blaze-sim: record exceeds the configured choice bound");
        }
        if record.overran && !matches!(self, Ended::Failed(_)) {
            return Err("blaze-sim: a choice overrun must be reported as a failure");
        }
        if record.discarded && matches!(self, Ended::Passed) {
            return Err("blaze-sim: a discarded case cannot pass");
        }
        Ok(())
    }
}

/// A case's failure: where it came from and what it said.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    pub origin: Origin,
    pub text: String,
}

/// What broke a case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Broke {
    /// The oracle saw the invariant broken: a finding.
    Oracle(String),
    /// The test itself went wrong (a model out of step, a bound of the harness's own).
    Harness(String),
}

/// The person's form of a broken case: `the oracle: <why>` or `the harness: <why>`.
impl blaze_text::Show for Broke {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        let (by, why) = match self {
            Broke::Oracle(why) => ("the oracle: ", why),
            Broke::Harness(why) => ("the harness: ", why),
        };
        out.put_str(by);
        out.put_str(why);
    }
}

/// The bridge for `{}` and `core::error::Error`: the text is [`blaze_text::Show`]'s.
impl core::fmt::Display for Broke {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// One message fragment for [`Broke::oracle_parts`] or [`Broke::harness_parts`].
/// Each closure writes to the same output, once, in slice order.
pub type SaidPart<'a> = &'a dyn Fn(&mut dyn blaze_text::Put);

#[doc(hidden)]
pub use blaze_text::{Put as __Put, Show as __Show};

/// The text of a [`broke!`](crate::broke): every part in order, through blaze-text, into the
/// failure's own `String` (the one copy the old `Broke::Oracle(format!(..))` made too, with no
/// `core::fmt` in between).
#[doc(hidden)]
pub fn said(parts: &[SaidPart<'_>]) -> String {
    /// The failure's `String` as a [`blaze_text::Put`] for the length of one message.
    struct Into<'s>(&'s mut String);
    impl blaze_text::Put for Into<'_> {
        fn put_str(&mut self, text: &str) {
            self.0.push_str(text);
        }
    }
    let mut text = String::new();
    let mut sink = Into(&mut text);
    for part in parts {
        part(&mut sink);
    }
    text
}

/// A [`Broke`] from parts, each a [`blaze_text::Show`], written one after another with no
/// format string: `broke!(oracle: "len ", table.len(), " against ", model.len())` is
/// `Broke::Oracle(format!("len {} against {}", table.len(), model.len()))`, and
/// `broke!(harness: ..)` is `Broke::Harness(..)`. `{:?}` of a part is `blaze_text::Dbg(&x)`;
/// a type with only `Display` is `blaze_text::Shown`'s other side, `bstd::test::Disp(&x)`.
/// The parts are evaluated in order, once, when the macro runs (a `Broke` is built only on a
/// failure, so this is the failure's cost alone).
#[macro_export]
macro_rules! broke {
    (oracle: $($part:expr),+ $(,)?) => {
        $crate::Broke::oracle_parts(&[
            $(&|o: &mut dyn $crate::search::__Put| $crate::search::__Show::show(&$part, o)),+
        ])
    };
    (harness: $($part:expr),+ $(,)?) => {
        $crate::Broke::harness_parts(&[
            $(&|o: &mut dyn $crate::search::__Put| $crate::search::__Show::show(&$part, o)),+
        ])
    };
}

impl Broke {
    /// Build a finding from writers, e.g. `Broke::oracle_parts(&[&|out| out.put_str("lost row")])`.
    pub fn oracle_parts(parts: &[SaidPart<'_>]) -> Self {
        Self::Oracle(said(parts))
    }

    /// Build a harness failure from the same ordered writers as [`Self::oracle_parts`].
    pub fn harness_parts(parts: &[SaidPart<'_>]) -> Self {
        Self::Harness(said(parts))
    }

    /// The oracle's finding from text already written, a blaze-own `String<A>` (blaze-text's
    /// `text_in(alloc, |out| ..)`) or a `&str`, in place of `Broke::Oracle(format!(..))`, which
    /// goes through `core::fmt`. Cost: one copy of the text into the failure's own `String`,
    /// which the search keeps for the report; it allocates in the global heap, as every `Broke`
    /// does.
    pub fn oracle(why: impl AsRef<str>) -> Broke {
        Broke::Oracle(String::from(why.as_ref()))
    }
}

impl core::error::Error for Broke {}

/// What broke a case, typed (D165): the oracle's finding as a value of its own error type `E`
/// (the component's typed error, or a small invariant enum the test defines), or the harness's
/// own fault. A control names the invariant it must trip as a pattern over `E`
/// ([`plants!`](crate::plants)), never as words of a message; `E`'s `Display` is only what a
/// person reads. [`Broke`] is the untyped form, kept while callers move.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Broken<E> {
    /// The oracle saw the invariant `E` broken: a finding.
    Oracle(E),
    /// The test itself went wrong (a model out of step, a bound of the harness's own). The text is
    /// for a person; nothing matches on it.
    Harness(String),
}

impl<E: core::fmt::Display> core::fmt::Display for Broken<E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Broken::Oracle(broken) => write!(f, "the oracle: {broken}"),
            Broken::Harness(why) => write!(f, "the harness: {why}"),
        }
    }
}

impl<E: core::fmt::Display + core::fmt::Debug> core::error::Error for Broken<E> {}

/// Where a failure came from: two failures are the same when their origins are equal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Origin {
    /// A panic, at `file:line:column`.
    Panic { at: String },
    /// `Broke::Oracle`.
    Oracle,
    /// `Broke::Harness`.
    Harness,
    /// An `Err` of another type.
    Error,
    /// The case drew more than its bound.
    Overran,
}

/// Which part of a search a case belongs to: the tests' view of the order of a search's stages.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {
    Given,
    Generate,
    Shrink,
    Final,
}

/// The case to run next.
pub struct Proposal<'s> {
    /// The part of the search this case belongs to: the tests' view of the order of a search's
    /// stages, read by nothing else, so it exists only in test builds.
    #[cfg(test)]
    pub phase: Phase,
    pub prefix: &'s [u64],
    pub tail: Tail,
}

/// What a search wants next: a case run, or nothing, since it is done.
pub enum Next<'s> {
    Run(Proposal<'s>),
    Done(&'s Verdict),
}

/// A run that found no failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Passed {
    pub cases: u32,
    pub discarded: u32,
    pub choices: u64,
}

/// A run that found a failure, with the least tape it shrank it to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failed {
    /// The seed of the case that failed first; `None` for a given tape.
    pub seed: Option<u64>,
    /// Which case it was, from 1, of `cases`.
    pub case: u32,
    pub cases: u32,
    pub failure: Failure,
    /// Choices the failing case drew before shrinking.
    pub first_len: u32,
    /// The least failing case, as its last run recorded it.
    pub least: Record,
    pub shrink_runs: u32,
}

/// What a search found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Passed(Passed),
    Failed(Failed),
    /// The least tape, run once more, did not fail the same way: the case reads something
    /// outside its tape.
    NotAFunction {
        seed: Option<u64>,
        tape: Vec<u64>,
        first: Failure,
        again: Ended,
    },
    /// No case drew a choice: it is no property test.
    DrewNothing {
        cases: u32,
    },
    AllDiscarded {
        cases: u32,
    },
    /// Points of `Config::must_reach` no passing case reached.
    Unreached {
        cases: u32,
        missing: Vec<&'static str>,
    },
    /// A given tape that did not fit the case: values lowered, or never drawn.
    Misfit {
        clamped: u32,
        unused: u32,
        ended: Ended,
    },
}

/// A bug a control plants in the search or its shrinker, for a test's oracle to catch (rule
/// dst-not-review). Passed in by value through [`Search::planted`].
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// The shrinker keeps a simpler candidate whether or not it failed.
    KeepsPassing,
    /// The shrinker keeps a failing candidate without asking whether its record is simpler, and
    /// the search runs each candidate on a seeded tail, so a record is longer than its candidate.
    KeepsNotSimpler,
    /// The search reports the least case as proposed, its choices cut to the prefix it was
    /// given, not as its run recorded it.
    ReportsProposed,
    /// The search skips the final run and reports the shrinker's best as a failure.
    SkipsFinalRun,
}

/// The shrinker's half of a search's plant: the bug it plants in the shrinker, if any.
#[cfg(test)]
fn shrinker_plant(plant: Plant) -> shrink::Plant {
    match plant {
        Plant::KeepsPassing => shrink::Plant::KeepsPassing,
        Plant::KeepsNotSimpler => shrink::Plant::KeepsNotSimpler,
        Plant::None | Plant::ReportsProposed | Plant::SkipsFinalRun => shrink::Plant::None,
    }
}

/// The first case's identity and the failure of the current best tape.
struct Found {
    seed: Option<u64>,
    case: u32,
    failure: Failure,
    first_len: u32,
}

enum Stage {
    Given(Vec<u64>),
    Generate,
    Shrink(Found, Shrinker),
    Final(Found, Shrinker),
    Done(Verdict),
}

/// The engine of one check: `next` proposes a case, `ran` takes how it went, until `next` says
/// it is done and gives the verdict.
pub struct Search {
    config: Config,
    /// The seed of the first case; the run is `first_seed..first_seed + count`.
    first_seed: u64,
    /// Cases the run has: one for a given seed or tape.
    count: u32,
    stage: Stage,
    proposed: bool,
    /// Cases run so far, before any failure.
    ran: u32,
    passed: u32,
    discarded: u32,
    choices: u64,
    /// Whether some case drew a choice.
    drew: bool,
    /// The points passing cases reached, each once.
    reached: CapVec<&'static str>,
    /// What the passing cases of the run drew (observe.rs).
    tally: Tally,
    /// The best's full trace, including calm choices omitted from the replay prefix.
    expected: CapVec<Choice>,
    #[cfg(test)]
    plant: Plant,
}

impl Drop for Search {
    fn drop(&mut self) {
        let alloc = crate::root_alloc();
        replace_linear(&mut self.reached, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.expected, CapVec::new()).drop_with(alloc);
    }
}

impl Search {
    /// A search of `config`. A `Given` mixing selections or requesting zero seeds panics
    /// with the same reason as `Given::parse`. `ObserveMode::Enforce` is judged by the driver once the
    /// search is done (check.rs `enforced`), from `tally`; the search itself observes either way.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn new(mut config: Config) -> Search {
        let given = &mut config.given;
        if let Err(error) = Given::validate_selection(given.seed, given.seeds, given.tape.is_some()) {
            panic!("blaze-sim: {error}");
        }
        let (stage, first_seed, count) = match (given.tape.take(), given.seed) {
            (Some(tape), Some(_) | None) => (Stage::Given(tape), 0, 1),
            (None, Some(seed)) => (Stage::Generate, seed, 1),
            (None, None) => (Stage::Generate, config.first, given.seeds.unwrap_or(config.cases)),
        };
        let mut search = Search {
            config,
            first_seed,
            count,
            stage,
            proposed: false,
            ran: 0,
            passed: 0,
            discarded: 0,
            choices: 0,
            drew: false,
            reached: CapVec::new(),
            tally: Tally::new(),
            expected: CapVec::new(),
            #[cfg(test)]
            plant: Plant::None,
        };
        if matches!(search.stage, Stage::Generate) && search.count == 0 {
            search.finish(Reach::Asked);
        }
        search
    }

    /// `new` with a bug planted, for a control.
    #[cfg(test)]
    pub(crate) fn planted(config: Config, plant: Plant) -> Search {
        let mut search = Search::new(config);
        search.plant = plant;
        search
    }

    /// A search that starts at a failure another phase found (the guided phase, guided.rs): it
    /// shrinks `record`, the failing case's record, and runs the least tape once more, as it does
    /// for a failure of its own. The failure has no seed, since a guided case is a tape; `case` is
    /// which case it was, from 1, of `config.cases`, the cases that phase ran.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub(crate) fn after_failure(
        config: Config,
        record: &Record,
        failure: Failure,
        case: u32,
    ) -> Search {
        let mut search = Search::new(config.given(Given::NOTHING));
        // `new` of a run of no cases is already done: what follows replaces that.
        search.ran = case;
        search.drew = true;
        let found = Found { seed: None, case, failure, first_len: choices_of(record) };
        if search.config.shrink_runs == 0 {
            let cases = search.count;
            search.done(Verdict::Failed(Failed {
                seed: None,
                case,
                cases,
                failure: found.failure,
                first_len: found.first_len,
                least: record.clone(),
                shrink_runs: 0,
            }));
            return search;
        }
        search.stage = Stage::Shrink(found, Shrinker::new(record, search.config.shrink_runs));
        search.expect_trace(record);
        search
    }

    fn expect_trace(&mut self, record: &Record) {
        self.expected.clear();
        with alloc = crate::root_alloc() {
            self.expected.extend_from_slice(&record.choices);
        }
    }

    /// The most choices a case of this search may draw.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn most_choices(&self) -> u32 {
        self.config.most_choices
    }

    /// What the passing cases of the run drew so far (observe.rs); whole once the search is done.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn tally(&self) -> &Tally {
        &self.tally
    }

    /// The points the passing cases of the run reached so far, each once, in the order first
    /// reached: typed points (`Tape::reach`) as their ids' paths, and the deprecated text points.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn reached(&self) -> &[&'static str] {
        &self.reached
    }

    /// Whether some passing case of the run reached the typed point `point`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn reached_point<
        #[blaze::pure]
        #[blaze::nopanic]
        #[blaze::noalloc]
        #[blaze::nonblocking]
        P: Point,
    >(
        &self,
        point: P,
    ) -> bool {
        has_str(self.reached.as_slice(), point.id().path())
    }

    /// The most cases this search proposes: its cases, its shrink runs and the final run.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn most_runs(&self) -> u64 {
        u64::from(self.count) + u64::from(self.config.shrink_runs) + 1
    }

    /// The case to run next, or the verdict once the search is done. Called again before `ran`,
    /// it proposes the same case.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn next(&mut self) -> Next<'_> {
        if matches!(self.stage, Stage::Shrink(..)) {
            self.step_shrink();
        }
        self.proposed = !self.is_done();
        match &self.stage {
            Stage::Given(prefix) => {
                Next::Run(Proposal {
                    #[cfg(test)]
                    phase: Phase::Given,
                    prefix,
                    tail: Tail::Calm,
                })
            }
            Stage::Generate => {
                let seed = self.seed_of(self.ran);
                Next::Run(Proposal {
                    #[cfg(test)]
                    phase: Phase::Generate,
                    prefix: &[],
                    tail: Tail::Seeded(SplitMix64::new(seed)),
                })
            }
            Stage::Shrink(_, shrinker) => {
                #[cfg(test)]
                let tail = match self.plant {
                    Plant::KeepsNotSimpler => {
                        Tail::Seeded(SplitMix64::new(u64::from(shrinker.runs())))
                    }
                    Plant::None
                    | Plant::KeepsPassing
                    | Plant::ReportsProposed
                    | Plant::SkipsFinalRun => Tail::Calm,
                };
                #[cfg(not(test))]
                let tail = Tail::Calm;
                Next::Run(Proposal {
                    #[cfg(test)]
                    phase: Phase::Shrink,
                    prefix: shrinker.candidate(),
                    tail,
                })
            }
            Stage::Final(_, shrinker) => Next::Run(Proposal {
                #[cfg(test)]
                phase: Phase::Final,
                prefix: shrinker.best(),
                tail: Tail::Calm,
            }),
            Stage::Done(verdict) => Next::Done(verdict),
        }
    }

    fn harness_failure(&self, message: &str) -> Verdict {
        let (seed, case, first_len, shrink_runs) = match &self.stage {
            Stage::Given(_) => (None, 1, 0, 0),
            Stage::Generate => (Some(self.seed_of(self.ran)), self.ran.saturating_add(1), 0, 0),
            Stage::Shrink(found, shrinker) | Stage::Final(found, shrinker) => {
                (found.seed, found.case, found.first_len, shrinker.runs())
            }
            Stage::Done(_) => (None, self.ran, 0, 0),
        };
        Verdict::Failed(Failed {
            seed,
            case,
            cases: self.count,
            failure: Failure { origin: Origin::Harness, text: String::from(message) },
            first_len,
            least: Record::new(),
            shrink_runs,
        })
    }

    pub(crate) fn run_limit(&mut self) -> Verdict {
        let verdict = self.harness_failure("blaze-sim: the search exceeded its run limit");
        self.done(verdict.clone());
        verdict
    }

    /// What the case `next` proposed drew, and how it ended. Invalid results fail the harness.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn ran(&mut self, record: &Record, ended: Ended) {
        if !self.proposed {
            self.done(self.harness_failure("blaze-sim: Search::ran without a pending proposal"));
            return;
        }
        if let Err(message) = ended.check_record(record, self.config.most_choices) {
            self.done(self.harness_failure(message));
            return;
        }
        if let Stage::Given(prefix) = &self.stage {
            if let Err(message) = record.check_replay(prefix) {
                self.done(self.harness_failure(message));
                return;
            }
        }
        self.proposed = false;
        match core::mem::replace(&mut self.stage, Stage::Generate) {
            Stage::Given(_) => self.ran_given(record, ended),
            Stage::Generate => self.ran_case(record, ended),
            Stage::Shrink(mut found, mut shrinker) => {
                let fails = match &ended {
                    Ended::Failed(failure) if failure.origin == found.failure.origin => {
                        Fails::TheSameWay
                    }
                    Ended::Failed(..) | Ended::Passed | Ended::Discarded => Fails::Otherwise,
                };
                let fate = match shrinker.consider(record, fails) {
                    Ok(fate) => fate,
                    Err(message) => {
                        self.stage = Stage::Shrink(found, shrinker);
                        self.done(self.harness_failure(message));
                        return;
                    }
                };
                if fate == Fate::Kept {
                    self.expect_trace(record);
                    if let Ended::Failed(failure) = ended {
                        found.failure = failure;
                    }
                }
                self.stage = Stage::Shrink(found, shrinker);
            }
            Stage::Final(found, shrinker) => self.ran_final(found, &shrinker, record, ended),
            Stage::Done(verdict) => self.done(verdict),
        }
    }

    /// The seed of case `index` (from 0) of the run.
    fn seed_of(&self, index: u32) -> u64 {
        self.first_seed.wrapping_add(u64::from(index))
    }

    /// Moves the shrinker on to its next candidate; when it has none, on to the final run.
    fn step_shrink(&mut self) {
        let Stage::Shrink(_, shrinker) = &mut self.stage else { return };
        if shrinker.step() {
            return;
        }
        let Stage::Shrink(found, shrinker) = core::mem::replace(&mut self.stage, Stage::Generate) else {
            return;
        };
        #[cfg(test)]
        let skips_final_run = self.plant == Plant::SkipsFinalRun;
        #[cfg(not(test))]
        let skips_final_run = false;
        if skips_final_run {
            let shrink_runs = shrinker.runs();
            self.done(Verdict::Failed(Failed {
                seed: found.seed,
                case: found.case,
                cases: self.count,
                failure: found.failure,
                first_len: found.first_len,
                least: Record::new(),
                shrink_runs,
            }));
            return;
        }
        self.stage = Stage::Final(found, shrinker);
    }

    fn ran_given(&mut self, record: &Record, ended: Ended) {
        if record.clamped > 0 || record.unused > 0 {
            self.done(Verdict::Misfit { clamped: record.clamped, unused: record.unused, ended });
            return;
        }
        self.count_case(record);
        match ended {
            Ended::Failed(failure) => self.done(Verdict::Failed(Failed {
                seed: None,
                case: 1,
                cases: 1,
                failure,
                first_len: choices_of(record),
                least: record.clone(),
                shrink_runs: 0,
            })),
            Ended::Passed => {
                self.passed += 1;
                self.finish(Reach::Waived);
            }
            Ended::Discarded => {
                self.discarded += 1;
                self.finish(Reach::Waived);
            }
        }
    }

    fn ran_case(&mut self, record: &Record, ended: Ended) {
        self.count_case(record);
        match ended {
            Ended::Passed => {
                self.passed += 1;
                for &point in &record.reached {
                    if !has_str(self.reached.as_slice(), point) {
                        with alloc = crate::root_alloc() {
                            self.reached.push(point);
                        }
                    }
                }
                self.tally.case(record);
            }
            Ended::Discarded => self.discarded += 1,
            Ended::Failed(failure) => {
                let found = Found {
                    seed: Some(self.seed_of(self.ran - 1)),
                    case: self.ran,
                    failure,
                    first_len: choices_of(record),
                };
                if self.config.shrink_runs == 0 {
                    self.done(Verdict::Failed(Failed {
                        seed: found.seed,
                        case: found.case,
                        cases: self.count,
                        failure: found.failure,
                        first_len: found.first_len,
                        least: record.clone(),
                        shrink_runs: 0,
                    }));
                    return;
                }
                #[cfg(test)]
                let shrinker =
                    Shrinker::planted(record, self.config.shrink_runs, shrinker_plant(self.plant));
                #[cfg(not(test))]
                let shrinker = Shrinker::new(record, self.config.shrink_runs);
                self.expect_trace(record);
                self.stage = Stage::Shrink(found, shrinker);
                return;
            }
        }
        if self.ran == self.count {
            self.finish(Reach::Asked);
        }
    }

    fn ran_final(&mut self, found: Found, shrinker: &Shrinker, record: &Record, ended: Ended) {
        let shrink_runs = shrinker.runs();
        let exact = record.unused == 0
            && record.clamped == 0
            && record.choices.as_slice() == self.expected.as_slice();
        let verdict = match ended {
            Ended::Failed(failure) if exact && failure == found.failure => {
                #[cfg(test)]
                let least = {
                    let mut least = record.clone();
                    if self.plant == Plant::ReportsProposed {
                        least.choices.truncate(shrinker.best().len());
                    }
                    least
                };
                #[cfg(not(test))]
                let least = record.clone();
                Verdict::Failed(Failed {
                    seed: found.seed,
                    case: found.case,
                    cases: self.count,
                    failure,
                    first_len: found.first_len,
                    least,
                    shrink_runs,
                })
            }
            again @ (Ended::Passed | Ended::Failed(..) | Ended::Discarded) => {
                Verdict::NotAFunction {
                    seed: found.seed,
                    // `Verdict`'s public std `Vec` (the crate's `implicit_allocator` note).
                    tape: shrinker.best().to_vec(),
                    first: found.failure,
                    again,
                }
            }
        };
        self.done(verdict);
    }

    /// Counts a case of the run, whatever its end.
    fn count_case(&mut self, record: &Record) {
        self.ran += 1;
        self.choices += u64_of(record.choices.len());
        self.drew |= !record.choices.is_empty();
    }

    /// The verdict of a run with no failure, in this order: nothing drawn, nothing passed, a
    /// point missed (when `reach` asks), passed.
    fn finish(&mut self, reach: Reach) {
        let cases = self.count;
        let verdict = if !self.drew {
            Verdict::DrewNothing { cases }
        } else if self.passed == 0 {
            Verdict::AllDiscarded { cases }
        } else {
            let missing = self.missing(reach);
            if missing.is_empty() {
                Verdict::Passed(Passed { cases, discarded: self.discarded, choices: self.choices })
            } else {
                Verdict::Unreached { cases, missing }
            }
        };
        self.done(verdict);
    }

    /// The points of `Config::must_reach`, then of `Config::must_reach_points` (as their paths),
    /// no passing case reached, each once, in their order; none when `reach` waives them.
    /// `Verdict::Unreached`'s public std `Vec` (the crate's `implicit_allocator` note).
    fn missing(&self, reach: Reach) -> Vec<&'static str> {
        let mut missing = Vec::new();
        match reach {
            Reach::Asked => {
                for &point in self.config.must_reach {
                    if !has_str(self.reached.as_slice(), point) && !has_str(&missing, point) {
                        missing.push(point);
                    }
                }
                for point in self.config.must_reach_points {
                    let path = point.path();
                    if !has_str(self.reached.as_slice(), path) && !has_str(&missing, path) {
                        missing.push(path);
                    }
                }
            }
            Reach::Waived => {}
        }
        missing
    }

    #[blaze::pure]
    #[blaze::nonblocking]
    pub(crate) fn is_done(&self) -> bool {
        matches!(self.stage, Stage::Done(_))
    }

    fn done(&mut self, verdict: Verdict) {
        self.proposed = false;
        self.stage = Stage::Done(verdict);
    }
}

#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn has_str(list: &[&'static str], target: &str) -> bool {
    for &item in list {
        if item == target {
            return true;
        }
    }
    false
}

/// Whether a run's verdict asks for the points of `Config::must_reach`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reach {
    /// A run of cases: a point no passing case reached fails it.
    Asked,
    /// One replayed case, which is not a run: the points are not asked of it.
    Waived,
}

/// The choices a record holds; a case draws at most `u32::MAX` (its bound is a `u32`).
#[expect(
    blaze::discarded_error,
    reason = "a case draws at most `Config::most_choices`, a `u32`, so the conversion cannot fail; `u32::MAX` is that bound"
)]
fn choices_of(record: &Record) -> u32 {
    u32::try_from(record.choices.len()).unwrap_or(u32::MAX)
}
