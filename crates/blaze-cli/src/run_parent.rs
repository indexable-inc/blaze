//! `blaze run`'s parent (docs/plan/design/run.md, "Pieces" item 6 and "The cut to the lazy
//! parent (D124)"; bottom.md section 11): the program runs in a process of its own, the
//! launcher's run mode (crates/blaze-launcher/src/main.rs `run_mode`), and this process answers
//! its first calls over the socket pair on its descriptor 3 with blaze-launch's run wire
//! (`blaze_launch::wire::run`: `Up::Need` in; `Down::Declare`, `Down::Publish`, `Down::Failed`
//! out), until it exits; its status is `blaze run`'s, unchanged.
//!
//! What is here, sans-IO and whole:
//!
//! - [`Lazy`]: THE ONE [`Resolve`]. A symbol's first call is ONE step of the record walk
//!   (blaze-ladder body_ids.rs `Walk::one`): the instance keyed from text and today's facts, its
//!   entry FOUND in the home's one store (code_store.rs [`crate::code_store::HomeCodeStore`]) or
//!   made by the maker and put there, its record filed in the records folder the launcher reads
//!   ([`Folder`]: one file a record, named by the 64 hex digits of its BLAKE3), and the instances
//!   it declares reached as rows with nothing done for them. Nothing is walked ahead of what is
//!   asked. A symbol the walk has no row for is a SPECIAL record of the run (the C entry shim,
//!   the thread-local getter or ender: blaze-ladder run/special.rs `special_of`, made once by
//!   `make_special`), or else unknown. Nothing of the front end is built until a need requires
//!   it ([`Front`]): the roots on the first call the start list does not answer, the body ids
//!   and the maker on the first row that must be keyed. A workspace body is stepped only when
//!   its check today runs (D151, `Checked::runs`: types whole and no error, asked at the call);
//!   anything else stops the parent
//!   by name ([`ParentError::NotChecked`]), never a second check.
//! - [`Needs`]: the slot bookkeeping, one need answered. A symbol's first need asks the
//!   [`Resolve`] seam ONCE (however many needs name it later); a record is told with the slots
//!   of its symbol and of every symbol it declares (`Declare`) before it (`Publish`); a later
//!   need by that slot gets the record alone; a symbol the resolver does not know is `Failed`
//!   with `Unresolved`, naming the need, every time it is needed, and never resolved again.
//!   [`Needs::place_ahead`] publishes a start list's groups (start_list.rs: each first answer's
//!   data, the statics it names, its code row) before any need is read, each as the run sent
//!   it (its data in one `Data`, then its `Publish`, through the one writer), and
//!   [`Needs::first`] is this run's first-answer order with each answer's statics, the next list.
//! - [`ahead_of`]: the program's personality routine named (its slot declared, then
//!   `Down::Personality`, before any `Publish`: [`Needs::name_personality`]), today's start list
//!   placed ([`Needs::place_ahead`]), each group whose record's or datum's file is not in the
//!   folder, or that names a static no group kept before it sent, left out whole (rule 3:
//!   nothing is published that is not there; it is resolved at its first call), and
//!   the start's head (entry line and personality, run/special.rs `StartHead`): the list's
//!   under today's certificate (no front end built), else the roots'.
//! - [`status_of`]: how the child ended as `blaze run`'s status: an exit's status unchanged; an
//!   end by signal `n` is 128 + n, the shell's form (a Rust program's own status is never
//!   above 255, so it cannot be confused with an exit).
//! - [`launch_env`]: what the launcher's run mode reads from its environment: the command's
//!   own environment (LADDER.md L3), then `BLAZE_LAUNCH_FD=3`, `BLAZE_LAUNCH_STORE`,
//!   `BLAZE_LAUNCH_ENTRY` and, for a hosted program only, `BLAZE_LAUNCH_GRANTS`, which the
//!   launcher removes before the program's first instruction.
//!
//! The driver loop (spawn, serve, wait) is run_loop.rs; the command's edge is own_process.rs.
//!
//! Every failure here comes before the program's first instruction, or is the parent's own
//! while serving it, and is a [`ParentError`], which `blaze run` ends with `program::NOT_RUN`
//! (125), never a status the program could have returned.

use core::alloc::Allocator;
use core::fmt;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_emit::{Isa, Os};
use blaze_hash::{BuildKeyHasher, ByHash, Set, SetOpts};
use blaze_hex::Hex;
use blaze_ids::producer::{CodeBuilder, ProducerId};
use blaze_ladder::body_ids::{self, BodyIds, DeclaredList, Form, How, Make, RowKind, Scratch, Unkeyed, Walk, WalkError};
use blaze_ladder::code_records::{Builder, CodeKey, CodeRecordError, CodeStore, EntryError, NotEmitting, Settings, StoreError, TierName, content_key};
use blaze_launch::wire::data::Datum;
use blaze_ladder::run::make_one::{ByKind, LoweringCounts, MOST_WALKED, MakeSizes, MakeWatch, NamesRecords};
use blaze_ladder::run::special::{self, Roots, RootsError, SpecialMade, StartHead, make_special, special_of};
use blaze_ladder::run::{OverflowChecks, RunError};
use blaze_launch::wire::run::{BYTES_PART_MOST, Declared, Down, Failure, Needed, Symbol, Up};
use blaze_launch::wire::{List, RecordId, WireError, split};
use blaze_launch::{Slot, Tier};
use blaze_own::{AVec, Alloc, Vec};
use blaze_own::cap::Vec as CapVec;
use blaze_screen::{Answered, Stage, Step, Unwatched, Watch};
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::fs::{Content, Dir, Durable, FsError, ReadWrite};
use bstd::path::{Path, PathError};
use bstd::procs::Exit;

use crate::guarded::Scratch as CapScratch;
use crate::run_bytes::{Kept, Sent, SentWhy};
use crate::run_ids::{NotRunnable, ReadableRunIds, Runnable};
use crate::start_list::{self, Row, TodayGroup, TodayRows};

/// Wire output buffer type accepted by `Down::encode` and `run.send`.
pub(crate) type WireOut<A> = std::vec::Vec<u8, A>;

/// Allocates an empty wire output buffer in `alloc`.
pub(crate) fn wire_out<A: Allocator>(alloc: A) -> WireOut<A> {
    WireOut::new_in(alloc)
}

/// How long the parent waits for the program's next message before it looks at the child
/// again (the launcher's own tick is 250 ms: `blaze_launch_rt::run_mode::TICK_MS`).
pub(crate) const TICK: core::time::Duration = core::time::Duration::from_millis(250);

/// How long a write of answers may wait for the program to read (rule 18): a program whose
/// control thread reads nothing for this long is stopped, named.
pub(crate) const WRITE_BOUND: core::time::Duration = core::time::Duration::from_secs(30);

/// The most slots a run numbers (`blaze_launch_rt::run_mode::MOST_SLOTS`, the launcher's
/// table): one past it is refused, never wrapped.
pub(crate) const MOST_SLOTS: u32 = 1 << 20;

/// Maximum BFS frontier steps during PGO-guided startup JIT warm-up (Rule 18).
pub(crate) const MAX_WARMUP_FRONTIER_STEPS: usize = 4096;

/// Maximum direct callees speculatively prefetched per cold depth-2 expansion, and floor for
/// [`cold_spec_limit`].
pub(crate) const COLD_PREFETCH_FANOUT: usize = 4;

/// Maximum item source-text size (in bytes) eligible for cold depth-1 speculative prefetch
/// (direct callees of a demanded or proven-executed function). Covers real application entry and
/// dispatch functions (e.g. `HiArgs::from_low_args`, `search`) while still deferring huge
/// generated tables until actually demanded unless ranked by positive `BPG1` PGO weight.
pub(crate) const COLD_SPEC_MAX_TEXT_BYTES: usize = 32_768;

/// Maximum item source-text size (in bytes) eligible for cold depth-2 speculative prefetch
/// (callees of a depth-1 cold speculative function). Strictly narrower than depth-1 so secondary
/// lookahead stays cheap and never stalls workers on large uncalled branches.
pub(crate) const COLD_DEPTH2_MAX_TEXT_BYTES: usize = 4096;

/// Maximum cold (unweighted) speculative lookahead depth from any `Demand` or proven-executed
/// root (Rule 18): depth 0 fans out to depth 1, depth 1 fans out to depth 2 (strictly capped at
/// [`COLD_PREFETCH_FANOUT`] and [`COLD_DEPTH2_MAX_TEXT_BYTES`]), and depth >= 2 expands ONLY hot
/// PGO-weighted callees (`weight >= PGO_OPT_PROMOTE_THRESHOLD`) — zero unbounded BFS snowball.
pub(crate) const COLD_SPEC_MAX_DEPTH: u8 = 2;

/// Maximum cached `HomeCodeStore` wrapper rows expanded per [`Lazy::prefetch_direct_callees`]
/// call (Rule 18) so cached `std`/`core` combinators are published unsolicited and stepped
/// through to uncover uncached callees behind them without unbounded traversal.
pub(crate) const MAX_CACHED_PASSTHROUGH_STEPS: usize = 32;

/// Derives the bounded cold in-flight speculative cap from `spec_limit`
/// (`JitConfig::max_speculative_queued`, which scales at `8 * compile_workers` in `[64, 512]`):
/// yields `compile_workers` headroom (e.g. 17 instead of 136 on an 18-core Mac), bounded to
/// `[min(COLD_PREFETCH_FANOUT, spec_limit), spec_limit]`.
#[inline]
pub(crate) const fn cold_spec_limit(spec_limit: usize) -> usize {
    let scaled = spec_limit / 8;
    let floor = if scaled > COLD_PREFETCH_FANOUT { scaled } else { COLD_PREFETCH_FANOUT };
    if floor < spec_limit { floor } else { spec_limit }
}

/// The records folder beneath the home: content-named, so two runs of one program share it.
pub(crate) const RECORDS: &str = blaze_paths::home::RUN_RECORDS;

/// The span of one first call answered by the walk ([`Lazy`]); its event says how
/// ([`HOW_FOUND`] and the rest). A span's name is static (bstd `Cx::span`), so the function is
/// not in it: the walk's row is, in the counts line ([`Tally`]).
pub(crate) const FIRST_CALL_SPAN: &str = "blaze run: a first call, one step of the record walk";

/// A first call's events: how it was answered.
pub(crate) const HOW_FOUND: &str = "found: its entry was in the store under its key";
pub(crate) const HOW_MADE: &str = "made: checked, lowered and built, then put under its key";
pub(crate) const HOW_NO_RECORD: &str = "unkeyed: no BodyCheck record, made and not put";
pub(crate) const HOW_STALE: &str = "unkeyed: its BodyCheck record read a fact that moved, made and not put";
pub(crate) const HOW_SPECIAL: &str = "special: the C entry shim or a thread-local routine";

/// Why run_parent.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// The names records could not be opened while only naming an item in a report (a fault, a
    /// refusal): the report then shows the item's key, and the same failure stops the run where
    /// the maker opens them (`maker`'s `self.names()?`).
    NamingForReport,
    /// A speculative pre-warm of `start_list` symbols failed; the child will request any needed
    /// symbol on demand and surface the real error if called.
    SpeculativePrewarm,
    /// A speculative overlay pre-collection of cached symbols failed; the symbol stays stubbed
    /// and is resolved on demand if called.
    SpeculativeOverlay,
    /// Background opt tier-up LIR build or cache read/write failed; execution continues on `-O0`.
    OptTierUp,
    /// A `BZBI01` static table entry read failed inside `0..view.static_count()`.
    BootImageStaticEntry,
    /// Optional `BZIR01` unified fast-path CAS or body-IR decode failed; `Maker` lowers the body.
    UnifiedFastPathFallback,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::NamingForReport => "naming-for-report: the names records failed while only naming an item in a report, which shows its key instead; the maker's own open stops the run with the same failure",
            Ignore::SpeculativePrewarm => "speculative-prewarm: speculative start-list pre-warm failed; the child still resolves any called symbol on demand and surfaces its real refusal there",
            Ignore::SpeculativeOverlay => "speculative-overlay: speculative overlay pre-collection skipped a symbol that did not resolve cleanly from CAS; it stays stubbed and resolves on demand if called",
            Ignore::OptTierUp => "opt-tier-up: background optimizing LIR build or CAS lookup/put failed; the function continues running at -O0",
            Ignore::BootImageStaticEntry => "boot-image-static-entry: reading a validated BZBI01 static entry within static_count failed; the static will be sent on demand if referenced",
            Ignore::UnifiedFastPathFallback => "unified-fast-path-fallback: probing CAS or decoding BZIR01 on the optional unified fast path failed; lowering falls back to the standard Maker path",
        }
    }
}


/// Why `blaze run` could not start the program in a process of its own, or stopped serving it.
/// Each names the thing.
#[derive(Debug)]
pub enum ParentError {
    /// The program's edition or another input of its builder (the ladder's words).
    Build(RunError),
    /// One step of the record walk refused the instance of `symbol` (the store, its entry,
    /// its name, the maker, the cap).
    Walk { symbol: [u8; 32], why: WalkError<RunError> },
    /// The special record `symbol` (the shim, the getter, the ender) was not made.
    Special { symbol: [u8; 32], why: CodeRecordError },
    /// The run's roots: the start rule, or a root's name.
    Roots(RootsError),
    /// The body ids were not made (run_ids.rs `RunIdsError`, its words: it borrows the crate
    /// list, so its text is kept).
    BodyIds { shown: Box<str> },
    /// The run's verified cache could not be read (test_cache.rs `VerifiedCache::load_split`).
    VerifiedCache(crate::test_cache::CacheError),
    /// The names records the maker and the roots read were not opened (the command's words).
    Names { shown: Box<str> },
    /// The fn `function` may not run (`why`, run_ids.rs `NotRunnable`: a workspace body's
    /// verdict today, a workspace fn the body ids hold no row for and what they hold beside it,
    /// or a fn of no crate of the list): the call is the gate, so the program stops here, and
    /// the parent never checks or builds it another way.
    NotChecked { function: ItemKey, symbol: [u8; 32], why: NotRunnable },
    /// The code record of `symbol` has a row that lands (a cleanup or a catch that unwinding
    /// must run: its unwind entry needs a personality routine) and no crate of the program
    /// declares `#[lang = "eh_personality"]` (blaze-ladder personality.rs: a program that never
    /// lands needs none, so this is refused here, at the record, never at the start).
    /// `function`: the record's fn (`None`: a special record); `path`: its item path, when the
    /// names can give it.
    NoPersonality { function: Option<ItemKey>, path: Option<Box<str>>, symbol: [u8; 32] },
    /// The code record of `symbol` does not read as a code record (asked whether it lands).
    Decode { symbol: [u8; 32], why: blaze_tier::record::FormError },
    /// An item-relative slot of this code record could not be filled from today's source.
    Position { symbol: [u8; 32], row: blaze_code::record::PositionRow, why: blaze_ladder::seam::PositionGap },
    /// The code record of `symbol` has unwind rows that do not read (asked whether it lands).
    Unwind { symbol: [u8; 32], why: blaze_code::unwind::UnwindError },
    /// The resolver was asked twice for `symbol` (`Needs` asks once: a bug).
    ResolvedTwice { symbol: [u8; 32] },
    /// The special record of `symbol` (the shim, the getter, the ender) names a static: the
    /// specials are made by run/special.rs over no program, so none may (run.md, "Statics in
    /// the run").
    SpecialStatic { symbol: [u8; 32] },
    /// A C name the program defines (`symbol`, `Symbol::of_name`) was to be declared after a
    /// record was published: the child may have bound that name outside the program already.
    /// Refused ([`Needs::declare_c_defined`]): every program-defined C name is declared before
    /// the first `Publish` (D175; the child refuses the converse, run_mode.rs
    /// `DefinedAfterBound`).
    CDefinedLate { symbol: [u8; 32] },
    /// The program's native library was to be told after `slots` slots were numbered: the
    /// child takes its `Native` first, before any `Declare` (blaze-launch wire/run.rs), or it
    /// would hand the entry over before the library is loaded ([`Needs::tell_native`]).
    NativeLate { slots: usize },
    /// A static row of the walk (`symbol`) was served once already and is not told: a bug of
    /// `Lazy::resolve`'s statics.
    StaticServed { symbol: [u8; 32] },
    /// Record `record` names static `symbol` (a `Space::Static` target of its own, or of a
    /// datum sent with it; or a thread-local, whose template is its datum), and no `Data` of
    /// this run sent it: refused before its `Publish` ([`Needs::publish`]). `instance`: the fn
    /// symbol of the slot the record was to fill; `touches_tls`: the record also names the
    /// thread-local descriptor, so `symbol` may be a thread-local's template (symbols.rs
    /// `tls_symbol`) that the walk's declared list did not hold.
    StaticUnsent { record: [u8; 32], symbol: [u8; 32], instance: Option<[u8; 32]>, touches_tls: bool },
    /// Record `record` was published again as one published before, and never was (a bug of
    /// `Needs`'s answers).
    NotCleared { record: [u8; 32] },
    /// The store refused the entry of `symbol`.
    Store { symbol: [u8; 32], why: StoreError },
    /// The walk found the entry of `symbol` and the store has none under its key.
    NotStored { symbol: [u8; 32] },
    /// The entry of `symbol` does not read.
    Entry { symbol: [u8; 32], why: EntryError },
    /// Code records are made for arm64 and x86-64 Linux: the run mode does not start on another machine.
    NoCodeTarget,
    /// A record's file name or the records folder.
    Path(PathError),
    /// Writing or looking at a record's file.
    Fs(FsError),
    /// The records folder beneath the home.
    Home(bstd::fs::HomeError),
    /// No `HOME` to put the records folder under.
    NoHome,
    /// A message of the run wire.
    Wire(WireError),
    /// The program named a slot this parent never declared (a launcher bug).
    UndeclaredSlot { slot: u32 },
    /// The run numbered [`MOST_SLOTS`] slots and the program asked for one more.
    Full,
    /// The code builder names a tier whose emitter does not make entries.
    NotEmitting(NotEmitting),
    /// The start list's rows past its cap (never while `Needs` keeps the window: a bug).
    StartList(start_list::CapError),
    /// The record id `record` is not a file name of the records folder.
    RecordName { record: [u8; 32] },
    /// The walk forward from the roots stepped `most` functions the program has not called and
    /// did not reach `symbol` (rule 18).
    TooFar { symbol: [u8; 32], most: usize },
    /// A made entry was handed to the parent ([`Lazy::made`]) and no row of it waits for one (a
    /// bug of the relay, D194).
    NothingAsked,
    /// The walk began the row of `symbol` while the row of `asked` waits for its code: one
    /// child asks one make at a time (D194; a bug of [`Lazy`]).
    TwoAsked { symbol: [u8; 32], asked: [u8; 32] },
    /// The row of `symbol` was to be served under [`Codes::Pooled`] before its code (and its
    /// statics') came: the ready pass steps them first (a bug of [`Lazy::publication`]).
    NotReady { symbol: [u8; 32] },
    /// Under [`Codes::Pooled`], a code worker refused the make of the row of `symbol`: the walk's
    /// refusal as it crossed to the command thread (D194, [`CodeRefusal`]).
    CodeRefused { symbol: [u8; 32], why: CodeRefusal },
    /// Record `record`, sent inline (run_bytes.rs, run wire `Bytes`), or found again for a
    /// replay or a crash's read: `why`.
    Sent { record: [u8; 32], why: SentWhy },
}

/// A make's refusal as it crosses from a code worker to the command thread (D194 piece 2).
/// `WalkError<RunError>` is not `Send` (rustc, the whole-tree check c94 at test_drive.rs's
/// `must_overlap`), so the worker keeps of it, typed, what the command thread reads of a
/// refusal: whose it is and where (decided on the worker by the serial path's own function,
/// test_drive.rs `instance_site` over [`ParentError::scope`], so the two cannot differ), and its words as a test's NOT RUN
/// and a suite's stop print them ([`ParentError::Walk`]'s, byte for byte). The words are in the
/// command's heap, handed in.
#[derive(Debug)]
pub struct CodeRefusal {
    /// The refused instance's tabled fn and the byte of its body where its make refused (`0`: the
    /// body, no place); `None`: a fault that is the suite's, not one test's.
    pub at: Option<(ItemKey, u32)>,
    /// What a test's NOT RUN prints after the instance for a maker's refusal (the build's error,
    /// or the maker's words: test_drive.rs `InstanceRefusal`); `None` for the walk's own.
    pub cause: Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>,
    /// The walk's refusal as [`ParentError::Walk`] prints it after the symbol.
    pub walk: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    /// The instance as the maker that refused it shows it (its path and ground arguments, by
    /// test_drive.rs `InstanceName`, the serial NOT RUN's printer): the command thread's walk
    /// has no program to show it by (its maker is the worker's). `None`: the worker's maker
    /// showed none (no program made yet, or the make panicked and its maker was forgotten).
    pub instance: Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>,
    /// `at` placed in its file by the worker's maker, for a person only (rule 71: printed,
    /// never kept); `None`: not placed.
    pub site: Option<CrossedSite>,
    /// Whether the words are whole: cut at [`MOST_REFUSAL_WORDS`] or refused in part by the
    /// command's heap (rule 3: said, never cut quietly).
    pub whole: bool,
}

/// A crossed refusal's source place: its file as the program observes it (`file!()`), line and
/// column, in the command's heap.
#[derive(Debug)]
pub struct CrossedSite {
    pub file: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    pub line: u32,
    pub column: u32,
}

/// The most bytes each of a crossed refusal's words is kept at (rule 18): the relay keeps one
/// refusal a key for every asker, so its size is bounded here (test_drive.rs `crossing`).
pub const MOST_REFUSAL_WORDS: usize = 4 << 10;

/// What a cut refusal says after its words.
pub const WORDS_CUT: &str = " (its words were cut: past the cap of run_parent.rs `MOST_REFUSAL_WORDS`, or the command's heap refused the rest)";

impl fmt::Display for CodeRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.walk.as_str())?;
        if !self.whole {
            f.write_str(WORDS_CUT)?;
        }
        Ok(())
    }
}

impl CodeRefusal {
    /// The same refusal for one more asker of its key: the relay keeps one a key and hands it to
    /// every asker (code_pool_relay.rs, rule 19: each test prints the cause itself, never a
    /// pointer to another test's). Its words are copied into the heap they are in (the command's);
    /// a part that heap refused is said, `whole` cleared (rule 3).
    pub fn for_asker(&self) -> CodeRefusal {
        let alloc = *self.walk.allocator();
        let mut whole = self.whole;
        let mut copy = |words: &str| match blaze_own::String::try_from_str_in(words, alloc) {
            Ok(copied) => copied,
            Err(_) => {
                whole = false;
                blaze_own::String::new_in(alloc)
            }
        };
        let cause = self.cause.as_ref().map(|cause| copy(cause.as_str()));
        let walk = copy(self.walk.as_str());
        let instance = self.instance.as_ref().map(|instance| copy(instance.as_str()));
        let site = self.site.as_ref().map(|site| CrossedSite { file: copy(site.file.as_str()), line: site.line, column: site.column });
        CodeRefusal { at: self.at, cause, walk, instance, site, whole }
    }

    /// Whose the refusal is, as the worker sorted it (`at`: `None` for the suite's).
    pub fn scope(&self) -> blaze_ladder::scope::Scope {
        match self.at {
            Some(_) => blaze_ladder::scope::Scope::One,
            None => blaze_ladder::scope::Scope::Suite,
        }
    }
}

impl ParentError {
    /// Whose this fault is while one test's instance is made (blaze-ladder scope.rs's rule):
    /// a step of the walk, a crossed refusal and a special record are the scope of what they
    /// hold; a fn that may not run and a record that lands with no personality routine are
    /// the instance's; every other (the wire and the protocol of the run, its roots, the names
    /// records it opened, the store, the relay's own invariants, and the program's builder
    /// before any instance, `Build`) is the suite's. Before 2026-11-21 those were
    /// test_drive.rs `refused_instance`'s `_ => return None`.
    pub fn scope(&self) -> blaze_ladder::scope::Scope {
        use blaze_ladder::scope::Scope;
        match self {
            ParentError::Walk { why, .. } => why.scope(),
            ParentError::CodeRefused { why, .. } => why.scope(),
            ParentError::Special { why, .. } => why.scope(),
            ParentError::NotChecked { .. } | ParentError::NoPersonality { .. } => Scope::One,
            ParentError::Build(_)
            | ParentError::Roots(_)
            | ParentError::BodyIds { .. }
            | ParentError::VerifiedCache(_)
            | ParentError::Names { .. }
            | ParentError::Decode { .. }
            | ParentError::Position { .. }
            | ParentError::Unwind { .. }
            | ParentError::ResolvedTwice { .. }
            | ParentError::SpecialStatic { .. }
            | ParentError::CDefinedLate { .. }
            | ParentError::NativeLate { .. }
            | ParentError::StaticServed { .. }
            | ParentError::StaticUnsent { .. }
            | ParentError::NotCleared { .. }
            | ParentError::Store { .. }
            | ParentError::NotStored { .. }
            | ParentError::Entry { .. }
            | ParentError::NoCodeTarget
            | ParentError::Path(_)
            | ParentError::Fs(_)
            | ParentError::Home(_)
            | ParentError::NoHome
            | ParentError::Wire(_)
            | ParentError::UndeclaredSlot { .. }
            | ParentError::Full
            | ParentError::NotEmitting(_)
            | ParentError::StartList(_)
            | ParentError::RecordName { .. }
            | ParentError::TooFar { .. }
            | ParentError::NothingAsked
            | ParentError::TwoAsked { .. }
            | ParentError::NotReady { .. }
            | ParentError::Sent { .. } => Scope::Suite,
        }
    }
}

impl fmt::Display for ParentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "`blaze run` did not start or serve the program (run.md piece 6, D124)";
        match self {
            ParentError::Build(why) => write!(f, "{rule}: {why}"),
            ParentError::Walk { symbol, why } => write!(f, "{rule}: the first call of symbol {}: {why}", Hex(symbol)),
            ParentError::CodeRefused { symbol, why } => write!(f, "{rule}: the first call of symbol {}: {why}", Hex(symbol)),
            ParentError::Special { symbol, why } => write!(f, "{rule}: the run's special record {}: {why:?}", Hex(symbol)),
            ParentError::Roots(why) => write!(f, "{rule}: {why}"),
            ParentError::BodyIds { shown } => write!(f, "{rule}: the body ids: {shown}"),
            ParentError::VerifiedCache(why) => write!(f, "{rule}: verified cache could not be read: {why}"),
            ParentError::Names { shown } => write!(f, "{rule}: the names records: {shown}"),
            ParentError::NotChecked { function, symbol, why } => {
                write!(f, "{rule}: the program called fn {:#x} (symbol {}), which may not run: ", function.0, Hex(symbol))?;
                match why {
                    NotRunnable::Checked(verdict) => write!(f, "a workspace body whose check today is {verdict:?}")?,
                    NotRunnable::NoRow(held) => write!(f, "a workspace body the body ids hold nothing for ({held})")?,
                    NotRunnable::NoGrain { .. } | NotRunnable::Unread(_) => write!(f, "{why}")?,
                }
                write!(f, "; the call is the gate (D151): a workspace body is run only when its types were checked whole and it has no error (`Clean`, or `Typed`: its borrow check refused or not run), and the parent never checks or builds one another way")
            }
            ParentError::NoPersonality { function, path, symbol } => {
                match (path, function) {
                    (Some(path), Some(function)) => write!(f, "{rule}: fn `{path}` ({:#x}, symbol {})", function.0, Hex(symbol))?,
                    (None, Some(function)) => write!(f, "{rule}: fn {:#x} (symbol {})", function.0, Hex(symbol))?,
                    (_, None) => write!(f, "{rule}: the run's special record {}", Hex(symbol))?,
                }
                write!(
                    f,
                    " has a cleanup or a catch that unwinding must run, and no crate of the program declares a `#[lang = \"eh_personality\"]` fn to run it: declare one, or build with `panic = \"abort\"` (blaze-ladder personality.rs)"
                )
            }
            ParentError::Decode { symbol, why } => write!(f, "{rule}: the code record of symbol {} does not read: {why}", Hex(symbol)),
            ParentError::Position { symbol, row, why } => write!(f, "{rule}: symbol {}, {:?} offset {} needs the {:?} of item {:#x} at byte {}: {why}", Hex(symbol), row.part, row.at, row.field, row.item, row.site),
            ParentError::Unwind { symbol, why } => write!(f, "{rule}: the unwind rows of the code record of symbol {}: {why}", Hex(symbol)),
            ParentError::ResolvedTwice { symbol } => write!(f, "{rule}: the symbol {} was resolved twice (run_parent.rs `Needs` asks once a symbol)", Hex(symbol)),
            ParentError::SpecialStatic { symbol } => write!(f, "{rule}: the run's special record {} names a static, and the specials are made over no program (run.md, \"Statics in the run\")", Hex(symbol)),
            ParentError::NativeLate { slots } => write!(f, "{rule}: the program's native library was to be told after {slots} slots were numbered: it is the run's first frame, before any `Declare` (run_parent.rs `Needs::tell_native`, blaze-launch wire/run.rs `Down::Native`)"),
            ParentError::CDefinedLate { symbol } => write!(f, "{rule}: the program's own C name of symbol {} was declared after a record was published: every program-defined C name is declared before the first record (run_parent.rs `Needs::declare_c_defined`)", Hex(symbol)),
            ParentError::StaticServed { symbol } => write!(f, "{rule}: the static {} was served once and is not among the statics told (run_parent.rs `Lazy::resolve`)", Hex(symbol)),
            ParentError::StaticUnsent { record, symbol, instance, touches_tls } => {
                write!(f, "{rule}: record {}", Hex(record))?;
                if let Some(instance) = instance {
                    write!(f, " (fn symbol {})", Hex(instance))?;
                }
                match touches_tls {
                    true => write!(f, " touches a thread-local and names {}, a static or a thread-local's template", Hex(symbol))?,
                    false => write!(f, " names {}, a static or a vtable", Hex(symbol))?,
                }
                write!(f, ", which no `Data` of this run sent: the walk's declared list for this record does not hold it; refused before its `Publish` (run_parent.rs `Needs::publish`; run.md, \"Statics in the run\")")
            }
            ParentError::NotCleared { record } => write!(f, "{rule}: record {} was published again and never published first (run_parent.rs `Needs::publish`)", Hex(record)),
            ParentError::Store { symbol, why } => write!(f, "{rule}: the code entry of symbol {}: {why}", Hex(symbol)),
            ParentError::NotStored { symbol } => write!(f, "{rule}: the record walk found symbol {} and the store holds no entry under its key", Hex(symbol)),
            ParentError::Entry { symbol, why } => write!(f, "{rule}: the code entry of symbol {} does not read: {why}", Hex(symbol)),
            ParentError::NoCodeTarget => write!(f, "{rule}: code records are made for arm64 and x86-64 Linux, and this machine is neither"),
            ParentError::Path(why) => write!(f, "{rule}: a record's path: {why}"),
            ParentError::Fs(why) => write!(f, "{rule}: a code record's file: {why}"),
            ParentError::Home(why) => write!(f, "{rule}: the records folder `{RECORDS}`: {why}"),
            ParentError::NoHome => write!(f, "{rule}: `HOME` is not set, and the records folder `{RECORDS}` is beneath it"),
            ParentError::Wire(why) => write!(f, "{rule}: the program's run wire: {why}"),
            ParentError::UndeclaredSlot { slot } => write!(f, "{rule}: the program asked for slot {slot}, which this parent never declared"),
            ParentError::Full => write!(f, "{rule}: the program asked for more than {MOST_SLOTS} functions"),
            ParentError::NotEmitting(why) => write!(f, "{rule}: {why}"),
            ParentError::StartList(why) => write!(f, "{rule}: {why}"),
            ParentError::RecordName { record } => write!(f, "{rule}: the record id {} is not a file name of `{RECORDS}`", Hex(record)),
            ParentError::TooFar { symbol, most } => write!(f, "{rule}: the walk forward from the roots stepped {most} functions the program has not called and did not reach symbol {}", Hex(symbol)),
            ParentError::NothingAsked => write!(f, "{rule}: a made entry was handed back and no row waits for one (run_parent.rs `Lazy::made`, D194)"),
            ParentError::TwoAsked { symbol, asked } => write!(f, "{rule}: the row of symbol {} was begun while the row of symbol {} waits for its code: one make at a time a child (run_parent.rs `Lazy`, D194)", Hex(symbol), Hex(asked)),
            ParentError::NotReady { symbol } => write!(f, "{rule}: the row of symbol {} was to be served before its code came (run_parent.rs `Lazy::publication`'s ready pass, D194)", Hex(symbol)),
            ParentError::Sent { record, why } => write!(f, "{rule}: record {}, sent to the program inline (run_bytes.rs, run wire `Bytes`): {why}", Hex(record)),
        }
    }
}

impl core::error::Error for ParentError {}

impl From<WireError> for ParentError {
    fn from(why: WireError) -> ParentError {
        ParentError::Wire(why)
    }
}

/// The machine the records are made for: this one (the program runs on it).
pub(crate) fn isa() -> Result<Isa, ParentError> {
    let arch = if cfg!(target_arch = "aarch64") {
        blaze_emit::Arch::Arm64
    } else if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        blaze_emit::Arch::X86_64
    } else {
        return Err(ParentError::NoCodeTarget);
    };
    Ok(Isa {
        arch,
        lse: arch == blaze_emit::Arch::Arm64,
        os: match cfg!(target_os = "macos") {
            true => Os::MacOs,
            false => Os::Linux,
        },
    })
}

/// What the program's records are made for, the code key's builder half. THE COMMAND'S PANIC
/// STRATEGY: `panic`, the program's one panic strategy, the profile's `panic` (UNWIND.md 3.1),
/// passed in by the caller; it enters the code key here, and the maker reads it from there
/// (make_one.rs `Maker::new`). `overflow` is the profile's `overflow-checks` (D101). The tier is
/// [`TierName::Fast`] (matching `make_entry_with_vtables` -> `EmitProfile::Fast`
/// cold JIT emission; PGO-hot tier-up and AOT export opt into `EmitProfile::Opt` /
/// `TierName::Optimizer`), the toolchain the pinned one, `producer` the code builder's identity
/// (D105), `edition` the program package's as its manifest writes it.
pub(crate) fn builder_for(edition: &str, overflow: OverflowChecks, panic: blaze_ladder::run::Panic, producer: ProducerId<CodeBuilder>, isa: Isa) -> Result<Builder, ParentError> {
    let edition = edition::PackageEdition::of_manifest(edition).map_err(|_| ParentError::Build(RunError::Edition { written: Box::from(edition) }))?;
    Builder {
        isa,
        tier: TierName::Fast,
        settings: Settings::baseline(overflow, panic),
        toolchain: blaze_toolchain::PINNED,
        producer,
        edition,
    }
    .emits()
    .map_err(ParentError::NotEmitting)
}

/// The launcher run mode's environment: the command's own (`env`, each pair in the world's
/// order), then the names the launcher reads, each set once (a pair of the command's own under
/// one of those names is left out: the parent's word is the run's). `grants` is
/// `BLAZE_LAUNCH_GRANTS`'s value (blaze-launch grants.rs `format`), set for a HOSTED entry
/// alone, even when empty; `None` for any other form, so the variable is not set.
pub(crate) fn launch_env<'e, A: Allocator>(
    env: impl Iterator<Item = (&'e str, &'e str)>,
    store: &'e str,
    entry: &'e str,
    grants: Option<&'e str>,
    out: &mut Vec<(&'e str, &'e str), A>,
) {
    // BLAZE_LAUNCH_NATIVE, BLAZE_LAUNCH_IMAGE, BLAZE_LAUNCH_IMAGE_DIGEST and BLAZE_LAUNCH_TELEMETRY
    // are the parent's word alone: one of the command's own is never passed on.
    const OURS: [&str; 14] = [
        "BLAZE_LAUNCH_FD",
        "BLAZE_LAUNCH_STORE",
        "BLAZE_LAUNCH_ENTRY",
        "BLAZE_LAUNCH_NATIVE",
        blaze_launch::WARM_BOOT_IMAGE_ENV,
        blaze_launch::WARM_BOOT_IMAGE_DIGEST_ENV,
        "BLAZE_LAUNCH_UNWOUND_FILE",
        "BLAZE_LAUNCH_SANDBOX_TEMP",
        "BLAZE_LAUNCH_BINS_DIR",
        "BLAZE_LAUNCH_BINS_SOCK_DIR",
        "BLAZE_LAUNCH_BIN_MAP",
        blaze_launch::grants::VAR,
        blaze_launch::telemetry::VAR,
        "BLAZE_LAUNCH_EXPLORE",
    ];
    for (name, value) in env {
        if !OURS.contains(&name) {
            out.push((name, value));
        }
    }
    out.push(("BLAZE_LAUNCH_FD", "3"));
    out.push(("BLAZE_LAUNCH_STORE", store));
    out.push(("BLAZE_LAUNCH_ENTRY", entry));
    if let Some(grants) = grants {
        out.push((blaze_launch::grants::VAR, grants));
    }
}

/// How the child ended, as `blaze run`'s status.
pub(crate) fn status_of(exit: Exit) -> u8 {
    match exit {
        // A process's exit status is its low 8 bits (`_exit`): what the kernel reports.
        Exit::Exited(status) => (status & 0xff) as u8,
        // The shell's form for an end by signal: 128 + its number.
        Exit::Signaled(signal) => 128u8.saturating_add((signal & 0x7f) as u8),
    }
}

/// What a [`Resolve`] found for a symbol.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Resolved<'r> {
    /// The symbol's code record: ALREADY FILED in the records folder by the resolver
    /// ([`Folder::file`]), its code key then (the start list's row), its id, and the symbols the
    /// record declares (its targets: each is told its slot before the record is published, so
    /// placing it never meets a symbol without a slot), and the statics the record reaches that
    /// this run has not told yet: each datum ALREADY FILED too, sent in one `Down::Data` before
    /// the record's `Publish` (a static has no stub; run.md, "Statics in the run").
    /// `named`: every static the record and those data name, read from their own targets
    /// ([`Front::statics_named`]), sorted, each once: [`Needs::publish`] refuses the record
    /// unless each is on the child before it; the start list keeps them with the record's row
    /// (start_list.rs version 4), so a replay sends the same. `sent`: the records the folder
    /// sends inline for this answer ([`Folder::take`], run_bytes.rs), which [`Needs::answer`]
    /// puts on the wire before any frame naming them; [`Sent::NONE`] for the files control.
    Record { key: CodeKey, record: RecordId, declares: &'r [Symbol], data: &'r [Datum], named: &'r [Symbol], sent: Sent<'r> },
    /// No function of the program by that symbol: the need is answered `Failed` with
    /// `Failure::Unresolved`, naming it.
    Unknown,
    /// Not answered yet: a row on the way waits for its code, made off the command thread
    /// ([`Codes::Pooled`], D194; [`Lazy::asked`]). The need is not taken: it is asked again once
    /// the code came ([`Lazy::made`]), and nothing of it was told.
    Waiting,
}

/// Where a [`Lazy`]'s code is made (D194, rule 78: the one seam, each tested equal): on the
/// command thread inside the step (`Serial`, `blaze run`'s and today's), or by a worker of the
/// command's pool while the command thread only relays (`Pooled`: the walk begins the row,
/// [`Lazy::asked`] says what to make, [`Lazy::made`] finishes it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Codes {
    Serial,
    Pooled,
}

/// The make a [`Lazy`] waits for under [`Codes::Pooled`]: what a worker needs, all copied or
/// `Copy` (the walk and the store stay on the command thread).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Ask<'w> {
    /// The key the entry is put under; `None`: unkeyed, made for this ask alone.
    pub key: Option<CodeKey>,
    pub order: body_ids::Order,
    /// The row's instance name (body_ids.rs `Walk::name`).
    pub name: &'w [u8],
    /// The gate's proof for the row's fn, which the make takes (D163).
    pub proof: Runnable,
}

/// The seam a need asks through for a symbol [`Needs`] has not resolved yet. [`Needs`] asks it
/// at most once a symbol, however many needs name it, and never for a row placed from today's
/// start list. The command's one impl is [`Lazy`].
pub(crate) trait Resolve {
    /// Read a model answer in the slot-bookkeeping tests.
    #[cfg(test)]
    fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError>;
    /// Resolve a publication, appending the values for its position rows in sealed order.
    #[cfg(not(test))]
    fn publication(&mut self, symbol: &Symbol, values: &mut AVec<'_, u8>) -> Result<Resolved<'_>, ParentError>;
    /// The slot-bookkeeping model's records have no positions.
    #[cfg(test)]
    fn publication(&mut self, symbol: &Symbol, _values: &mut AVec<'_, u8>) -> Result<Resolved<'_>, ParentError> {
        self.resolve(symbol)
    }
    /// Resolves a publication and sets `*needs_native = true` when the record or any accompanying
    /// datum requires the suite's lazily-armed native library before placement.
    fn publication_with_native(
        &mut self,
        symbol: &Symbol,
        values: &mut AVec<'_, u8>,
        _needs_native: &mut bool,
    ) -> Result<Resolved<'_>, ParentError> {
        self.publication(symbol, values)
    }
    /// Non-blocking unsolicited publication for a symbol already settled in `ahead` with all
    /// transitive static/thread-local dependencies ready (never runs serial `make` or begins new
    /// `How::Making` work). Returns `Ok(Resolved::Waiting)` if not yet ready.
    fn try_unsolicited_with_native(
        &mut self,
        symbol: &Symbol,
        values: &mut AVec<'_, u8>,
        needs_native: &mut bool,
    ) -> Result<Resolved<'_>, ParentError> {
        self.publication_with_native(symbol, values, needs_native)
    }
    /// The sink the run's events go to (blaze-screen [`Watch`]): the loop tells it when the
    /// program starts and when a need is answered. [`Unwatched`] unless the resolver has one.
    fn watch(&self) -> &dyn Watch {
        &Unwatched
    }
    /// Canonical `start_list` record id for the last [`Self::publication`] answer when the wire
    /// delivered an opt-upgraded `CodeRecord` whose bytes differ from the `-O0` entry stored under
    /// `key` (so `start_list` persists the canonical `-O0` `RecordId` matching `store.get(key)`).
    fn last_start_list_record(&self) -> Option<RecordId> {
        None
    }
    /// Canonical `-O0` source-position values for `last_start_list_record()` when a positioned
    /// function was served as opt on first `Need` (so `start_list` keeps exact `-O0` values).
    fn last_start_list_values(&self) -> &[u8] {
        &[]
    }
    /// Canonical dependencies when the last publication sent different code from the start-list row.
    fn last_start_list_named(&self) -> Option<&[Symbol]> {
        None
    }
    /// Explicit monotonic clock handed down from the command edge (rule 75) for timing `Needs::serve`.
    fn clock(&self) -> Option<blaze_core::wait::Monotonic> {
        None
    }
    /// Records one `Up::Need` RPC decoded and served by [`Needs::serve`].
    fn note_need_rpc(&mut self) {}
    /// Accumulates wall-clock nanoseconds spent serving `Up::Need` RPCs.
    fn note_need_serve_ns(&mut self, _ns: u64) {}
}

/// THE GATE, asked before a row is stepped: the proof that the fn may run (run_ids.rs
/// `Runnable`), or why not. The step takes the proof ([`Cleared`]), so no row is stepped that
/// the gate did not let.
pub(crate) trait Gate: BodyIds {
    fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable>;
}

impl Gate for ReadableRunIds<'_> {
    fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
        self.as_run_ids().runnable(item)
    }
}

/// What the run starts from: the entry line and the root instances (run/special.rs [`Roots`]),
/// and the special records (the shim, the getter, the ender).
pub(crate) trait Start {
    /// The launcher's line for the entry and the personality routine's symbol.
    fn head(&self) -> StartHead;
    /// How many root instances.
    fn root_count(&self) -> usize;
    /// Root instance `i`: `(tabled fn, instance name)`, as `Walk::root` takes it.
    fn root_row(&self, i: usize) -> (ItemKey, &[u8]);
    /// The checker key of the fn the process starts at, as the maker takes it: `main`'s.
    fn maker_entry(&self) -> Option<ItemKey>;
    /// `symbol`'s special record found or made in `store` (`None`: it is none of the run's).
    fn special(&self, symbol: &CodeSymbol, builder: &Builder, store: &mut dyn CodeStore, alloc: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError>;
}

impl Start for Roots<'_> {
    fn head(&self) -> StartHead {
        Roots::head(self)
    }

    fn root_count(&self) -> usize {
        self.len()
    }

    fn root_row(&self, i: usize) -> (ItemKey, &[u8]) {
        self.row(i)
    }

    fn maker_entry(&self) -> Option<ItemKey> {
        match self.shim() {
            Some(shim) => Some(shim.main.tabled),
            None => (!self.is_empty()).then(|| self.root(0).tabled),
        }
    }

    fn special(&self, symbol: &CodeSymbol, builder: &Builder, store: &mut dyn CodeStore, alloc: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> {
        let Some(which) = special_of(symbol, self) else { return Ok(None) };
        make_special(which, builder, store, alloc).map(Some).map_err(|why| ParentError::Special { symbol: symbol.0, why })
    }
}

/// Prepare a record for publication. Supply its source-position values and, if the
/// program has no personality, say whether the record needs one.
pub(crate) trait Publication {
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut AVec<'_, u8>) -> Result<bool, ParentError>;
}

/// The front end, made only when a need requires it ([`Lazy`]): the roots on the first call
/// the start list does not answer, the body ids and the maker on the first row stepped.
pub(crate) trait Front: Publication {
    type Start: Start;
    type Ids: Gate;
    /// The maker takes the run gate's proof and nothing else (D163: `Runnable` is the only
    /// thing the make path accepts).
    type Maker: Make<Error = RunError, Grant = crate::code_pool::PoolGrant<Runnable>>;
    fn start(&mut self) -> Result<Self::Start, ParentError>;
    fn ids(&mut self) -> Result<Self::Ids, ParentError>;
    /// The maker over the roots `start`, made after the body ids `ids` (whose view a typing
    /// that reads the check's records reads through: [`RunMaker`]).
    fn maker(&mut self, start: &Self::Start, ids: &Self::Ids) -> Result<Self::Maker, ParentError>;
    fn set_witness_specializations(&mut self, _builder: Builder, _selected: &[blaze_ladder::run::make_one::CallContextKey]) {}
    /// How an entry says what it declares: the run path's entry form.
    fn form(&self) -> &dyn Form {
        &body_ids::EntryForm
    }
    /// The record an entry holds, what the launcher maps: a code record, or a static's datum.
    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        blaze_ladder::code_records::statics::entry_record(entry)
    }
    /// Each static the entry's RECORD names (its `Space::Static` targets, read from the record:
    /// code_records.rs `statics::each_static_named`), onto `out`: what [`Needs::publish`] checks
    /// is on the child before the record.
    fn statics_named(&self, entry: &[u8], out: &mut AVec<'_, Symbol>) -> Result<(), EntryError> {
        blaze_ladder::code_records::statics::each_static_named(entry, |symbol| out.push(Symbol(symbol.0)))
    }
    /// Each vtable the entry carries, its symbol and its datum's bytes, to `each`: what
    /// [`Lazy::resolve`] files and sends in the record's `Data` (code_records.rs form 6). A
    /// malformed entry is refused as `symbol`'s (the instance the entry is of).
    fn each_vtable(&self, symbol: [u8; 32], entry: &[u8], each: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        blaze_ladder::code_records::statics::each_vtable_datum(entry, |vtable, datum| each(Symbol(vtable.0), datum), |why| ParentError::Entry { symbol, why })
    }
    /// The item path of fn `item` (`krate::module::name`), for a refusal's words: `None` when
    /// the front cannot name it (the refusal then shows its key). Read only on an error's path.
    fn path_of(&mut self, _item: ItemKey) -> Option<Box<str>> {
        None
    }
    /// Instance `name` (its walk row's name bytes) of fn `tabled`, for a crash's words
    /// (run_fault.rs): `maker` is the walk's, when a row was stepped. This default names the
    /// item by [`Front::path_of`] alone; a front with a printer names it by that and gives the
    /// instance's arguments. Read only on a crash's path.
    fn named(&mut self, maker: Option<&Self::Maker>, tabled: ItemKey, name: &[u8]) -> crate::run_fault::Named {
        let _ = (maker, name);
        match self.path_of(tabled) {
            Some(path) => crate::run_fault::Named::Path(path),
            None => crate::run_fault::Named::Item(tabled),
        }
    }
    /// Byte `site` of item `item`'s text (a code record's trap row, item-relative: rule 71)
    /// for a crash's words: its file, line and column today. This default places nothing.
    /// Read only on a crash's path.
    fn site_shown(&mut self, maker: Option<&Self::Maker>, item: ItemKey, site: u32) -> Option<crate::run_fault::SiteShown> {
        let _ = (maker, item, site);
        None
    }
    /// The sink the run's events go to ([`Watch`]): [`Unwatched`] unless the front has one.
    fn watch(&self) -> &dyn Watch {
        &Unwatched
    }
    /// Hints the cold lookup of body-local items via their outermost-first same-crate declarer
    /// chain; makers defer applying the hint until a `verify_keyed` miss or `make`.
    fn set_local_enclosers(&self, _maker: &mut Self::Maker, _enclosers: crate::test_drive::suite_cache::LocalEnclosers) {}
    /// Records a newly compiled keyed entry into the run's persisted `BZTV` verified cache.
    #[expect(clippy::too_many_arguments, reason = "records a newly made keyed entry into VerifiedCache")]
    fn record_made(
        &self,
        _maker: &mut Self::Maker,
        _ids: &Self::Ids,
        _symbol: CodeSymbol,
        _tabled: ItemKey,
        _name: &[u8],
        _entry: &[u8],
        _under: CodeKey,
        _builder: &Builder,
    ) {}
    /// Proof set of closed entry content keys verified under today's `closed_crates_digest`,
    /// used by [`ahead_of_closed`] to pre-place closed groups from a prior certificate's start list.
    fn verified_closed_contents<'a>(&self, alloc: Alloc<'a>) -> crate::test_cache::VerifiedClosedContents<'a> {
        crate::test_cache::VerifiedClosedContents::empty(alloc)
    }
    /// Takes back the run's [`crate::test_cache::VerifiedCache`] at exit so the caller can persist
    /// any newly verified or compiled entries to `BZTV`.
    fn take_verified(&mut self, _maker: Option<&mut Self::Maker>) -> Option<crate::test_cache::VerifiedCache> {
        None
    }
    /// Lowers `(tabled, name)` on demand into a verified, libm-prepared `BLZLIR02` payload
    /// appended to `out` (used by background opt tier-up for hot functions whose `BLZLIR02`
    /// is not yet in CAS). Returns `false` when the front cannot or declines to lower LIR.
    fn build_blzlir(
        &self,
        _maker: &mut Self::Maker,
        _grant: &Runnable,
        _tabled: ItemKey,
        _name: &[u8],
        _machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        _out: &mut AVec<'_, u8>,
    ) -> bool {
        false
    }
    /// Checks CAS for an opt-compiled `CodeRecord` for `(symbol, base_key)` on first `Need`
    /// BEFORE falling back to the `-O0` JIT baseline entry. When present, appends the opt
    /// `CodeRecord` bytes to `out` and returns `true`.
    fn opt_record_for(&mut self, _symbol: Symbol, _base_key: CodeKey, _out: &mut AVec<'_, u8>) -> bool {
        false
    }
    /// Marks a cached opt record selected for publication after its dependencies are checked.
    fn opt_selected(&self, _symbol: Symbol) {}

    /// Reads an opt-upgraded `CodeRecord` previously served by [`Self::opt_record_for`] for
    /// crash-report trap decoding (`Lazy::read_record`). Returns `true` when copied into `into`.
    fn read_opt_record(&self, _record: &RecordId, _into: &mut bstd::mem::Bytes<'_>) -> bool {
        false
    }
    /// O(1) / O(log N) source-text byte length of `item` (read from `ItemsRecord::TextSpan::len`
    /// without opening source files), used by the cold speculative prefetch size gate
    /// ([`COLD_SPEC_MAX_TEXT_BYTES`]) to defer giant functions until actually demanded.
    fn item_text_bytes(&mut self, _item: ItemKey) -> Option<usize> {
        None
    }
    /// Explicit command monotonic clock (rule 75) for timing `make`, `verify`, and `Needs::serve`.
    fn clock(&self) -> Option<blaze_core::wait::Monotonic> {
        None
    }
    /// Shared allocator for constructing bounded `CompileTopStats` on `Lazy`, when enabled.
    fn top_compile_alloc(&self) -> Option<blaze_own::SharedAlloc<'static>> {
        None
    }
    /// Cumulative `(make_ns, verify_ns)` recorded by `maker`.
    fn maker_timings(&self, _maker: &Self::Maker) -> (u64, u64) {
        (0, 0)
    }
    /// Takes the last compiled function's [`MakeSizes`] from `maker` for `CompileTopStats`.
    fn take_last_make(&self, _maker: &mut Self::Maker) -> Option<MakeSizes> {
        None
    }
    /// Takes the most recently captured `BLZLIR02` side-car payload from `maker`, if any.
    fn take_captured_lir(&self, _maker: &mut Self::Maker) -> Option<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>> {
        None
    }
    /// Persists a `BLZLIR02` side-car payload (e.g. produced by a background prefetch worker) into
    /// CAS under the exact key for `(symbol, tabled, under)` so tier-up hits in O(1).
    fn persist_captured_lir(&self, _ids: &Self::Ids, _symbol: CodeSymbol, _tabled: ItemKey, _under: CodeKey, _lir: &[u8]) {}
}

/// `Send + Sync` inputs needed by background JIT prefetch workers in `own_process.rs` to compile
/// upcoming direct callees in parallel while the child executes, sharing one
/// [`blaze_ladder::front2::program::lazy::SharedLazyFrontHandle`] with the main thread's maker.
#[derive(Clone)]
pub(crate) struct PrefetchContext<'h> {
    pub root: &'h Dir<ReadWrite>,
    pub crates: crate::run_names::RunCrates<'h>,
    pub typed: crate::engine_body_record::SyncTypedFrom<'h>,
    pub builder: Builder,
    pub entry: Option<ItemKey>,
    pub maker_start: blaze_ladder::run::special::MakerStart,
    pub shared_front: blaze_ladder::front2::program::lazy::SharedLazyFrontHandle,
    pub backing_heads: Option<blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
    pub impl_shelf: Option<&'h dyn blaze_ladder::front2::buckets::ShelfSource>,
    pub heap: &'static blaze_own::Heap,
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<PrefetchContext<'static>>();
};

impl<'h> PrefetchContext<'h> {
    /// `Sync` helper for parallel Tier-0 workers (`own_process.rs` / `CodePool`) to invoke Pillar #1
    /// `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast-path lowering directly from the lock-free
    /// post-check [`StoreSnapshot`](crate::store::StoreSnapshot) before falling back to the worker's
    /// `Maker`.
    ///
    /// Takes a per-worker reusable `fn_frame` (lazily reserved at [`UNIFIED_MONO_FRAME_RESERVE`]
    /// and reset in O(1) per function) and updates `stats`. Returns `true` when `entry` holds a
    /// verified `bzcent01` form-10 code entry.
    #[allow(dead_code, reason = "wired into Tier-0 workers / CodePool in Wave 3b")]
    pub(crate) fn try_make_unified(
        &self,
        fn_frame: &mut Option<bstd::mem::Frame>,
        tabled: ItemKey,
        name: &[u8],
        entry: &mut AVec<'_, u8>,
        stats: &mut UnifiedFastPathStats,
    ) -> bool {
        let snapshot = self.crates.snapshot();
        try_make_unified_with(
            self.typed.ids,
            self.typed.records,
            &self.builder,
            fn_frame,
            tabled,
            name,
            entry,
            stats,
            |key| match snapshot.get(key) {
                Ok(found) => found,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::UnifiedFastPathFallback);
                    None
                }
            },
        )
    }
}

/// A code record that lands, refused when the run names no personality routine
/// ([`ParentError::NoPersonality`]): `personality` is the run's head's; `function`, the record's
/// fn (`None`: a special record). The same decoded record supplies the position values.
fn prepare_publication<F: Front>(
    front: &mut F, personality: Option<CodeSymbol>, function: Option<ItemKey>, symbol: [u8; 32], record: &[u8], values: &mut AVec<'_, u8>,
) -> Result<(), ParentError> {
    if !front.for_publication(symbol, record, personality.is_none(), values)? {
        return Ok(());
    }
    let path = function.and_then(|item| front.path_of(item));
    Err(ParentError::NoPersonality { function, path, symbol })
}

/// The command's [`Front`]: the names records (`names`, opened once on the first need of them
/// and kept) for the roots and the maker, and the body ids (`ids`, made once, on the first row
/// stepped). `heap` is the process's heap, where the head store's, the lazy program's tables, and
/// shared front live (`'static`); `alloc` holds the roots; `watch` is told each stage begun.
pub(crate) struct CommandFront<'h, 'c, 'r> {
    root: &'h Dir<ReadWrite>,
    names: &'c mut dyn FnMut() -> Result<(NamesRecords<'h>, crate::run_names::RunCrates<'h>), ParentError>,
    ids: &'c mut dyn FnMut() -> Result<ReadableRunIds<'h>, ParentError>,
    /// The typed reader's parts besides the ids (engine_body_record.rs `TypedFrom`).
    typed: crate::engine_body_record::TypedFrom<'h>,
    kept: Option<(NamesRecords<'h>, crate::run_names::RunCrates<'h>)>,
    builder: Builder,
    heap: &'static blaze_own::Heap,
    alloc: Alloc<'r>,
    watch: &'c dyn Watch,
    /// The Rust fns the program's C calls (engine_native.rs `NativeSend::items`): roots of the
    /// walk (blaze-ladder run/special.rs `run_roots`).
    exports: &'c [blaze_id::ItemKey],
    /// What each maker reports its large or slow makes with ([`command_make_watch`]).
    make_watch: MakeWatch<'static>,
    /// Persisted `BZTV` verified-entry cache (moved into [`VerifiedRunMaker`] on first step,
    /// returned by [`Front::take_verified`] at exit).
    verified: Option<crate::test_cache::VerifiedCache>,
    /// Shared lazy front-end cache (heads, constants, member indexes) shared between the main
    /// thread's `VerifiedRunMaker` and background JIT prefetch workers.
    shared_front: Option<blaze_ladder::front2::program::lazy::SharedLazyFrontHandle>,
    /// Check's standing frozen `BZFZ` dependency head store attached to `SharedLazyFront`.
    backing_heads: Option<blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
    /// Paged pre-built impl tables over check's stored `CrateImpls` rows.
    impl_shelf: Option<&'h dyn blaze_ladder::front2::buckets::ShelfSource>,
}

/// The line of one large or slow make (make_one.rs [`MakeSizes`], printed only past its
/// `MAKE_REPORT_BYTES` or `MAKE_REPORT_TIME`), to the command's stderr (rule 16).
fn report_make(sizes: &MakeSizes) {
    std::eprintln!("{sizes}");
}

/// The command's make watch: ONE clock, started here at the command's edge where its front or
/// its code workers are made (rule 75: the makers are handed it, never read one), and
/// [`report_make`] as where each report goes. make_one.rs reports only a make past its
/// threshold, so a run of small makes prints nothing.
pub(crate) fn command_make_watch() -> MakeWatch<'static> {
    MakeWatch { clock: blaze_core::wait::Monotonic::new(), report: &report_make }
}

impl<'h, 'c, 'r> CommandFront<'h, 'c, 'r> {
    #[expect(clippy::too_many_arguments, reason = "each is one input of the run's front, named at the call")]
    pub(crate) fn new(
        root: &'h Dir<ReadWrite>,
        names: &'c mut dyn FnMut() -> Result<(NamesRecords<'h>, crate::run_names::RunCrates<'h>), ParentError>,
        ids: &'c mut dyn FnMut() -> Result<ReadableRunIds<'h>, ParentError>,
        typed: crate::engine_body_record::TypedFrom<'h>,
        builder: Builder,
        heap: &'static blaze_own::Heap,
        alloc: Alloc<'r>,
        watch: &'c dyn Watch,
        exports: &'c [blaze_id::ItemKey],
        make_watch: MakeWatch<'static>,
        verified: Option<crate::test_cache::VerifiedCache>,
        backing_heads: Option<blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
        impl_shelf: Option<&'h dyn blaze_ladder::front2::buckets::ShelfSource>,
    ) -> CommandFront<'h, 'c, 'r> {
        CommandFront {
            root,
            names,
            ids,
            typed,
            kept: None,
            builder,
            heap,
            alloc,
            watch,
            exports,
            make_watch,
            verified,
            shared_front: None,
            backing_heads,
            impl_shelf,
        }
    }

    fn names_and_crates(&mut self) -> Result<(NamesRecords<'h>, crate::run_names::RunCrates<'h>), ParentError> {
        if let Some(kept) = self.kept {
            return Ok(kept);
        }
        self.watch.see(Step::Began(Stage::Names));
        let opened = (self.names)()?;
        self.kept = Some(opened);
        Ok(opened)
    }

    fn names(&mut self) -> Result<NamesRecords<'h>, ParentError> {
        Ok(self.names_and_crates()?.0)
    }
}

/// THE RUN'S MAKER: handed the run gate's proof ([`Runnable`]), each body's checked columns
/// from the typing seam (blaze-ladder make_one.rs `Typing`), BY KIND (D163 part 2, D197 root
/// 1): a body `check` kept a typed record of is read from it, with no checker round; a body
/// of a kind `check` keeps none for yet is the run's own check, counted by kind in the closing
/// line (engine_body_record.rs `StoreTyped`).
pub(crate) type RunMaker<'h> = crate::code_pool::SerialMaker<'h, Runnable, ByKind<crate::engine_body_record::StoreTyped<'h>>>;

// ---- Pillar #1: UnifiedCatalog / MonoWorker (`BZIR01`) Fast Path -------------------------

/// Telemetry counters for Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast-path lowering
/// vs. legacy `Maker` fallback (Rule 16 & Rule 61: exact measured proof).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct UnifiedFastPathStats {
    pub(crate) unified_hits: u64,
    pub(crate) legacy_fallback: u64,
}

impl UnifiedFastPathStats {
    #[inline]
    pub(crate) fn record_hit(&mut self) {
        self.unified_hits = self.unified_hits.saturating_add(1);
    }

    #[inline]
    pub(crate) fn record_fallback(&mut self) {
        self.legacy_fallback = self.legacy_fallback.saturating_add(1);
    }

    #[inline]
    pub(crate) fn merge(&mut self, other: UnifiedFastPathStats) {
        self.unified_hits = self.unified_hits.saturating_add(other.unified_hits);
        self.legacy_fallback = self.legacy_fallback.saturating_add(other.legacy_fallback);
    }
}

use crate::code_pool::unified::{
    UNIFIED_CATALOG_FRAME_RESERVE, UNIFIED_MONO_FRAME_RESERVE, reset_and_trim_scratch,
};

/// Zero-copy CAS lookup for a reachable item's persisted `BZIR01` unified body IR record:
/// - `Grain::Workspace`: reads `BodyFacts::body_ir` from the body's `BodyCheck` facts record and
///   verifies the referenced CAS record via `engine_body_record::open_body_ir`.
/// - `Grain::Dependency | Grain::Toolchain`: probes `IdsLookup::dep_body_ir_key(tabled)` and
///   verifies the record via `blaze_body::unified::open`.
pub(crate) fn lookup_verified_unified<'m>(
    ids: crate::run_ids::IdsLookup<'_>,
    records: &dyn crate::engine_run_answer::Records,
    tabled: ItemKey,
    mut get_cas: impl FnMut(blaze_drive::Key) -> Option<&'m [u8]>,
) -> Option<blaze_body::VerifiedUnified<'m>> {
    use blaze_ladder::front2::program::lazy::typed::is_local;
    use crate::run_ids::Grain;

    if is_local(tabled) {
        return None;
    }
    match ids.grain(tabled)? {
        Grain::Workspace => {
            let check = ids.check_of(tabled)?;
            let facts_at = records.record(check).ok()??;
            let facts_rec = get_cas(facts_at)?;
            let blaze_drive::record::Stored::Whole(whole) = blaze_drive::record::open(facts_rec).ok()? else {
                return None;
            };
            let facts_payload = crate::engine_run_answer::facts_of(check, whole.payload).ok()?;
            let body_ir = crate::engine_body_facts::read(facts_payload).ok()?.body_ir?;
            let ir_bytes = get_cas(blaze_drive::Key(body_ir.0))?;
            let verified = match crate::engine_body_record::open_body_ir(check, body_ir, ir_bytes) {
                Ok(v) => v,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::UnifiedFastPathFallback);
                    return None;
                }
            };
            (verified.owner() == tabled).then_some(verified)
        }
        Grain::Toolchain | Grain::Dependency => {
            let (body_ir, _class) = ids.dep_body_ir_key(tabled)?;
            let ir_bytes = get_cas(blaze_drive::Key(body_ir.0))?;
            let verified = blaze_body::unified::open(ir_bytes).ok()?;
            (verified.owner() == tabled).then_some(verified)
        }
    }
}

/// Extracts a verified zero-copy extended `BZHV` [`HeadView<'m>`] for `key` from either raw
/// `BZHV` bytes or a `BZFZ` frozen-head container (`FrozenHead::read`).
pub(crate) fn open_extended_head_from_bzfz<'m>(
    bytes: &'m [u8],
    key: ItemKey,
) -> Option<blaze_ladder::front2::head_record::HeadView<'m>> {
    use blaze_ladder::front2::head_record::{EXTENDED_HEAD_MAGIC, HeadView};

    if bytes.starts_with(EXTENDED_HEAD_MAGIC.as_slice()) {
        let view = HeadView::open_extended(bytes).ok()?;
        return (view.key() == key).then_some(view);
    }
    let frozen = blaze_ladder::front2::tables::head::FrozenHead::read(bytes).ok()?;
    for entry in frozen.heads() {
        if entry.record.starts_with(EXTENDED_HEAD_MAGIC.as_slice())
            && let Ok(view) = HeadView::open_extended(entry.record)
            && view.key() == key
        {
            return Some(view);
        }
    }
    None
}

/// Probes CAS zero-copy for an extended `BZHV` [`HeadView<'m>`] stored in `key`'s `Signature`
/// task record (if present).
pub(crate) fn probe_cas_extended_head<'m>(
    ids: crate::run_ids::IdsLookup<'_>,
    records: &dyn crate::engine_run_answer::Records,
    key: ItemKey,
    mut get_cas: impl FnMut(blaze_drive::Key) -> Option<&'m [u8]>,
) -> Option<blaze_ladder::front2::head_record::HeadView<'m>> {
    let check = ids.check_of(key)?;
    if check.kind != blaze_drive::Kind::Signature {
        return None;
    }
    let rec_key = records.record(check).ok()??;
    let rec_bytes = get_cas(rec_key)?;
    let blaze_drive::record::Stored::Whole(whole) = blaze_drive::record::open(rec_bytes).ok()? else {
        return None;
    };
    if let Some(view) = open_extended_head_from_bzfz(whole.payload, key) {
        return Some(view);
    }
    let mut found = None;
    let _ = crate::engine_seeds::each_run(whole.payload, &mut |_, _, from, len| {
        if found.is_none()
            && let Some(end) = from.checked_add(len)
            && let Some(slice) = whole.payload.get(from..end)
            && let Some(view) = open_extended_head_from_bzfz(slice, key)
        {
            found = Some(view);
        }
    });
    found
}

/// Returns `true` iff `name` decodes to `(tabled, List::EMPTY)` (monomorphic instance with zero
/// generic type arguments, safe for `MonoWorker`'s fresh ground type table).
pub(crate) fn is_monomorphic_instance(tabled: ItemKey, name: &[u8], scratch: Alloc<'_>) -> bool {
    let mut ground = blaze_typeck::PortableTys::new_in(scratch);
    matches!(
        blaze_ladder::symbols::decode_instance(name, &mut ground, scratch),
        Ok((item, args)) if item == tabled && args == blaze_typeck::List::EMPTY
    )
}

/// Wraps a sealed self-contained `CodeRecord` (0 outside targets, 0 source positions) emitted by
/// `MonoWorker::build_mono_code_record` into a canonical `bzcent01` form-10 code entry.
///
/// Returns `false` (leaving `entry` unchanged) if the record carries outside targets or source
/// positions or fails `CodeView::read` invariants.
pub(crate) fn encode_unified_code_entry(code_bytes: &[u8], entry: &mut AVec<'_, u8>) -> bool {
    let Ok(view) = blaze_tier::record::read(code_bytes) else {
        return false;
    };
    if view.targets() != 0 || view.position_slots() != 0 {
        return false;
    }
    let Ok(insts) = u32::try_from(view.code().len()) else {
        return false;
    };
    if !view.is_x86_64() && !insts.is_multiple_of(4) {
        return false;
    }
    let Ok(code_len) = u32::try_from(code_bytes.len()) else {
        return false;
    };
    entry.clear();
    entry.reserve(8 + 4 + 4 + 4 + code_bytes.len() + 20);
    entry.extend_from_slice(&blaze_ladder::code_records::ENTRY_MAGIC);
    entry.extend_from_slice(&blaze_ladder::code_records::ENTRY_FORM.to_le_bytes());
    entry.extend_from_slice(&insts.to_le_bytes());
    entry.extend_from_slice(&code_len.to_le_bytes());
    entry.extend_from_slice(code_bytes);
    // 0 declared instances, 0 statics, 0 thread-locals, 0 vtables, 0 read-list rows.
    entry.extend_from_slice(&[0u8; 20]);
    true
}

/// Collects `ir.owner()`, every `RefEntry::item_key()` in `ir.refs()`, and every nominal
/// `PNode::Adt` key in `ir.tys()`, sorted and deduplicated deterministically (Rule 25).
pub(crate) fn collect_unified_head_keys(
    ir: blaze_body::VerifiedUnified<'_>,
    out: &mut AVec<'_, ItemKey>,
) {
    out.push(ir.owner());
    for r in ir.refs() {
        out.push(r.item_key());
    }
    let view = ir.tys();
    for i in 0..view.len() {
        let Ok(idx) = u32::try_from(i) else { break };
        if let Some(blaze_typeck::PNode::Adt(adt_key, _)) = view.get(blaze_typeck::PTy(idx)) {
            out.push(adt_key);
        }
    }
    out.sort_unstable_by_key(|k| k.0);
    out.dedup();
}

/// Attempts the Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast path to lower
/// `(tabled, name)` into a canonical `bzcent01` code entry directly from mmap'd `BZIR01` bytes.
///
/// Succeeds ONLY when `catalog.body(tabled)` and `catalog.head(tabled)` exist, `(tabled, name)`
/// is monomorphic, EVERY `RefEntry` head in `ir.refs()` resolves in `catalog`, and
/// `MonoWorker::build_mono_code_record` produces a self-contained sealed `CodeRecord`.
pub(crate) fn try_lower_unified_code_entry<'m>(
    catalog: &'m blaze_ladder::unified::UnifiedCatalog<'m>,
    builder: &Builder,
    fn_frame: &mut bstd::mem::Frame,
    tabled: ItemKey,
    name: &[u8],
    entry: &mut AVec<'_, u8>,
    stats: &mut UnifiedFastPathStats,
) -> bool {
    let Some(ir) = catalog.body(tabled) else {
        stats.record_fallback();
        return false;
    };
    if catalog.head(tabled).is_none() {
        stats.record_fallback();
        return false;
    }
    {
        fn_frame.reset();
        let scratch_erased = blaze_own::Erased::new(&*fn_frame);
        let scratch = scratch_erased.handle();
        if !is_monomorphic_instance(tabled, name, scratch) {
            stats.record_fallback();
            return false;
        }
        if catalog.resolve_body_refs(ir, scratch).is_err() {
            stats.record_fallback();
            return false;
        }
    }
    let config = blaze_ladder::unified::UnifiedAdtsConfig::from_settings(builder.settings);
    let mut worker = blaze_ladder::unified::MonoWorker::new(catalog, config, fn_frame);
    let out_alloc = *entry.allocator();
    let Ok(code_bytes) = worker.build_mono_code_record(tabled, &[], builder.isa, out_alloc) else {
        stats.record_fallback();
        return false;
    };
    if encode_unified_code_entry(code_bytes.as_slice(), entry) {
        stats.record_hit();
        true
    } else {
        stats.record_fallback();
        false
    }
}

/// Attempts the Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast path to lower
/// `(tabled, name)` directly into a verified [`blaze_ladder::run::make_one::BuiltLir`] with zero
/// `LazyProgram` / `Store` / `Keys` overhead.
///
/// Succeeds ONLY when `catalog.body(tabled)` and `catalog.head(tabled)` exist, `(tabled, name)`
/// is monomorphic, EVERY `RefEntry` head in `ir.refs()` resolves in `catalog`, and
/// `MonoWorker::build_mono_lir` produces verified LIR with 0 external symbol refs.
pub(crate) fn try_lower_unified_built_lir<'m>(
    catalog: &'m blaze_ladder::unified::UnifiedCatalog<'m>,
    settings: Settings,
    fn_frame: &mut bstd::mem::Frame,
    tabled: ItemKey,
    name: &[u8],
    shared: blaze_own::SharedAlloc<'static>,
    stats: &mut UnifiedFastPathStats,
) -> Option<blaze_ladder::run::make_one::BuiltLir<blaze_own::SharedAlloc<'static>>> {
    let Some(ir) = catalog.body(tabled) else {
        stats.record_fallback();
        return None;
    };
    if catalog.head(tabled).is_none() {
        stats.record_fallback();
        return None;
    }
    {
        fn_frame.reset();
        let scratch_erased = blaze_own::Erased::new(&*fn_frame);
        let scratch = scratch_erased.handle();
        if !is_monomorphic_instance(tabled, name, scratch) {
            stats.record_fallback();
            return None;
        }
        if catalog.resolve_body_refs(ir, scratch).is_err() {
            stats.record_fallback();
            return None;
        }
    }
    let config = blaze_ladder::unified::UnifiedAdtsConfig::from_settings(settings);
    let mut worker = blaze_ladder::unified::MonoWorker::new(catalog, config, fn_frame);
    let Ok(out) = worker.build_mono_lir(tabled, &[], shared) else {
        stats.record_fallback();
        return None;
    };
    if out.ref_count != 0 || out.static_count != 0 || out.tls_count != 0 || out.vtable_count != 0 {
        stats.record_fallback();
        return None;
    }
    let Ok(func) = blaze_lir::persist::read_to_func_in(out.lir_bytes.as_slice(), shared) else {
        stats.record_fallback();
        return None;
    };
    stats.record_hit();
    Some(blaze_ladder::run::make_one::BuiltLir {
        func,
        funcs: Vec::new_in(shared),
        statics: Vec::new_in(shared),
        c_statics: Vec::new_in(shared),
        vtables: Vec::new_in(shared),
        vtable_data: Vec::new_in(shared),
        tls: Vec::new_in(shared),
        traps: Vec::new_in(shared),
        c_text: Vec::new_in(shared),
    })
}

/// Encodes a verified, libm-prepared [`blaze_ladder::run::make_one::BuiltLir`] and its reached
/// `declared` instances into the canonical 16-byte-aligned `BLZLIR03` wire format via the one home
/// in `blaze_ladder::run::make_one::export_lto` (Rule 11, Rule 30).
pub(crate) fn encode_built_lir_in<A: core::alloc::Allocator>(
    built: &blaze_ladder::run::make_one::BuiltLir<A>,
    declared: &DeclaredList<'_>,
    scratch: Alloc<'_>,
    out: &mut AVec<'_, u8>,
) -> Option<()> {
    blaze_ladder::run::make_one::export_lto::encode_built_lir_with_declared_into(
        built,
        declared.len(),
        |i| declared.row(i),
        scratch,
        out,
    )
}

/// Shared lock-free `UnifiedCatalog` / `MonoWorker` (`BZIR01`) lowering core (Rule 30) used by
/// both main-thread [`VerifiedRunMaker::try_make_unified`] (via `Lent::get`) and parallel Tier-0
/// workers via [`PrefetchContext::try_make_unified`] (via `StoreSnapshot::get`).
#[expect(clippy::too_many_arguments, reason = "shared BZIR01 unified lowering core over any CAS reader")]
fn try_make_unified_with<'m>(
    ids_lookup: crate::run_ids::IdsLookup<'_>,
    records: &dyn crate::engine_run_answer::Records,
    builder: &Builder,
    fn_frame: &mut Option<bstd::mem::Frame>,
    tabled: ItemKey,
    name: &[u8],
    entry: &mut AVec<'_, u8>,
    stats: &mut UnifiedFastPathStats,
    mut get_cas: impl FnMut(blaze_drive::Key) -> Option<&'m [u8]>,
) -> bool {
    let Some(ir) = lookup_verified_unified(ids_lookup, records, tabled, &mut get_cas) else {
        stats.record_fallback();
        return false;
    };
    let Ok(cat_frame) = bstd::mem::Frame::with_reserve(UNIFIED_CATALOG_FRAME_RESERVE, bstd::mem::Tag::Other) else {
        stats.record_fallback();
        return false;
    };
    let cat_erased = blaze_own::Erased::new(&cat_frame);
    let cat_alloc = cat_erased.handle();
    let mut head_keys: AVec<'_, ItemKey> = Vec::new_in(cat_alloc);
    collect_unified_head_keys(ir, &mut head_keys);
    let mut cat_builder = blaze_ladder::unified::UnifiedCatalogBuilder::new_in(cat_alloc);
    cat_builder.add_verified_body(ir);
    for &hk in head_keys.iter() {
        if let Some(head) = probe_cas_extended_head(ids_lookup, records, hk, &mut get_cas) {
            cat_builder.add_head_view(hk, head);
        }
    }
    let Ok(catalog) = cat_builder.build() else {
        stats.record_fallback();
        return false;
    };
    let frame = match fn_frame.as_mut() {
        Some(frame) => frame,
        None => {
            let Ok(frame) = bstd::mem::Frame::with_reserve(UNIFIED_MONO_FRAME_RESERVE, bstd::mem::Tag::Other) else {
                stats.record_fallback();
                return false;
            };
            fn_frame.insert(frame)
        }
    };
    let ok = try_lower_unified_code_entry(&catalog, builder, frame, tabled, name, entry, stats);
    reset_and_trim_scratch(frame);
    ok
}

/// Wraps [`RunMaker`] with persisted `BZTV` [`crate::test_cache::VerifiedCache`] O(1) verification
/// and recording (shared with `blaze test` and `blaze build`, rule 30), Pillar #1 `UnifiedCatalog`
/// / `MonoWorker` (`BZIR01`) zero-copy fast-path lowering when `BodyFacts::body_ir` and all
/// `RefEntry` heads are present, and deferred `prepare_local` until a `verify_keyed` miss or
/// legacy `make` so `BZTV` and `BZIR01` hits never construct `RecordsProgram`.
pub(crate) struct VerifiedRunMaker<'h> {
    inner: RunMaker<'h>,
    ids: ReadableRunIds<'h>,
    typed: crate::engine_body_record::TypedFrom<'h>,
    builder: Builder,
    unified_frame: Option<bstd::mem::Frame>,
    unified_stats: UnifiedFastPathStats,
    verified: Option<crate::test_cache::VerifiedCache>,
    pending_enclosers: crate::test_drive::suite_cache::LocalEnclosers,
    clock: Option<blaze_core::wait::Monotonic>,
    make_ns: u64,
    verify_ns: u64,
    prefetch: Option<PrefetchContext<'h>>,
}

impl<'h> VerifiedRunMaker<'h> {
    pub(crate) fn lowering_counts(&self) -> LoweringCounts {
        self.inner.lowering_counts()
    }

    pub(crate) fn make_ns(&self) -> u64 {
        self.make_ns
    }

    pub(crate) fn verify_ns(&self) -> u64 {
        self.verify_ns
    }

    pub(crate) fn take_last_make(&mut self) -> Option<MakeSizes> {
        self.inner.take_last_make()
    }

    pub(crate) fn take_captured_lir(&mut self) -> Option<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>> {
        self.inner.take_captured_lir()
    }

    pub(crate) fn prefetch_context(&self) -> Option<PrefetchContext<'h>> {
        self.prefetch.clone()
    }

    /// Measured Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast-path hits vs. legacy
    /// `Maker` fallbacks recorded by this run maker.
    #[allow(dead_code, reason = "telemetry accessor for Pillar #1 BZIR01 cutover stats")]
    pub(crate) fn unified_stats(&self) -> UnifiedFastPathStats {
        self.unified_stats
    }

    /// Attempts to lower `(tabled, name)` directly from zero-copy mmap'd `BZIR01` bytes via
    /// `UnifiedCatalog` + `MonoWorker::build_mono_code_record` before touching legacy `Maker`.
    fn try_make_unified(&mut self, tabled: ItemKey, name: &[u8], entry: &mut AVec<'_, u8>) -> bool {
        if self.prefetch.as_ref().is_some_and(|p| p.shared_front.profiles_witness_calls()) {
            return false;
        }
        let lent = self.typed.lent;
        try_make_unified_with(
            self.ids.lookup(),
            self.typed.records,
            &self.builder,
            &mut self.unified_frame,
            tabled,
            name,
            entry,
            &mut self.unified_stats,
            |key| match lent.get(&blaze_cas::Key(key.0)) {
                Ok(Some(lend)) => Some(lend.bytes),
                Ok(None) => None,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::UnifiedFastPathFallback);
                    None
                }
            },
        )
    }

    fn instance_shown(&self, tabled: ItemKey, name: &[u8]) -> Option<blaze_ladder::run::make_one::InstanceShown> {
        self.inner.instance_shown(tabled, name)
    }

    fn site_shown(&self, item: ItemKey, site: u32) -> Option<(&str, u32, u32)> {
        self.inner.site_shown(item, site)
    }

    fn set_enclosers(&mut self, enclosers: crate::test_drive::suite_cache::LocalEnclosers) {
        self.pending_enclosers = enclosers;
    }

    fn flush_pending_local(&mut self) {
        let enclosers = core::mem::take(&mut self.pending_enclosers);
        if !enclosers.locals().is_empty() && !enclosers.enclosers().is_empty() {
            self.inner.prepare_local(enclosers.locals(), enclosers.enclosers());
        }
    }

    fn take_verified(&mut self) -> Option<crate::test_cache::VerifiedCache> {
        self.verified.take()
    }

    /// Lowers `(tabled, name)` on demand into a verified, libm-prepared `BLZLIR02` payload
    /// (with full reached `declared` rows, byte-identical to `export_lto::encode_built_lir`)
    /// inside this maker's resettable bump frame, appending the encoded bytes into `out`.
    pub(crate) fn build_blzlir(
        &mut self,
        grant: &Runnable,
        tabled: ItemKey,
        name: &[u8],
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        out: &mut AVec<'_, u8>,
    ) -> bool {
        self.flush_pending_local();
        let fn_frame = match self.unified_frame.as_mut() {
            Some(frame) => {
                frame.reset();
                frame
            }
            None => {
                let Ok(frame) = bstd::mem::Frame::with_reserve(UNIFIED_MONO_FRAME_RESERVE, bstd::mem::Tag::Other) else {
                    return false;
                };
                self.unified_frame.insert(frame)
            }
        };
        let ok = {
            let scratch_erased = blaze_own::Erased::new(&*fn_frame);
            let scratch = scratch_erased.handle();
            let mut declared = DeclaredList::new_in(scratch);
            match self.inner.build_lir_with_reach_in(grant, tabled, name, Some(&mut declared), scratch) {
                Ok(mut built) => {
                    let is_noreturn = (built.func.view().head.attrs & blaze_lir::func::FnAttrs::NORETURN) != 0;
                    if is_noreturn {
                        false
                    } else if blaze_ladder::run::make_one::export_lto::prepare_built_lir_in_place(&mut built, machine, scratch).is_err() {
                        false
                    } else if blaze_lir::verify::verify_in(built.func.view(), scratch).is_err() {
                        false
                    } else {
                        encode_built_lir_in(&built, &declared, scratch, out).is_some()
                    }
                }
                Err(_) => false,
            }
        };
        reset_and_trim_scratch(fn_frame);
        ok
    }
}

impl Make for VerifiedRunMaker<'_> {
    type Error = RunError;
    type Grant = crate::code_pool::PoolGrant<Runnable>;

    fn make(&mut self, grant: &Self::Grant, tabled: ItemKey, name: &[u8], entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        let res = if self.try_make_unified(tabled, name, entry) {
            let _ = self.inner.take_captured_lir();
            self.pending_enclosers = crate::test_drive::suite_cache::LocalEnclosers::default();
            Ok(())
        } else {
            self.flush_pending_local();
            self.inner.make(grant, tabled, name, entry)
        };
        if let (Some(t0), Some(c)) = (began, self.clock) {
            let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
            self.make_ns = self.make_ns.saturating_add(ns);
        }
        res
    }

    fn make_static(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        self.flush_pending_local();
        let res = self.inner.make_static(grant, item, entry);
        if let (Some(t0), Some(c)) = (began, self.clock) {
            let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
            self.make_ns = self.make_ns.saturating_add(ns);
        }
        res
    }

    fn make_thread_local(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        self.flush_pending_local();
        let res = self.inner.make_thread_local(grant, item, entry);
        if let (Some(t0), Some(c)) = (began, self.clock) {
            let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
            self.make_ns = self.make_ns.saturating_add(ns);
        }
        res
    }

    fn verify(&mut self, tabled: ItemKey, name: &[u8], entry: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        self.flush_pending_local();
        let res = self.inner.verify(tabled, name, entry);
        if let (Some(t0), Some(c)) = (began, self.clock) {
            let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
            self.verify_ns = self.verify_ns.saturating_add(ns);
        }
        res
    }

    fn verify_keyed(
        &mut self,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        let res = if self.verified.as_ref().is_some_and(|v| v.contains(key, under)) {
            self.pending_enclosers = crate::test_drive::suite_cache::LocalEnclosers::default();
            Ok(Some(blaze_ladder::code_records::reads::Verdict::Holds))
        } else {
            self.flush_pending_local();
            let verdict = self.inner.verify(tabled, name, entry)?;
            if matches!(verdict, Some(blaze_ladder::code_records::reads::Verdict::Holds))
                && let Some(verified) = self.verified.as_mut()
            {
                verified.record_verified(key, under, tabled, name, entry, &self.ids);
            }
            Ok(verdict)
        };
        if let (Some(t0), Some(c)) = (began, self.clock) {
            let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
            self.verify_ns = self.verify_ns.saturating_add(ns);
        }
        res
    }
}

impl<'h, 'r> Front for CommandFront<'h, '_, 'r> {
    type Start = Roots<'r>;
    type Ids = ReadableRunIds<'h>;
    type Maker = VerifiedRunMaker<'h>;

    fn set_witness_specializations(&mut self, builder: Builder, selected: &[blaze_ladder::run::make_one::CallContextKey]) {
        let shared = self.heap.shared();
        self.builder = builder;
        self.shared_front = Some(std::sync::Arc::new_in(
            blaze_ladder::front2::program::lazy::SharedLazyFront::new_in(shared)
                .with_backing_heads(self.backing_heads.clone())
                .with_witness_profiling()
                .with_witness_specializations(selected),
            shared,
        ));
    }

    fn start(&mut self) -> Result<Roots<'r>, ParentError> {
        let names = self.names()?;
        self.watch.see(Step::Began(Stage::Roots));
        special::run_roots(names.records, names.lang_crates, self.builder.settings.panic, self.exports, names.frame, self.heap.alloc(), self.alloc).map_err(ParentError::Roots)
    }

    fn ids(&mut self) -> Result<ReadableRunIds<'h>, ParentError> {
        (self.ids)()
    }

    fn maker(&mut self, start: &Roots<'r>, ids: &ReadableRunIds<'h>) -> Result<VerifiedRunMaker<'h>, ParentError> {
        let (names, crates) = self.names_and_crates()?;
        let tables = self.heap.alloc();
        let shared = self.heap.shared();
        let shared_front = self
            .shared_front
            .get_or_insert_with(|| {
                std::sync::Arc::new_in(
                    blaze_ladder::front2::program::lazy::SharedLazyFront::new_in(shared)
                        .with_backing_heads(self.backing_heads.clone()),
                    shared,
                )
            })
            .clone();
        let builder_ref: &'h Builder = &*names.frame.alloc(self.builder);
        // `run_roots` start by the rule (`MakerStart::ByRule`): what `Maker::new` did, sealed
        // through `CodePool::serial_maker_of_roots` (Rules 30, 73, 74). Cold Tier-0 compiles skip
        // eager `EmitMode::Full` `BLZLIR02` deep-cloning; Tier-1 opt lowers LIR on demand only
        // for promoted hot functions.
        let inner = crate::code_pool::CodePool::serial_maker_of_roots(
            names,
            start.maker_entry(),
            start,
            ByKind::new(self.typed.over(*ids)),
            builder_ref,
            Some(self.make_watch),
            Some(&shared_front),
            None,
            None,
            tables,
        );
        let prefetch = PrefetchContext {
            root: self.root,
            crates,
            typed: self.typed.sync_over(*ids),
            builder: self.builder,
            entry: start.maker_entry(),
            maker_start: start.maker_start,
            shared_front,
            backing_heads: self.backing_heads.clone(),
            impl_shelf: self.impl_shelf,
            heap: self.heap,
        };
        Ok(VerifiedRunMaker {
            inner,
            ids: *ids,
            typed: self.typed,
            builder: self.builder,
            unified_frame: None,
            unified_stats: UnifiedFastPathStats::default(),
            verified: self.verified.take(),
            pending_enclosers: crate::test_drive::suite_cache::LocalEnclosers::default(),
            clock: Some(self.make_watch.clock),
            make_ns: 0,
            verify_ns: 0,
            prefetch: Some(prefetch),
        })
    }

    /// From the names records: the checker key's library item (its first 16 bytes,
    /// front2 keys.rs `checker_of`), its module's path and its name.
    fn path_of(&mut self, item: ItemKey) -> Option<Box<str>> {
        self.records_shown(item)?.path().map(Box::from)
    }

    /// By the lazy program's printer when the maker made it (its key map files every member,
    /// so a fn of an impl is named by the impl's header), else from the records alone.
    fn named(&mut self, maker: Option<&VerifiedRunMaker<'h>>, tabled: ItemKey, name: &[u8]) -> crate::run_fault::Named {
        use crate::run_fault::Named;
        if let Some(shown) = maker.and_then(|maker| maker.instance_shown(tabled, name)) {
            return Named::Shown { item: shown.item, args: shown.args };
        }
        match self.records_shown(tabled) {
            Some(item) => Named::Shown { item, args: None },
            None => Named::Item(tabled),
        }
    }

    /// By the lazy program the maker made (its key map places members too); none without it.
    fn site_shown(&mut self, maker: Option<&VerifiedRunMaker<'h>>, item: ItemKey, site: u32) -> Option<crate::run_fault::SiteShown> {
        let (file, line, column) = maker?.site_shown(item, site)?;
        Some(crate::run_fault::SiteShown { file: Box::from(file), line, column })
    }

    fn watch(&self) -> &dyn Watch {
        self.watch
    }

    fn set_local_enclosers(&self, maker: &mut VerifiedRunMaker<'h>, enclosers: crate::test_drive::suite_cache::LocalEnclosers) {
        maker.set_enclosers(enclosers);
    }

    fn record_made(
        &self,
        maker: &mut VerifiedRunMaker<'h>,
        ids: &ReadableRunIds<'h>,
        symbol: CodeSymbol,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
        under: CodeKey,
        builder: &Builder,
    ) {
        if let Some(verified) = maker.verified.as_mut() {
            verified.record_made(symbol, tabled, name, entry, under, ids, builder, self.heap.alloc());
        }
    }

    fn verified_closed_contents<'a>(&self, alloc: Alloc<'a>) -> crate::test_cache::VerifiedClosedContents<'a> {
        match self.verified.as_ref() {
            Some(verified) => verified.closed_contents(alloc),
            None => crate::test_cache::VerifiedClosedContents::empty(alloc),
        }
    }

    fn take_verified(&mut self, maker: Option<&mut VerifiedRunMaker<'h>>) -> Option<crate::test_cache::VerifiedCache> {
        maker.and_then(VerifiedRunMaker::take_verified).or_else(|| self.verified.take())
    }

    fn build_blzlir(
        &self,
        maker: &mut VerifiedRunMaker<'h>,
        grant: &Runnable,
        tabled: ItemKey,
        name: &[u8],
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        out: &mut AVec<'_, u8>,
    ) -> bool {
        maker.build_blzlir(grant, tabled, name, machine, out)
    }

    fn clock(&self) -> Option<blaze_core::wait::Monotonic> {
        Some(self.make_watch.clock)
    }

    fn top_compile_alloc(&self) -> Option<blaze_own::SharedAlloc<'static>> {
        Some(self.heap.shared())
    }

    fn maker_timings(&self, maker: &VerifiedRunMaker<'h>) -> (u64, u64) {
        (maker.make_ns(), maker.verify_ns())
    }

    fn take_last_make(&self, maker: &mut VerifiedRunMaker<'h>) -> Option<MakeSizes> {
        maker.take_last_make()
    }

    fn take_captured_lir(&self, maker: &mut VerifiedRunMaker<'h>) -> Option<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>> {
        maker.take_captured_lir()
    }

    fn item_text_bytes(&mut self, item: ItemKey) -> Option<usize> {
        use blaze_ladder::front2::source::NamesSource;
        use blaze_scope::items_record::ItemPrefix;
        let records = self.kept.map(|(names, _)| names.records)?;
        let prefix = item.0.to_be_bytes();
        let mut probe = [0u8; 32];
        probe[..16].copy_from_slice(&prefix);
        let krate = records.crate_of(blaze_id::ItemKey(blaze_ids::ContentId(probe)))?;
        let items_rec = records.items_record(krate)?;
        if let ItemPrefix::One(idx) = items_rec.find_item_prefix(&prefix)
            && let Ok(Some(row)) = items_rec.item_at(idx)
            && let Some(span) = row.text
        {
            return usize::try_from(span.len).ok();
        }
        if let Ok(Some(member_key)) = records.member_beginning(krate, item)
            && let Ok(Some((owner, _))) = items_rec.member_owner(member_key)
            && let Ok(Some(members)) = items_rec.members(owner)
        {
            for member in members.iter() {
                if let Ok(m) = member
                    && m.key == member_key
                    && let Some(span) = m.text
                {
                    return usize::try_from(span.len).ok();
                }
            }
        }
        None
    }
}

impl Publication for CommandFront<'_, '_, '_> {
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
        record_publication(symbol, record, no_personality, values, || self.names())
    }
}

pub(crate) fn record_publication<'h>(
    symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut AVec<'_, u8>,
    names: impl FnOnce() -> Result<NamesRecords<'h>, ParentError>,
) -> Result<bool, ParentError> {
    let view = blaze_tier::record::read(record).map_err(|why| ParentError::Decode { symbol, why })?;
    if no_personality && view.unwind().map_err(|why| ParentError::Unwind { symbol, why })?.lands() {
        return Ok(true);
    }
    if view.position_slots() != 0 {
        // A store hit can be the first need of the run. Resolving the coordinates from
        // today's names records needs neither a body check nor a maker.
        let records = names()?.records;
        let alloc = *values.allocator();
        position_values(&view, symbol, values, |item, site| records.source_position(item, site, alloc))?;
    }
    Ok(false)
}

fn position_values(
    view: &blaze_tier::record::RecordView<'_>,
    symbol: [u8; 32],
    values: &mut AVec<'_, u8>,
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
) -> Result<(), ParentError> {
    let mut previous = None;
    for index in 0..view.position_slots() {
        let row = view.position_slot(index);
        let site = (ItemKey(row.item), row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            _ => {
                let answer = source(site.0, site.1).map_err(|why| ParentError::Position { symbol, row, why })?;
                previous = Some((site, answer));
                answer
            }
        };
        values.extend_from_slice(&row.field.value(answer).to_le_bytes());
    }
    Ok(())
}

impl<'h, 'c, 'r> CommandFront<'h, 'c, 'r> {
    /// The checker key `item` by the one printer (front2 item_shown.rs `ItemShown`) over the
    /// names records alone: its library item (the key's first 16 bytes, front2 keys.rs
    /// `checker_of`). `None`: no library item begins so (a member's key, which only a key map
    /// files: [`Front::named`] asks the maker's program first).
    fn records_shown(&mut self, item: ItemKey) -> Option<blaze_ladder::front2::item_shown::ItemShown> {
        use blaze_ladder::front2::source::NamesSource;
        let records = match self.names() {
            Ok(names) => names.records,
            Err(why) => {
                bstd::error::ignored(why, Ignore::NamingForReport);
                return None;
            }
        };
        let lib = records.key_beginning(item.0.to_be_bytes())?;
        Some(blaze_ladder::front2::item_shown::ItemShown::of_lib(records, lib))
    }
}

/// HOW THE PROGRAM GETS A RECORD'S BYTES (rule 78: the one seam, each strategy tested equal on
/// the wire): one file a record named by its BLAKE3's 64 hex digits, which the launcher reads
/// ([`RecordsDir`], the command's default until the inline tests pass on a clean compile), or
/// sent inline over descriptor 3 ([`crate::run_bytes::RunBytes`]); each caller picks one at
/// its one seam line ([`crate::run_bytes::Chosen::of`]). Either way the program verifies the bytes against the id
/// before it places them (blaze-launch-rt run_mode/received.rs and `RecordSource`).
pub(crate) trait Folder {
    /// A publication (or a start-list group) begins: what was queued for the last one and
    /// never taken is dropped as not sent (its answer failed part way, so no frame carried it).
    fn begin(&mut self);
    /// `record` filed (a file already there holds equal bytes and is not written again), or
    /// queued to be sent inline once a run: its id.
    fn file(&mut self, record: &[u8]) -> Result<RecordId, ParentError>;
    /// Like [`Folder::file`], carrying the entry's immutable CAS content key when known so an
    /// inline folder can look up a memoized `(CodeKey -> RecordId)` and skip re-hashing CAS hits.
    fn file_keyed(&mut self, _key: Option<CodeKey>, record: &[u8]) -> Result<RecordId, ParentError> {
        self.file(record)
    }
    /// Seeds a pure content-addressed `(CodeKey -> RecordId)` memo entry (never carries a
    /// function symbol; rule 76).
    fn seed_key_record(&mut self, _key: CodeKey, _record: RecordId) {}
    /// Records that `record` (stored under `code`, if a code record) was pre-loaded by a
    /// `WarmBootImage`, keeping crash-report recovery and the `CodeKey -> RecordId` memo intact.
    fn note_preloaded(&mut self, _record: RecordId, _code: Option<CodeKey>) {}
    /// Where `record`'s bytes are kept past this run, told after it was filed: what a replay
    /// ([`Folder::ahead`]) and a crash's read ([`Folder::read`]) find them by. The files
    /// control's file is its keeping.
    fn kept(&mut self, record: RecordId, kept: Kept, store: &mut dyn CodeStore) -> Result<(), ParentError>;
    /// A start-list record placed ahead: whether its bytes are there to place it (its file; or
    /// found through the store and queued). `code`: the code row's key; `None` for a datum,
    /// `symbol` its static's or vtable's.
    fn ahead<F: Front>(&mut self, symbol: Symbol, record: &RecordId, code: Option<CodeKey>, front: &F, store: &dyn CodeStore) -> Result<bool, ParentError>;
    /// The records queued since [`Folder::begin`], handed to the one writer, which frames them
    /// before anything that names them.
    fn take(&mut self) -> Sent<'_>;
    /// The bytes of code record `record` into `into` (a crash report reads the record the pc is
    /// in, run_fault.rs): one not kept is refused by name.
    fn read<F: Front>(&self, record: &RecordId, front: &F, store: &dyn CodeStore, into: &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError>;
}

/// The files control's [`Folder`]: `<HOME>/` [`RECORDS`].
#[derive(Clone, Copy)]
pub(crate) struct RecordsDir<'r> {
    pub cx: &'r Cx,
    pub dir: &'r Dir<ReadWrite>,
}

/// A record's file name: its id's 64 hex digits.
fn file_name(id: &[u8; 32], out: &mut [u8; 64]) -> Result<Path, ParentError> {
    // 64 lowercase hex digits, the form the launcher reads.
    *out = blaze_hex::encode_array(id);
    // The digits are ASCII: always UTF-8.
    let name = core::str::from_utf8(out).map_err(|_| ParentError::RecordName { record: *id })?;
    Path::new(name).map_err(ParentError::Path)
}

impl Folder for RecordsDir<'_> {
    /// Nothing is queued: a record is a file once filed.
    fn begin(&mut self) {}

    /// Its file is its keeping.
    fn kept(&mut self, _record: RecordId, _kept: Kept, _store: &mut dyn CodeStore) -> Result<(), ParentError> {
        Ok(())
    }

    /// Whether the file of `record` is there.
    fn ahead<F: Front>(&mut self, _symbol: Symbol, record: &RecordId, _code: Option<CodeKey>, _front: &F, _store: &dyn CodeStore) -> Result<bool, ParentError> {
        let mut name = [0u8; 64];
        let path = file_name(&record.0, &mut name)?;
        Ok(self.dir.stat(self.cx, &path).map_err(ParentError::Fs)?.is_some())
    }

    fn take(&mut self) -> Sent<'_> {
        Sent::NONE
    }

    /// The bytes of `record`'s file: a file not there is the folder's refusal, named.
    fn read<F: Front>(&self, record: &RecordId, _front: &F, _store: &dyn CodeStore, into: &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError> {
        let mut name = [0u8; 64];
        let path = file_name(&record.0, &mut name)?;
        self.dir.read_all(self.cx, &path, into).map_err(ParentError::Fs)?;
        Ok(())
    }

    fn file(&mut self, record: &[u8]) -> Result<RecordId, ParentError> {
        let id = blaze_blake3::hash(record);
        let mut name = [0u8; 64];
        let path = file_name(&id, &mut name)?;
        if self.dir.stat(self.cx, &path).map_err(ParentError::Fs)?.is_none() {
            self.dir.publish(self.cx, &path, Content::bytes(record), Durable::No).map_err(ParentError::Fs)?;
        }
        Ok(RecordId(id))
    }
}

/// What a run's first calls cost, the closing line: `code records: reached R, found F, made M,
/// unkeyed U`. A row placed from today's start list counts as reached and found.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct Tally {
    pub reached: usize,
    pub found: usize,
    pub made: usize,
    pub unkeyed: usize,
    pub need_rpcs: u64,
    pub make_ns: u64,
    pub verify_ns: u64,
    pub need_serve_ns: u64,
}

impl fmt::Display for Tally {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} compiled · {} cached ({} reached{})",
            blaze_report::ui::fmt_count(self.made as u64),
            blaze_report::ui::fmt_count(self.found as u64),
            blaze_report::ui::fmt_count(self.reached as u64),
            if self.unkeyed > 0 { std::format!(", {} unkeyed", self.unkeyed) } else { std::string::String::new() },
        )
    }
}

/// Whether the run built the front end (the roots and the walk: [`ensure`]'s first build), and
/// for what (rule 16: the profile says why a warm run cost one).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Built {
    /// Never built: every answer came from the start list.
    No,
    /// Built for the start's head: no list under today's certificate was placed.
    Head,
    /// Built by the first resolve, of `symbol`'s need.
    Need { symbol: [u8; 32] },
}

/// What the start list held at the run's start, as the profile says it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ListHeld {
    /// No list under the list's name.
    None,
    /// A list under today's certificate: its groups placed.
    Today,
    /// A list under another certificate: its symbols only, each resolved at its first call.
    Other,
    /// A list that did not read (an older form among them), rebuilt by this run.
    Unread(start_list::ReadError),
}

/// The start list's half of the closing count: `start list: placed P of F first answers (D
/// data, Q positioned); resolved after the list R; front end built: no` (or `yes (..)`,
/// naming why).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct StartTally {
    /// Code rows placed from today's list.
    pub placed: usize,
    /// This run's first answers with a record, the placed ones included.
    pub answered: usize,
    /// Datum rows placed from today's list.
    pub data: usize,
    /// Positioned groups placed from today's list (start_list.rs version 5), counted among
    /// `placed`.
    pub positioned: usize,
    /// Symbols asked of the resolver (each once; an unknown one too).
    pub resolved: usize,
    pub built: Built,
    pub held: ListHeld,
}

impl fmt::Display for StartTally {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "start list: placed {} of {} first answers ({} data, {} positioned); resolved after the list {}; front end built: ",
            self.placed, self.answered, self.data, self.positioned, self.resolved
        )?;
        match self.built {
            Built::No => f.write_str("no")?,
            Built::Head => f.write_str("yes (the start's head: no list under today's certificate)")?,
            Built::Need { symbol } => {
                // The symbol's first 12 hex digits.
                write!(f, "yes (first need: {})", Hex(&symbol[..6]))?;
            }
        }
        match self.held {
            ListHeld::None => f.write_str("; no list held"),
            ListHeld::Today => Ok(()),
            ListHeld::Other => f.write_str("; the list held is another certificate's, its rows resolved at their first calls"),
            ListHeld::Unread(why) => write!(f, "; the list held was not read ({why}), and this run's replaces it"),
        }
    }
}

/// The run's closing count for the profile (phases.rs): the code records' line and the start
/// list's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct RunTally {
    pub codes: Tally,
    pub start: StartTally,
    pub lowerings: LoweringCounts,
    /// The record walk's own counts (body_ids.rs `Counts`): its names' longest, most items and
    /// arena bytes among them; `None` when the run never started the walk.
    pub walk: Option<body_ids::Counts>,
    /// The run viewer's files in `.blaze/runs/`; `None` with telemetry off (own_process.rs).
    pub telemetry: Option<TelemetryFiles>,
    pub boot_image_hit: bool,
    pub opt_hits: u32,
    pub opt_promoted: u32,
    /// Sub-phase wall times inside `program_run` (Rule 16): pre-spawn boot/front setup,
    /// child JIT loop, and post-exit `start_list`/`BZBI01`/`BPG1`/root persistence.
    pub pre_front_ms: u64,
    pub jit_loop_ms: u64,
    pub post_boot_image_ms: u64,
}

/// Type-level distinction between symbols actually demanded/executed by the child process
/// (`Up::Need` or non-zero `TierUpUp::Heat`) and unsolicited speculative publishes
/// (Rule 73: prevents speculative prefetches from polluting `start_list` or `BPG1`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ExecutedSym(pub(crate) Symbol);

/// Symbol published proactively via speculative prefetch or startup PGO warm-up; enters
/// `Needs::first()` (`start_list`) ONLY if promoted via [`Needs::mark_executed`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct SpeculatedSym(pub(crate) Symbol);

/// Zero-overhead read-only lookup of decayed `BPG1` PGO weights per function symbol,
/// implemented for both `SymbolTierTable` (`own_process.rs`) and `ByHash<[u8; 32], u64, A>`
/// (unit tests).
pub(crate) trait PgoWeights {
    fn is_empty(&self) -> bool;
    fn weight(&self, sym: &[u8; 32]) -> u64;
    fn for_each(&self, f: &mut dyn FnMut([u8; 32], u64));
}

impl<A: Allocator> PgoWeights for ByHash<[u8; 32], u64, A> {
    fn is_empty(&self) -> bool {
        ByHash::is_empty(self)
    }

    fn weight(&self, sym: &[u8; 32]) -> u64 {
        self.get(sym).copied().unwrap_or(0)
    }

    fn for_each(&self, f: &mut dyn FnMut([u8; 32], u64)) {
        for (&sym, &weight) in self.iter() {
            f(sym, weight);
        }
    }
}

/// The run viewer's files of one run (`<stem>.build.json` written twice, the `.telem` ring and
/// `.meta` removed at its end): lossy by design, since the program runs without them, so each
/// write or removal that failed is counted here for the profile's `run` line, never dropped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TelemetryFiles {
    /// The `.blaze/runs/` folder could not be opened: nothing written or removed.
    pub folder_unopened: bool,
    pub written: u32,
    pub unwritten: u32,
    pub removed: u32,
    /// Removals that failed (a file not there is not one).
    pub unremoved: u32,
    /// The home's `.blaze` folder could not be opened to look at the viewer's lock: the ring and
    /// its meta are kept for `blaze gc` to sweep (gc.rs), not removed under a viewer.
    pub viewer_unknown: bool,
}

impl TelemetryFiles {
    pub(crate) const NONE: TelemetryFiles = TelemetryFiles { folder_unopened: false, written: 0, unwritten: 0, removed: 0, unremoved: 0, viewer_unknown: false };
}

impl fmt::Display for TelemetryFiles {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.folder_unopened {
            return f.write_str("telemetry files: none written, the folder .blaze/runs/ not opened");
        }
        write!(f, "telemetry files: {} written, {} not written, {} removed, {} not removed", self.written, self.unwritten, self.removed, self.unremoved)?;
        if self.viewer_unknown {
            f.write_str("; the viewer's lock not looked at (the .blaze folder not opened): the ring kept for blaze gc")?;
        }
        Ok(())
    }
}

/// The body ids and the maker: made on the first row stepped.
struct Heavy<I, M> {
    ids: I,
    maker: M,
}

/// The roots and the walk over them: made on the first call the start list does not answer.
struct Started<'a, S, I, M> {
    start: S,
    walk: Walk<'a>,
    scratch: Scratch<'a>,
    /// A special record's declared rows, reused.
    list: DeclaredList<'a>,
    heavy: Option<Heavy<I, M>>,
}

/// Owned variant of [`start_list::Group`] used by [`Lazy::collect_unchanged_workspace_groups`]
/// when overlaying unchanged workspace functions into a `BZBI01` boot image on `Held::Other`.
pub(crate) struct OwnedGroup<'a> {
    pub data: AVec<'a, Datum>,
    pub named: AVec<'a, Symbol>,
    pub values: AVec<'a, u8>,
    pub code: Row,
}

impl<'a> OwnedGroup<'a> {
    pub(crate) fn as_group(&self) -> start_list::Group<'_> {
        start_list::Group {
            data: self.data.as_slice(),
            named: self.named.as_slice(),
            values: self.values.as_slice(),
            code: self.code,
        }
    }
}

/// THE LAZY PARENT (the module's doc): the one [`Resolve`].
pub(crate) struct Lazy<'r, 'a, F: Front, D: Folder> {
    cx: &'r Cx,
    front: F,
    folder: D,
    store: &'r mut dyn CodeStore,
    builder: Builder,
    alloc: Alloc<'a>,
    started: Option<Started<'a, F::Start, F::Ids, F::Maker>>,
    /// The symbols placed from today's start list, sorted, each with the list's proof that it
    /// may run (run_ids.rs `Runnable::listed`): their records are published, and the walk steps
    /// such a row (found in the store) only to reach a callee the program asks for, under that
    /// proof, never the gate again (rule 74).
    placed: AVec<'a, ([u8; 32], Runnable, CodeKey)>,
    /// The last record's declared symbols, handed out in [`Resolved::Record`].
    declares: AVec<'a, Symbol>,
    /// The rows stepped walking forward from the roots to reach a callee no placed row led to
    /// (answer (c)): not handed to the program yet, so each is served when the program asks.
    ahead: AVec<'a, Ahead<'a>>,
    /// The statics told (or being told in the answer at hand), by symbol: each is sent
    /// once a run, with the first record that reaches it.
    told: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// The last record's statics not told before, handed out in [`Resolved::Record`].
    data: AVec<'a, Datum>,
    /// The static rows of the answer at hand still to serve (a work list: a static's value may
    /// name another).
    statics: AVec<'a, usize>,
    /// The statics the answer at hand's record and data name, handed out in
    /// [`Resolved::Record`].
    named: AVec<'a, Symbol>,
    tally: Tally,
    /// Whether, and for what, the front end was built ([`ensure`]'s first build).
    built: Built,
    /// Where the code is made ([`Lazy::make_by`]; `Serial` from [`Lazy::new`]).
    codes: Codes,
    /// Under `Pooled`: all rows currently in `How::Making` (both demanded and speculative)
    /// across concurrent Tier-0 worker threads, enabling true multi-demand parallelism.
    in_flight: AVec<'a, InFlight>,
    /// Monotonic sequence number assigned to each [`InFlight`] entry so `row == None` lookups
    /// only wait on in-flight work that could actually declare the demanded symbol.
    next_flight_seq: u64,
    /// Bounded per-symbol wait state for `row == None` lookups while `in_flight` is non-empty.
    unknown_probes: AVec<'a, UnknownProbe>,
    /// Symbols already settled as `PooledLookup::Unknown` after draining their in-flight window,
    /// so the follow-on `Needs::answer` -> `Lazy::resolve` settles `Resolved::Unknown` promptly
    /// even if unrelated speculative jobs remain in `in_flight`.
    settled_unknown: AVec<'a, [u8; 32]>,
    /// Legacy single-ask cursor for `Lazy::publication` / `asked()` / `made()` (`test_drive.rs`).
    last_asked: Option<[u8; 32]>,
    /// Speculative pre-warm / prefetch errors held per symbol until/unless the child actually
    /// requests that symbol via `Up::Need` (never failing a run for an uncalled branch).
    held_errors: AVec<'a, ([u8; 32], ParentError)>,
    /// Under `Pooled`: the rows the forward walk stepped for the need at hand, kept across
    /// its waits so the bound [`MOST_WALKED`] is the need's, not each try's.
    walked: usize,
    /// Under `Pooled`: the ready pass's work list (a row's statics, then theirs), reused.
    readying: AVec<'a, usize>,
    /// Scratch buffer holding CAS-loaded opt `CodeRecord` bytes served on first `Need`.
    opt_buf: AVec<'a, u8>,
    /// Canonical `-O0` `RecordId` for `start_list` when the last `publication` served an opt
    /// `CodeRecord` directly from CAS.
    last_start_record: Option<RecordId>,
    /// Canonical `-O0` source-position values matching `last_start_record` when `publication`
    /// served a positioned opt `CodeRecord` directly from CAS.
    last_start_values: AVec<'a, u8>,
    last_start_named: AVec<'a, Symbol>,
    /// Bounded top-N per-function compilation timings collected from `maker.take_last_make()`
    /// (plus background prefetch workers) for `blaze run --stats`.
    top_compile: Option<crate::compile_stats::CompileTopStats>,
    /// Most recently served walk row in `Lazy::publication`, used by `drive_tiered` to trigger
    /// speculative direct-callee prefetch even on `HomeCodeStore` hits.
    last_served_row: Option<usize>,
    /// Cumulative number of speculative compiles begun during this run, bounded by
    /// `spec_limit + 2 * (need_rpcs + executed_speculative)` so a CAS miss never compiles tens of
    /// thousands of uncalled functions behind a small executed set (Rule 18).
    speculative_begun: usize,
    /// Cumulative number of previously-speculated symbols confirmed executed by the child
    /// (`Needs::mark_executed == Ok(true)` via `TierUpUp::Heat` / `TierUpUp::Request`).
    executed_speculative: u64,
}

/// Whether an in-flight pooled walk row was begun for a trapped demand or speculatively.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FlightKind {
    Demand,
    Speculative,
}

/// Maximum `row == None` speculative waits for one unresolved symbol before settling `Unknown`
/// promptly (Rule 18: prevents re-chaining indefinitely onto unrelated speculative prefetch waves).
const MAX_UNKNOWN_IN_FLIGHT_WAITS: usize = 64;

/// Bounded per-symbol probe state when a demanded symbol is not yet in `started.walk` while
/// `in_flight` is non-empty.
struct UnknownProbe {
    symbol: [u8; 32],
    max_seq: u64,
    walk_len: usize,
    waits: usize,
}

/// One row currently in `How::Making` under [`Codes::Pooled`].
struct InFlight {
    pending: body_ids::Pending,
    proof: Runnable,
    symbol: [u8; 32],
    kind: FlightKind,
    /// Cold speculative lookahead depth (`0` for `Demand` or upgraded-to-`Demand`,
    /// `parent_depth + 1` for `Speculative`).
    spec_depth: u8,
    /// Monotonic birth sequence within this [`Lazy`] instance.
    seq: u64,
}

/// Owned, `Send` work descriptor for compiling one walk row on a parallel Tier-0 worker thread.
pub(crate) struct PooledJob {
    pub symbol: [u8; 32],
    pub order: body_ids::Order,
    pub name: Vec<u8, blaze_own::SharedAlloc<'static>>,
    pub proof: Runnable,
    pub enclosers: crate::test_drive::suite_cache::LocalEnclosers,
}

/// Owned, `Send` lowering work descriptor for background `TierUpJob::LowerAndOptimize`.
pub(crate) struct BlzlirJob {
    pub symbol: [u8; 32],
    pub base_key: [u8; 32],
    pub tabled: ItemKey,
    pub name: Vec<u8, blaze_own::SharedAlloc<'static>>,
    pub proof: Runnable,
    pub enclosers: crate::test_drive::suite_cache::LocalEnclosers,
    pub lir_cas_key: Option<[u8; 32]>,
}

/// Outcome of non-blocking multi-demand lookup [`Lazy::begin_pooled_demand`].
pub(crate) enum PooledLookup {
    /// `symbol` (and every static/thread-local it needs) is ready in `Lazy`: call `Needs::answer`.
    Ready,
    /// `symbol` is not a function of the program: call `Needs::answer` (emits `Failed Unresolved`).
    Unknown,
    /// Walk row `job.symbol` (either `symbol` itself, a shared static/TLS it depends on, or a
    /// forward-walk row) was begun in `How::Making` and must be dispatched onto a Tier-0 worker.
    Begun(PooledJob),
    /// `waiting_on` (either `symbol` itself or a static/walk row it depends on) is already in
    /// `in_flight` (upgraded to `Demand` in-place); attach waiter in `JitScheduler` with 0
    /// duplicate compiles.
    AlreadyInFlight { waiting_on: [u8; 32] },
}

fn speculative_in_flight(in_flight: &[InFlight]) -> usize {
    in_flight.iter().filter(|f| f.kind == FlightKind::Speculative).count()
}

fn clear_unknown_state(
    symbol: [u8; 32],
    unknown_probes: &mut AVec<'_, UnknownProbe>,
    settled_unknown: &mut AVec<'_, [u8; 32]>,
) {
    if let Some(pos) = unknown_probes.iter().position(|p| p.symbol == symbol) {
        unknown_probes.remove_swap(pos);
    }
    if let Some(pos) = settled_unknown.iter().position(|s| *s == symbol) {
        settled_unknown.remove_swap(pos);
    }
}

/// Chooses the next in-flight row that could still declare an unreached `symbol` (`row == None`),
/// or returns `None` once the in-flight window has drained (or hit `MAX_UNKNOWN_IN_FLIGHT_WAITS`)
/// without revealing `symbol`, so truly unknown symbols settle `Unknown` promptly instead of
/// re-chaining onto unrelated speculative waves until the 270 s hard timeout.
fn pick_unknown_in_flight(
    symbol: [u8; 32],
    walk_len: usize,
    in_flight: &[InFlight],
    unknown_probes: &mut AVec<'_, UnknownProbe>,
) -> Option<[u8; 32]> {
    if in_flight.is_empty() {
        if let Some(pos) = unknown_probes.iter().position(|p| p.symbol == symbol) {
            unknown_probes.remove_swap(pos);
        }
        return None;
    }
    let current_max_seq = in_flight.iter().map(|f| f.seq).max().unwrap_or(0);
    let pos = if let Some(pos) = unknown_probes.iter().position(|p| p.symbol == symbol) {
        let probe = &mut unknown_probes[pos];
        if walk_len > probe.walk_len {
            probe.walk_len = walk_len;
            probe.max_seq = current_max_seq;
        }
        pos
    } else {
        unknown_probes.push(UnknownProbe {
            symbol,
            max_seq: current_max_seq,
            walk_len,
            waits: 0,
        });
        unknown_probes.len() - 1
    };
    let probe = &mut unknown_probes[pos];
    let demand_cand = in_flight
        .iter()
        .filter(|f| f.kind == FlightKind::Demand && f.seq <= probe.max_seq)
        .min_by_key(|f| f.seq);
    let cand = if demand_cand.is_some() {
        demand_cand
    } else if probe.waits < MAX_UNKNOWN_IN_FLIGHT_WAITS {
        in_flight.iter().filter(|f| f.seq <= probe.max_seq).min_by_key(|f| f.seq)
    } else {
        None
    };
    if let Some(flight) = cand {
        probe.waits = probe.waits.saturating_add(1);
        Some(flight.symbol)
    } else {
        unknown_probes.remove_swap(pos);
        None
    }
}

fn make_pooled_job(
    walk: &Walk<'_>,
    pending: &body_ids::Pending,
    proof: Runnable,
    symbol: [u8; 32],
    shared: blaze_own::SharedAlloc<'static>,
) -> PooledJob {
    let row = pending.row();
    let tabled = walk.tabled(row);
    let enclosers = crate::test_drive::suite_cache::local_enclosers_of(walk, row, tabled);
    let raw_name = walk.name(row);
    let mut name = Vec::with_capacity_in(raw_name.len(), shared);
    name.extend_from_slice(raw_name);
    PooledJob { symbol, order: pending.order(), name, proof, enclosers }
}

/// Outcome of one speculative step attempt in [`Lazy::try_begin_speculative`].
enum SpeculativeBegin {
    /// Row hit `HomeCodeStore` (or stepped immediately) and was staged in `Lazy::ahead`.
    CachedReady,
    /// Row missed cache and was moved to `How::Making` for a parallel Tier-0 worker.
    Begun(PooledJob),
    /// Row was skipped (already placed/in-flight/non-waiting/at-limit, or gate/walk error held).
    Skipped,
}

/// What one step under either [`Codes`] did: stepped, or begun and waiting for its code.
enum Took {
    Stepped(Stepped),
    Begun,
}

/// A row of the walk, by its index: the one id [`Ahead`] and [`Cleared`] name a row by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct WalkRow(usize);

use cleared::Cleared;

/// The one home of [`Cleared`]: its fields are private here, so a row and a proof are paired
/// only by its two makers, each of which derives the proof FROM the row (its fn asked of the
/// gate, or its symbol found in today's list). A proof of another body cannot be handed to
/// [`step`]: there is no way to write the pair (rule 76).
mod cleared {
    use super::{CodeKey, Gate, ParentError, WalkRow};
    use crate::run_ids::Runnable;
    use blaze_ladder::body_ids::Walk;

    /// A row the gate let run, with its proof (run_ids.rs `Runnable`): what [`super::step`]
    /// takes, so no row is stepped that the gate did not let.
    pub(super) struct Cleared {
        row: WalkRow,
        proof: Runnable,
        placed_key: Option<CodeKey>,
    }

    impl Cleared {
        /// THE GATE for `row`, asked of `ids` now (run_ids.rs `RunIds::runnable`) for the row's
        /// own fn: its proof, or the parent's stop naming the fn and why (rule 19).
        pub(super) fn gated<G: Gate + ?Sized>(walk: &Walk<'_>, ids: &G, row: usize) -> Result<Cleared, ParentError> {
            let function = walk.tabled(row);
            let proof = ids.runnable(function).map_err(|why| ParentError::NotChecked { function, symbol: walk.symbol(row).0, why })?;
            Ok(Cleared { row: WalkRow(row), proof, placed_key: None })
        }

        /// `row`'s proof and already-verified [`CodeKey`] from today's start list / boot image,
        /// when the row's own symbol was placed from it (run_ids.rs `Runnable::listed`, rule 74);
        /// `None`: it was not.
        pub(super) fn placed(walk: &Walk<'_>, placed: &[([u8; 32], Runnable, CodeKey)], row: usize) -> Option<Cleared> {
            let symbol = walk.symbol(row).0;
            let at = placed.binary_search_by_key(&symbol, |placed| placed.0).ok()?;
            Some(Cleared { row: WalkRow(row), proof: placed[at].1, placed_key: Some(placed[at].2) })
        }

        /// The row, and the proof it was let run by, taken apart by the one step.
        pub(super) fn into_parts(self) -> (WalkRow, Runnable) {
            (self.row, self.proof)
        }

        /// The row, proof, and already-verified [`CodeKey`] when created via [`Cleared::placed`].
        pub(super) fn into_placed_parts(self) -> (WalkRow, Runnable, Option<CodeKey>) {
            (self.row, self.proof, self.placed_key)
        }
    }
}

/// What a made row's entry is (finding 16): put under its key, or made with none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Made {
    Put(CodeKey),
    Unkeyed(Unkeyed),
}

/// What one step answered: its entry found in the store under its key, or made (the scratch's
/// bytes are the made entry until the next step).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stepped {
    Found(CodeKey),
    Made(Made),
}

/// A row stepped ahead of its first call, as [`step`] answered it (finding 16): found, by its
/// key; or made, with its entry kept (the scratch's bytes are the next step's).
enum Ahead<'a> {
    Found { row: WalkRow, key: CodeKey },
    Made { row: WalkRow, made: Made, entry: AVec<'a, u8> },
}

impl Ahead<'_> {
    fn row(&self) -> WalkRow {
        match self {
            Ahead::Found { row, .. } | Ahead::Made { row, .. } => *row,
        }
    }
}

/// A row served at its first call ([`serve`]): found by its key, made now (its entry the
/// scratch's), or made ahead (its entry kept).
enum Served<'a> {
    Found(CodeKey),
    MadeNow(Made),
    MadeAhead(Made, AVec<'a, u8>),
}

impl<'r, 'a, F: Front, D: Folder> Lazy<'r, 'a, F, D> {
    /// Nothing of `front` is made here.
    pub(crate) fn new(cx: &'r Cx, front: F, folder: D, store: &'r mut dyn CodeStore, builder: Builder, alloc: Alloc<'a>) -> Lazy<'r, 'a, F, D> {
        Lazy {
            cx,
            front,
            folder,
            store,
            builder,
            alloc,
            started: None,
            placed: Vec::new_in(alloc),
            declares: Vec::new_in(alloc),
            ahead: Vec::new_in(alloc),
            told: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            data: Vec::new_in(alloc),
            statics: Vec::new_in(alloc),
            named: Vec::new_in(alloc),
            tally: Tally::default(),
            built: Built::No,
            codes: Codes::Serial,
            in_flight: Vec::new_in(alloc),
            next_flight_seq: 0,
            unknown_probes: Vec::new_in(alloc),
            settled_unknown: Vec::new_in(alloc),
            last_asked: None,
            held_errors: Vec::new_in(alloc),
            walked: 0,
            readying: Vec::new_in(alloc),
            opt_buf: Vec::new_in(alloc),
            last_start_record: None,
            last_start_values: Vec::new_in(alloc),
            last_start_named: Vec::new_in(alloc),
            top_compile: None,
            last_served_row: None,
            speculative_begun: 0,
            executed_speculative: 0,
        }
    }

    /// Explicit command monotonic clock from `front` (rule 75).
    pub(crate) fn clock(&self) -> Option<blaze_core::wait::Monotonic> {
        self.front.clock()
    }

    /// Accumulates wall-clock nanoseconds spent serving a demand `Up::Need` outside `Needs::serve`
    /// (e.g. awaiting an in-flight prefetch worker or completing a demand make in `drive_tiered`).
    pub(crate) fn note_need_serve_ns(&mut self, ns: u64) {
        self.tally.need_serve_ns = self.tally.need_serve_ns.saturating_add(ns);
    }

    /// Records compilation timing and per-function `MakeSizes` from a background prefetch worker.
    pub(crate) fn note_worker_make(&mut self, make_ns: u64, sizes: Option<&MakeSizes>) {
        self.tally.make_ns = self.tally.make_ns.saturating_add(make_ns);
        if let Some(sizes) = sizes {
            record_compile_sizes(&mut self.top_compile, &self.front, sizes);
        }
    }

    /// Takes the bounded per-function top-compile stats collected during this run.
    pub(crate) fn take_top_compile(&mut self) -> Option<crate::compile_stats::CompileTopStats> {
        self.top_compile.take()
    }

    /// Where this parent's code is made from now on (before its first need).
    pub(crate) fn make_by(&mut self, codes: Codes) {
        self.codes = codes;
    }

    /// Under [`Codes::Pooled`]: the make the last [`Resolved::Waiting`] waits for (`test_drive.rs`
    /// single-ask path); `None` when no row waits.
    pub(crate) fn asked(&self) -> Option<Ask<'_>> {
        let sym = self.last_asked?;
        let flight = self.in_flight.iter().find(|f| f.symbol == sym)?;
        let started = self.started.as_ref()?;
        let row = flight.pending.row();
        Some(Ask {
            key: flight.pending.key(),
            order: flight.pending.order(),
            name: started.walk.name(row),
            proof: flight.proof,
        })
    }

    /// Number of walk rows currently in `How::Making` under [`Codes::Pooled`].
    #[cfg_attr(not(test), allow(dead_code, reason = "inspected by multi-demand pooled JIT tests"))]
    pub(crate) fn in_flight_len(&self) -> usize {
        self.in_flight.len()
    }

    /// Whether `symbol` is currently in `How::Making` under [`Codes::Pooled`].
    #[cfg_attr(not(test), allow(dead_code, reason = "inspected by multi-demand pooled JIT tests"))]
    pub(crate) fn has_in_flight(&self, symbol: [u8; 32]) -> bool {
        self.in_flight.iter().any(|f| f.symbol == symbol)
    }

    fn in_flight_speculative_count(&self) -> usize {
        speculative_in_flight(self.in_flight.as_slice())
    }

    /// Records that a previously-speculated symbol was confirmed executed by the child
    /// (`Needs::mark_executed == Ok(true)`), expanding [`Self::max_total_speculative`]
    /// proportionally to real executed progress instead of self-throttling when prefetch succeeds.
    pub(crate) fn note_executed_speculative(&mut self) {
        self.executed_speculative = self.executed_speculative.saturating_add(1);
    }

    /// Upgrades an already-in-flight speculative compile for `symbol` to `FlightKind::Demand`
    /// (resetting `spec_depth = 0`) when the child traps on `symbol` while it is already active
    /// in `JitScheduler`.
    pub(crate) fn upgrade_in_flight_to_demand(&mut self, symbol: [u8; 32]) {
        if let Some(flight) = self.in_flight.iter_mut().find(|f| f.symbol == symbol) {
            flight.kind = FlightKind::Demand;
            flight.spec_depth = 0;
        }
    }

    /// Hard per-run cap on cumulative speculative compiles begun
    /// (`spec_limit + 2 * (need_rpcs + executed_speculative)`, Rule 18) so a CAS miss never
    /// compiles tens of thousands of uncalled functions behind a small executed set while
    /// successful speculation does not self-throttle.
    #[inline]
    fn max_total_speculative(&self, spec_limit: usize) -> usize {
        let executed = usize::try_from(self.tally.need_rpcs.saturating_add(self.executed_speculative)).unwrap_or(usize::MAX);
        spec_limit.saturating_add(executed.saturating_mul(2))
    }

    /// Non-blocking multi-demand lookup for `symbol` under [`Codes::Pooled`]:
    /// - Surfaces any held speculative refusal for `symbol` now that the child actually called it.
    /// - If `symbol` is already in `in_flight`, upgrades it to `FlightKind::Demand` in-place and
    ///   returns [`PooledLookup::AlreadyInFlight`] (zero duplicate compiles).
    /// - Steps placed rows and forward-walks up to [`MOST_WALKED`] as needed, then runs the
    ///   multi-demand ready pass for `symbol` and its un-`told` static/thread-local dependencies.
    /// - Returns [`PooledLookup::Ready`] when `symbol` (and its statics) are ready for
    ///   `Needs::answer`, [`PooledLookup::Unknown`] when no row or special record answers it,
    ///   [`PooledLookup::Begun`] when a walk row was moved to `How::Making` and needs a Tier-0
    ///   worker, or [`PooledLookup::AlreadyInFlight`] when `symbol` depends on an already
    ///   in-flight row (`waiting_on`).
    pub(crate) fn begin_pooled_demand(
        &mut self,
        symbol: &Symbol,
        shared: blaze_own::SharedAlloc<'static>,
    ) -> Result<PooledLookup, ParentError> {
        if let Some(pos) = self.held_errors.iter().position(|(sym, _)| *sym == symbol.0) {
            let (_, err) = self.held_errors.remove_swap(pos);
            return Err(err);
        }
        if let Some(flight) = self.in_flight.iter_mut().find(|f| f.symbol == symbol.0) {
            flight.kind = FlightKind::Demand;
            flight.spec_depth = 0;
            return Ok(PooledLookup::AlreadyInFlight { waiting_on: symbol.0 });
        }
        if self.started.is_none() && self.built == Built::No {
            self.built = Built::Need { symbol: symbol.0 };
        }
        let Lazy {
            cx,
            front,
            store,
            builder,
            alloc,
            started,
            placed,
            ahead,
            told,
            in_flight,
            next_flight_seq,
            unknown_probes,
            settled_unknown,
            held_errors,
            readying,
            top_compile,
            ..
        } = self;
        let started = ensure(started, front, *alloc)?;
        let builder = *builder;
        let code = CodeSymbol(symbol.0);
        let mut row = started.walk.row_of(&code);

        // 1. Step placed rows on the way (already verified for today's run, Rule 74) directly
        // from their verified `CodeKey` with zero `verify_instance` until `code` is reached.
        let mut at = 0usize;
        while row.is_none() && at < started.walk.len() {
            if started.walk.how(at) == How::Waiting
                && let Some(cleared) = Cleared::placed(&started.walk, placed.as_slice(), at)
            {
                let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                    at += 1;
                    continue;
                };
                let sym = started.walk.symbol(r).0;
                started
                    .walk
                    .step_placed::<RunError>(r, placed_key, &**store, front.form(), MOST_WALKED, &mut started.scratch)
                    .map_err(|why| ParentError::Walk { symbol: sym, why })?;
                row = started.walk.row_of(&code);
            }
            at += 1;
        }

        // 2. Special record (C entry shim, TLS getter/ender): idempotent & fast; handled by `Needs::answer`.
        if row.is_none() && started.start.special(&code, &builder, &mut **store, *alloc)?.is_some() {
            clear_unknown_state(symbol.0, unknown_probes, settled_unknown);
            return Ok(PooledLookup::Ready);
        }

        // 3. Forward walk from roots up to `MOST_WALKED` when the start-list cap broke the chain.
        let mut walked = 0usize;
        let mut at = 0usize;
        while row.is_none() && at < started.walk.len() {
            if started.walk.how(at) == How::Waiting {
                if walked == MOST_WALKED {
                    return Err(ParentError::TooFar { symbol: symbol.0, most: MOST_WALKED });
                }
                walked += 1;
                let cleared = clear(front, started, at)?;
                let (WalkRow(r), proof) = cleared.into_parts();
                if let Some(job) = begin_row_pooled(
                    cx,
                    front,
                    started,
                    &mut **store,
                    &builder,
                    ahead,
                    in_flight,
                    next_flight_seq,
                    top_compile,
                    r,
                    proof,
                    FlightKind::Demand,
                    true,
                    *alloc,
                    shared,
                )? {
                    return Ok(PooledLookup::Begun(job));
                }
                row = started.walk.row_of(&code);
            }
            at += 1;
        }

        let Some(row) = row else {
            // Wait only on in-flight compiles that were already active when `symbol` missed (or
            // after `walk.len()` actually grew), without mutating unrelated speculative jobs to
            // `Demand` / `spec_depth = 0`, so truly unknown symbols settle `Unknown` promptly.
            if let Some(waiting_on) =
                pick_unknown_in_flight(symbol.0, started.walk.len(), in_flight.as_slice(), unknown_probes)
            {
                return Ok(PooledLookup::AlreadyInFlight { waiting_on });
            }
            if !settled_unknown.contains(&symbol.0) {
                settled_unknown.push(symbol.0);
            }
            return Ok(PooledLookup::Unknown);
        };
        clear_unknown_state(symbol.0, unknown_probes, settled_unknown);
        if matches!(started.walk.kind(row), RowKind::Static | RowKind::ThreadLocal) {
            return Ok(PooledLookup::Unknown);
        }

        // 4. Multi-demand ready pass: ensure `row` and every transitive un-`told` static/TLS are `Done`.
        readying.clear();
        readying.push(row);
        let mut next = 0usize;
        while next < readying.len() {
            let at = readying[next];
            next += 1;
            match started.walk.how(at) {
                How::Waiting => {
                    let ssym = started.walk.symbol(at).0;
                    if let Some(pos) = held_errors.iter().position(|(sym, _)| *sym == ssym) {
                        let (_, err) = held_errors.remove_swap(pos);
                        return Err(err);
                    }
                    let cleared = clear(front, started, at)?;
                    let (WalkRow(r), proof) = cleared.into_parts();
                    if let Some(job) = begin_row_pooled(
                        cx,
                        front,
                        started,
                        &mut **store,
                        &builder,
                        ahead,
                        in_flight,
                        next_flight_seq,
                        top_compile,
                        r,
                        proof,
                        FlightKind::Demand,
                        true,
                        *alloc,
                        shared,
                    )? {
                        return Ok(PooledLookup::Begun(job));
                    }
                }
                How::Making => {
                    let dep = started.walk.symbol(at).0;
                    if let Some(flight) = in_flight.iter_mut().find(|f| f.symbol == dep) {
                        flight.kind = FlightKind::Demand;
                        flight.spec_depth = 0;
                    }
                    return Ok(PooledLookup::AlreadyInFlight { waiting_on: dep });
                }
                How::Done(_) => {}
            }
            for &callee in started.walk.declared(at) {
                let callee = callee as usize;
                if matches!(started.walk.kind(callee), RowKind::Static | RowKind::ThreadLocal)
                    && !told.contains(&started.walk.symbol(callee).0)
                    && !readying.contains(&callee)
                {
                    readying.push(callee);
                }
            }
        }
        Ok(PooledLookup::Ready)
    }

    /// Enqueues up to `spec_limit` uncached direct callees of the most recently served row
    /// under [`Codes::Pooled`], ranked descending by `pgo_weights`, appending each begun
    /// `(PooledJob, weight)` onto `out_callees` and any `HomeCodeStore`-hit callee symbol onto
    /// `out_cached_ready` for immediate unsolicited wire publication.
    pub(crate) fn prefetch_last_served(
        &mut self,
        pgo_weights: Option<&dyn PgoWeights>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_callees: &mut AVec<'_, (PooledJob, u64)>,
        out_cached_ready: &mut AVec<'_, [u8; 32]>,
    ) {
        if let Some(row) = self.last_served_row.take() {
            self.prefetch_direct_callees(row, 0, pgo_weights, spec_limit, shared, out_callees, out_cached_ready);
        }
    }

    /// Prefetches direct callees of a previously-speculated `symbol` newly confirmed executed
    /// (`TierUpUp::Heat`, `TierUpUp::Request`, or settled `Up::Need`) as a depth-0 root so the
    /// parallel wavefront stays ahead of child execution without waiting for a synchronous trap.
    pub(crate) fn prefetch_executed_symbol(
        &mut self,
        symbol: [u8; 32],
        pgo_weights: Option<&dyn PgoWeights>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_callees: &mut AVec<'_, (PooledJob, u64)>,
        out_cached_ready: &mut AVec<'_, [u8; 32]>,
    ) {
        let Some(row) = self.started.as_ref().and_then(|s| s.walk.row_of(&CodeSymbol(symbol))) else {
            return;
        };
        self.prefetch_direct_callees(row, 0, pgo_weights, spec_limit, shared, out_callees, out_cached_ready);
    }

    /// Speculatively begins `row` (an `Instance` row in `How::Waiting`) under [`Codes::Pooled`]:
    /// - Enforces the `Runnable` proof gate (`Cleared::gated`) before dispatch;
    /// - On `HomeCodeStore` hit (`Begun::Stepped`), caches the row in `self.ahead` immediately;
    /// - On cache miss (`Begun::Make`), records it in `self.in_flight` (`Speculative`, `spec_depth`)
    ///   and returns its owned [`PooledJob`] (up to `in_flight_cap` in-flight and
    ///   `max_total_speculative(spec_limit)` total);
    /// - Any gate or walk error is held per-symbol in `self.held_errors` and never fails the caller.
    fn try_begin_speculative(
        &mut self,
        row: usize,
        spec_depth: u8,
        spec_limit: usize,
        in_flight_cap: usize,
        shared: blaze_own::SharedAlloc<'static>,
    ) -> SpeculativeBegin {
        if self.codes != Codes::Pooled
            || spec_limit == 0
            || in_flight_cap == 0
            || self.in_flight_speculative_count() >= in_flight_cap
            || self.speculative_begun >= self.max_total_speculative(spec_limit)
        {
            return SpeculativeBegin::Skipped;
        }
        let Some(started) = self.started.as_mut() else {
            return SpeculativeBegin::Skipped;
        };
        if started.walk.how(row) != How::Waiting || started.walk.kind(row) != RowKind::Instance {
            return SpeculativeBegin::Skipped;
        }
        let symbol = started.walk.symbol(row).0;
        if self.placed.binary_search_by_key(&symbol, |p| p.0).is_ok()
            || self.in_flight.iter().any(|f| f.symbol == symbol)
            || self.held_errors.iter().any(|(s, _)| *s == symbol)
        {
            return SpeculativeBegin::Skipped;
        }
        let cleared = match clear(&mut self.front, started, row) {
            Ok(cleared) => cleared,
            Err(err) => {
                self.held_errors.push((symbol, err));
                return SpeculativeBegin::Skipped;
            }
        };
        let (WalkRow(row), proof) = cleared.into_parts();
        let tabled = started.walk.tabled(row);
        let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
        let heavy = match heavy(&mut self.front, &mut started.heavy, &started.start) {
            Ok(heavy) => heavy,
            Err(err) => {
                self.held_errors.push((symbol, err));
                return SpeculativeBegin::Skipped;
            }
        };
        self.front.set_local_enclosers(&mut heavy.maker, enclosers);
        match started.walk.begin(
            row,
            &heavy.ids,
            &mut *self.store,
            &self.builder,
            &self.builder.producer,
            &mut heavy.maker,
            self.front.form(),
            MOST_WALKED,
            &mut started.scratch,
        ) {
            Ok(body_ids::Begun::Stepped(one)) => {
                let stepped = match one.stepped {
                    body_ids::Stepped::Found(key) => Stepped::Found(key),
                    body_ids::Stepped::Made(key) => {
                        self.front.record_made(
                            &mut heavy.maker,
                            &heavy.ids,
                            CodeSymbol(symbol),
                            tabled,
                            started.walk.name(row),
                            started.scratch.made(),
                            key,
                            &self.builder,
                        );
                        Stepped::Made(Made::Put(key))
                    }
                    body_ids::Stepped::Unkeyed(unkeyed) => Stepped::Made(Made::Unkeyed(unkeyed)),
                };
                self.ahead.push(ahead_of_step(row, stepped, &started.scratch, self.alloc));
                SpeculativeBegin::CachedReady
            }
            Ok(body_ids::Begun::Make(pending)) => {
                let job = make_pooled_job(&started.walk, &pending, proof, symbol, shared);
                self.next_flight_seq = self.next_flight_seq.saturating_add(1);
                let seq = self.next_flight_seq;
                self.in_flight.push(InFlight {
                    pending,
                    proof,
                    symbol,
                    kind: FlightKind::Speculative,
                    spec_depth,
                    seq,
                });
                self.speculative_begun = self.speculative_begun.saturating_add(1);
                SpeculativeBegin::Begun(job)
            }
            Err(why) => {
                self.held_errors.push((symbol, ParentError::Walk { symbol, why }));
                SpeculativeBegin::Skipped
            }
        }
    }

    /// Speculatively begins uncached runnable direct callees of `row` (and passes through up to
    /// [`MAX_CACHED_PASSTHROUGH_STEPS`] `HomeCodeStore`-cached wrapper callees), ranked descending
    /// by `pgo_weights` (preserving declaration order on ties), appending each begun
    /// `(PooledJob, weight)` onto `out_callees` and each `CachedReady` symbol onto
    /// `out_cached_ready` for immediate unsolicited wire publication.
    ///
    /// - Hot callees (`weight >= PGO_OPT_PROMOTE_THRESHOLD`) prefetch up to `spec_limit` with no
    ///   cold source-size gate (still bounded globally by `max_total_speculative(spec_limit)`).
    /// - Cold runs (`pgo_weights` absent or empty) use a strictly bounded 2-hop wavefront
    ///   ([`COLD_SPEC_MAX_DEPTH`] = 2, Rule 18):
    ///   - Depth 0 (`Demand` or confirmed-executed root) -> depth 1: fanout up to
    ///     [`cold_spec_limit`]`(spec_limit)` (e.g. 17 on an 18-core Mac, 4 at `spec_limit == 32`),
    ///     size-gated at [`COLD_SPEC_MAX_TEXT_BYTES`] (32 KiB).
    ///   - Depth 1 (`Speculative` completion) -> depth 2: fanout up to [`COLD_PREFETCH_FANOUT`]
    ///     (4), size-gated at [`COLD_DEPTH2_MAX_TEXT_BYTES`] (4 KiB), only while
    ///     `in_flight_speculative < cold_spec_limit(spec_limit)`.
    ///   - Depth >= [`COLD_SPEC_MAX_DEPTH`] (or depth >= 1 on PGO-weighted runs): ONLY hot
    ///     PGO-weighted callees (`weight >= PGO_OPT_PROMOTE_THRESHOLD`) — zero unbounded BFS
    ///     snowball.
    #[expect(clippy::too_many_arguments, reason = "bounded cold/PGO callee prefetch takes row, depth, weights, limit, shared alloc, and two sinks")]
    fn prefetch_direct_callees(
        &mut self,
        row: usize,
        parent_depth: u8,
        pgo_weights: Option<&dyn PgoWeights>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_callees: &mut AVec<'_, (PooledJob, u64)>,
        out_cached_ready: &mut AVec<'_, [u8; 32]>,
    ) {
        let cold_run = pgo_weights.is_none_or(PgoWeights::is_empty);
        let only_hot_weighted = parent_depth >= COLD_SPEC_MAX_DEPTH || (parent_depth > 0 && !cold_run);
        if only_hot_weighted && cold_run {
            return;
        }
        let cold_limit = cold_spec_limit(spec_limit);
        let active_cap = if cold_run { cold_limit } else { spec_limit };
        if self.codes != Codes::Pooled
            || spec_limit == 0
            || active_cap == 0
            || self.in_flight_speculative_count() >= active_cap
            || self.speculative_begun >= self.max_total_speculative(spec_limit)
        {
            return;
        }
        let hot_threshold = crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD;
        let cold_fanout = if parent_depth == 0 { cold_limit } else { COLD_PREFETCH_FANOUT };
        let cold_max_bytes = if parent_depth == 0 { COLD_SPEC_MAX_TEXT_BYTES } else { COLD_DEPTH2_MAX_TEXT_BYTES };
        let next_depth = parent_depth.saturating_add(1);

        let mut expand_queue = with alloc = self.alloc { CapScratch::new() };
        with alloc = self.alloc {
            expand_queue.push(row);
        }
        let mut eq_idx = 0usize;
        let mut cached_steps = 0usize;
        let mut cold_begun = 0usize;
        let mut callees = with alloc = self.alloc { CapScratch::new() };

        while eq_idx < expand_queue.len() {
            if out_callees.len() >= spec_limit
                || self.in_flight_speculative_count() >= active_cap
                || self.speculative_begun >= self.max_total_speculative(spec_limit)
            {
                break;
            }
            let cur_row = expand_queue[eq_idx];
            eq_idx += 1;
            callees.clear();
            if let Some(started) = self.started.as_ref() {
                for &callee in started.walk.declared(cur_row) {
                    let Ok(idx) = usize::try_from(callee) else { continue };
                    if started.walk.kind(idx) == RowKind::Instance && started.walk.how(idx) == How::Waiting {
                        let sym = started.walk.symbol(idx).0;
                        let weight = pgo_weights.map_or(0, |m| m.weight(&sym));
                        if only_hot_weighted && weight < hot_threshold {
                            continue;
                        }
                        let tabled = started.walk.tabled(idx);
                        with alloc = self.alloc {
                            callees.push((idx, sym, tabled, weight));
                        }
                    }
                }
            }
            if callees.is_empty() {
                continue;
            }
            callees.sort_by(|a, b| b.3.cmp(&a.3));
            for &(callee, sym, tabled, weight) in callees.as_slice() {
                if out_callees.len() >= spec_limit
                    || self.speculative_begun >= self.max_total_speculative(spec_limit)
                {
                    break;
                }
                if weight >= hot_threshold {
                    if self.in_flight_speculative_count() >= spec_limit {
                        break;
                    }
                    match self.try_begin_speculative(callee, next_depth, spec_limit, spec_limit, shared) {
                        SpeculativeBegin::Begun(job) => {
                            out_callees.push((job, weight));
                        }
                        SpeculativeBegin::CachedReady => {
                            out_cached_ready.push(sym);
                            if cached_steps < MAX_CACHED_PASSTHROUGH_STEPS {
                                cached_steps += 1;
                                with alloc = self.alloc {
                                    expand_queue.push(callee);
                                }
                            }
                        }
                        SpeculativeBegin::Skipped => {}
                    }
                } else {
                    if cold_begun >= cold_fanout || self.in_flight_speculative_count() >= cold_limit {
                        break;
                    }
                    if self.front.item_text_bytes(tabled).is_some_and(|len| len > cold_max_bytes) {
                        continue;
                    }
                    match self.try_begin_speculative(callee, next_depth, spec_limit, cold_limit, shared) {
                        SpeculativeBegin::Begun(job) => {
                            cold_begun += 1;
                            out_callees.push((job, weight));
                        }
                        SpeculativeBegin::CachedReady => {
                            out_cached_ready.push(sym);
                            if cached_steps < MAX_CACHED_PASSTHROUGH_STEPS {
                                cached_steps += 1;
                                with alloc = self.alloc {
                                    expand_queue.push(callee);
                                }
                            }
                        }
                        SpeculativeBegin::Skipped => {}
                    }
                }
            }
        }
    }

    /// PGO-guided startup frontier warm-up under [`Codes::Pooled`] for BOTH `Held::Other`
    /// (`prior_symbols = Some(_)`) and cold runs with a persisted `BPG1` profile
    /// (`prior_symbols = None`):
    /// - Steps already-verified `placed` rows directly from their `CodeKey` (Rule 74);
    /// - Runs a bounded best-first BFS (`MAX_WARMUP_FRONTIER_STEPS`, Rule 18) over `How::Waiting`
    ///   `RowKind::Instance` rows ranked via `blaze_run::pgo_warmup::plan_pgo_warmup` (descending
    ///   PGO weight, then unweighted `prior_symbols`):
    ///   - On `HomeCodeStore` hit, stages the row in `self.ahead`, appends `(symbol, weight)` onto
    ///     `out_cached_ready` for immediate unsolicited wire publication, and expands newly exposed
    ///     callees within budget;
    ///   - On cache miss, begins a speculative `PooledJob` and appends `(job, weight)` onto
    ///     `out_jobs` up to `spec_limit` for `JitScheduler`.
    #[expect(
        clippy::too_many_arguments,
        reason = "startup PGO frontier warm-up takes prior list, placed groups, PGO map, limit, shared alloc, and two outputs"
    )]
    pub(crate) fn prewarm_pgo_frontier(
        &mut self,
        prior_symbols: Option<start_list::Symbols<'_>>,
        placed: &[TodayGroup<'_>],
        pgo_weights: Option<&dyn PgoWeights>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_jobs: &mut AVec<'_, (PooledJob, u64)>,
        out_cached_ready: &mut AVec<'_, ([u8; 32], u64)>,
    ) -> usize {
        if self.codes != Codes::Pooled
            || spec_limit == 0
            || self.in_flight_speculative_count() >= spec_limit
            || self.speculative_begun >= self.max_total_speculative(spec_limit)
        {
            return 0;
        }
        if prior_symbols.is_none() && pgo_weights.is_none_or(PgoWeights::is_empty) {
            return 0;
        }
        if let Err(why) = ensure(&mut self.started, &mut self.front, self.alloc) {
            bstd::error::ignored(why, Ignore::SpeculativePrewarm);
            return 0;
        }
        let alloc = self.alloc;
        let mut placed_set: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> = Set::new(SetOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(placed.len().saturating_add(self.placed.len())),
        });
        for g in placed {
            placed_set.insert(g.code().symbol.0);
        }
        for p in self.placed.iter() {
            placed_set.insert(p.0);
        }

        let mut planned_weights: ByHash<[u8; 32], u64, Alloc<'_>> = ByHash::new_in(alloc);
        if let Some(weights) = pgo_weights {
            let mut raw = with alloc = alloc { CapScratch::new() };
            weights.for_each(&mut |sym, weight| {
                with alloc = alloc {
                    raw.push((sym, weight));
                }
            });
            let budget = blaze_run::pgo_warmup::WarmupBudget {
                max_jobs: MAX_WARMUP_FRONTIER_STEPS,
                max_frontier_steps: MAX_WARMUP_FRONTIER_STEPS,
                min_weight: crate::pgo_store::PGO_WARMUP_MIN_WEIGHT,
                opt_threshold: crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD,
            };
            let planned = blaze_run::pgo_warmup::plan_pgo_warmup(
                raw.as_slice(),
                &|sym| placed_set.contains(sym),
                budget,
                alloc,
            );
            for cand in planned {
                planned_weights.insert(cand.symbol, cand.weight);
            }
        }

        let mut prior_set: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None });
        if let Some(symbols) = prior_symbols {
            for sym in symbols.iter() {
                if !placed_set.contains(&sym.0) {
                    prior_set.insert(sym.0);
                }
            }
        }

        // 1. Step any placed roots already in the walk directly from their verified `CodeKey`
        // (Rule 74 `verify-once`, zero `verify_instance`) so their direct callees become visible.
        let mut steps = 0usize;
        let mut placed_at = 0usize;
        while let Some(started) = self.started.as_mut()
            && placed_at < started.walk.len()
            && steps < MAX_WARMUP_FRONTIER_STEPS
        {
            if started.walk.how(placed_at) == How::Waiting
                && let Some(cleared) = Cleared::placed(&started.walk, self.placed.as_slice(), placed_at)
            {
                let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                    placed_at += 1;
                    continue;
                };
                steps += 1;
                if let Err(why) = started.walk.step_placed::<RunError>(
                    r,
                    placed_key,
                    &*self.store,
                    self.front.form(),
                    MOST_WALKED,
                    &mut started.scratch,
                ) {
                    bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                }
            }
            placed_at += 1;
        }

        let eligible_weight = |sym: [u8; 32]| -> Option<u64> {
            if placed_set.contains(&sym) {
                return None;
            }
            if let Some(&weight) = planned_weights.get(&sym) {
                return Some(weight);
            }
            if prior_set.contains(&sym) {
                return Some(0);
            }
            None
        };

        // 2. Seed initial frontier from all visible waiting Instance rows in `pgo_weights` or `prior_symbols`.
        let mut seen_rows: ByHash<usize, (), Alloc<'_>> = ByHash::new_in(alloc);
        let mut frontier = with alloc = alloc { CapScratch::new() };
        if let Some(started) = self.started.as_ref() {
            for row in 0..started.walk.len() {
                if started.walk.how(row) == How::Waiting && started.walk.kind(row) == RowKind::Instance {
                    let sym = started.walk.symbol(row).0;
                    if let Some(weight) = eligible_weight(sym)
                        && seen_rows.insert(row, ()).is_none()
                    {
                        with alloc = alloc {
                            frontier.push((row, sym, weight));
                        }
                    }
                }
            }
        }

        // 3. Bounded best-first BFS expansion (`steps < MAX_WARMUP_FRONTIER_STEPS`, Rule 18).
        let initial_out_jobs = out_jobs.len();
        while !frontier.is_empty()
            && steps < MAX_WARMUP_FRONTIER_STEPS
            && self.in_flight_speculative_count() < spec_limit
            && out_jobs.len() < spec_limit
        {
            let mut best_idx = 0usize;
            for i in 1..frontier.len() {
                let a = frontier[i];
                let b = frontier[best_idx];
                if a.2 > b.2 || (a.2 == b.2 && (a.1 < b.1 || (a.1 == b.1 && a.0 < b.0))) {
                    best_idx = i;
                }
            }
            let (row, sym, weight) = frontier.remove_swap(best_idx);
            steps += 1;
            match self.try_begin_speculative(row, 1, spec_limit, spec_limit, shared) {
                SpeculativeBegin::CachedReady => {
                    out_cached_ready.push((sym, weight));
                    let mut expand_queue = with alloc = alloc { CapScratch::new() };
                    with alloc = alloc {
                        expand_queue.push(row);
                    }
                    let mut eq_idx = 0usize;
                    while eq_idx < expand_queue.len() && steps < MAX_WARMUP_FRONTIER_STEPS {
                        let parent_row = expand_queue[eq_idx];
                        eq_idx += 1;
                        let mut newly_exposed = with alloc = alloc { CapScratch::new() };
                        if let Some(started) = self.started.as_ref() {
                            for &callee in started.walk.declared(parent_row) {
                                if let Ok(cidx) = usize::try_from(callee) {
                                    with alloc = alloc {
                                        newly_exposed.push(cidx);
                                    }
                                }
                            }
                        }
                        for &cidx in newly_exposed.iter() {
                            if steps >= MAX_WARMUP_FRONTIER_STEPS {
                                break;
                            }
                            let Some(started) = self.started.as_mut() else {
                                break;
                            };
                            if started.walk.kind(cidx) != RowKind::Instance || started.walk.how(cidx) != How::Waiting {
                                continue;
                            }
                            if let Some(cleared) = Cleared::placed(&started.walk, self.placed.as_slice(), cidx) {
                                let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                                    continue;
                                };
                                steps += 1;
                                if let Err(why) = started.walk.step_placed::<RunError>(
                                    r,
                                    placed_key,
                                    &*self.store,
                                    self.front.form(),
                                    MOST_WALKED,
                                    &mut started.scratch,
                                ) {
                                    bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                                } else {
                                    with alloc = alloc {
                                        expand_queue.push(r);
                                    }
                                }
                                continue;
                            }
                            let csym = started.walk.symbol(cidx).0;
                            if let Some(cweight) = eligible_weight(csym)
                                && seen_rows.insert(cidx, ()).is_none()
                            {
                                with alloc = alloc {
                                    frontier.push((cidx, csym, cweight));
                                }
                            }
                        }
                    }
                }
                SpeculativeBegin::Begun(job) => {
                    out_jobs.push((job, weight));
                }
                SpeculativeBegin::Skipped => {}
            }
        }
        out_jobs.len().saturating_sub(initial_out_jobs)
    }

    /// Finishes an in-flight pooled row (`symbol`) whose code `entry` was built by a Tier-0 worker.
    /// Stores the result in `self.ahead` (and puts it into `self.store` under its key), persists
    /// an optional side-car `BLZLIR02` payload into CAS, appends newly discovered uncached direct
    /// callees (PGO-weighted or bounded cold depth-2 wavefront) onto `out_callees`, and appends
    /// `HomeCodeStore`-hit callees onto `out_cached_ready` for immediate unsolicited publication.
    /// For `Speculative` rows, walk errors are held per-symbol in `self.held_errors`; for `Demand`
    /// rows, walk errors are returned directly.
    #[expect(clippy::too_many_arguments, reason = "finishes one pooled compile with optional LIR, PGO map, limit, shared alloc, and two callee sinks")]
    pub(crate) fn finish_pooled_symbol(
        &mut self,
        symbol: [u8; 32],
        entry: &[u8],
        lir: Option<&[u8]>,
        pgo_weights: Option<&dyn PgoWeights>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_callees: &mut AVec<'_, (PooledJob, u64)>,
        out_cached_ready: &mut AVec<'_, [u8; 32]>,
    ) -> Result<bool, ParentError> {
        let Some(pos) = self.in_flight.iter().position(|f| f.symbol == symbol) else {
            return Ok(false);
        };
        let InFlight { pending, symbol, kind, spec_depth, .. } = self.in_flight.remove_swap(pos);
        if self.last_asked == Some(symbol) {
            self.last_asked = None;
        }
        let started = self.started.as_mut().ok_or_else(|| ParentError::NothingAsked)?;
        let heavy = started.heavy.as_mut().ok_or_else(|| ParentError::NothingAsked)?;
        let row = pending.row();
        let tabled = started.walk.tabled(row);
        let one = match started.walk.finish::<RunError>(
            pending,
            entry,
            &heavy.ids,
            &mut *self.store,
            self.front.form(),
            MOST_WALKED,
            &mut started.scratch,
        ) {
            Ok(one) => one,
            Err(why) => {
                let err = ParentError::Walk { symbol, why };
                match kind {
                    FlightKind::Demand => return Err(err),
                    FlightKind::Speculative => {
                        self.held_errors.push((symbol, err));
                        return Ok(true);
                    }
                }
            }
        };
        let stepped = match one.stepped {
            body_ids::Stepped::Found(key) => Stepped::Found(key),
            body_ids::Stepped::Made(key) => {
                self.front.record_made(
                    &mut heavy.maker,
                    &heavy.ids,
                    CodeSymbol(symbol),
                    tabled,
                    started.walk.name(row),
                    entry,
                    key,
                    &self.builder,
                );
                if let Some(lir_bytes) = lir {
                    self.front.persist_captured_lir(&heavy.ids, CodeSymbol(symbol), tabled, key, lir_bytes);
                }
                Stepped::Made(Made::Put(key))
            }
            body_ids::Stepped::Unkeyed(unkeyed) => Stepped::Made(Made::Unkeyed(unkeyed)),
        };
        if kind == FlightKind::Demand {
            say_how(&self.cx.span(FIRST_CALL_SPAN), &self.front, stepped);
        }
        let kept = match stepped {
            Stepped::Found(key) => Ahead::Found { row: WalkRow(row), key },
            Stepped::Made(made) => {
                let mut kept: AVec<'_, u8> = Vec::new_in(self.alloc);
                kept.extend_from_slice(entry);
                Ahead::Made { row: WalkRow(row), made, entry: kept }
            }
        };
        self.ahead.push(kept);
        let parent_depth = if kind == FlightKind::Demand { 0 } else { spec_depth };
        self.prefetch_direct_callees(
            row,
            parent_depth,
            pgo_weights,
            spec_limit,
            shared,
            out_callees,
            out_cached_ready,
        );
        Ok(true)
    }

    /// Records a Tier-0 worker refusal for an in-flight row (`symbol`), returning the row to
    /// `How::Waiting` via `walk.abandon`.
    /// - For a `Demand` row (trapped or upgraded), returns `Ok(Some(ParentError::CodeRefused))`.
    /// - For a `Speculative` row, holds the refusal in `self.held_errors` until/unless the child
    ///   actually calls `symbol`, and returns `Ok(None)`.
    pub(crate) fn fail_pooled_demand(&mut self, symbol: [u8; 32], why: CodeRefusal) -> Result<Option<ParentError>, ParentError> {
        let Some(pos) = self.in_flight.iter().position(|f| f.symbol == symbol) else {
            return Ok(None);
        };
        let InFlight { pending, symbol, kind, .. } = self.in_flight.remove_swap(pos);
        if self.last_asked == Some(symbol) {
            self.last_asked = None;
        }
        if let Some(started) = self.started.as_mut() {
            started.walk.abandon::<RunError>(pending).map_err(|err| ParentError::Walk { symbol, why: err })?;
        }
        let refusal = ParentError::CodeRefused { symbol, why };
        match kind {
            FlightKind::Demand => Ok(Some(refusal)),
            FlightKind::Speculative => {
                self.held_errors.push((symbol, refusal));
                Ok(None)
            }
        }
    }

    /// Abandons one in-flight pooled row (`symbol`) back to `How::Waiting` without recording an
    /// error (used when `JitScheduler` evicts or abandons a queued compile).
    pub(crate) fn abandon_pooled_symbol(&mut self, symbol: [u8; 32]) -> Result<bool, ParentError> {
        let Some(pos) = self.in_flight.iter().position(|f| f.symbol == symbol) else {
            return Ok(false);
        };
        let InFlight { pending, symbol, .. } = self.in_flight.remove_swap(pos);
        if self.last_asked == Some(symbol) {
            self.last_asked = None;
        }
        if let Some(started) = self.started.as_mut() {
            started.walk.abandon::<RunError>(pending).map_err(|why| ParentError::Walk { symbol, why })?;
        }
        Ok(true)
    }

    /// Abandons all currently in-flight pooled rows so the walk holds no dangling `Making` row.
    pub(crate) fn withdraw_all_in_flight(&mut self) -> Result<(), ParentError> {
        self.last_asked = None;
        while let Some(InFlight { pending, symbol, .. }) = self.in_flight.pop() {
            if let Some(started) = self.started.as_mut() {
                started.walk.abandon::<RunError>(pending).map_err(|why| ParentError::Walk { symbol, why })?;
            }
        }
        Ok(())
    }

    /// The code the waiting row asked for came (`test_drive.rs` single-ask path): `entry`, made by
    /// a worker ([`body_ids::Order::make`]). The walk finishes the row (puts the entry under its
    /// key, reaches what it declares), and the row is kept to be served when its need is asked
    /// again, as a row stepped ahead is.
    pub(crate) fn made(&mut self, entry: &[u8]) -> Result<(), ParentError> {
        let sym = self.last_asked.take().ok_or_else(|| ParentError::NothingAsked)?;
        let pos = self.in_flight.iter().position(|f| f.symbol == sym).ok_or_else(|| ParentError::NothingAsked)?;
        let InFlight { pending, symbol, .. } = self.in_flight.remove_swap(pos);
        let started = self.started.as_mut().ok_or_else(|| ParentError::NothingAsked)?;
        let heavy = started.heavy.as_mut().ok_or_else(|| ParentError::NothingAsked)?;
        let row = pending.row();
        let one = started
            .walk
            .finish::<RunError>(pending, entry, &heavy.ids, &mut *self.store, self.front.form(), MOST_WALKED, &mut started.scratch)
            .map_err(|why| ParentError::Walk { symbol, why })?;
        let stepped = match one.stepped {
            body_ids::Stepped::Found(key) => Stepped::Found(key),
            body_ids::Stepped::Made(key) => {
                self.front.record_made(
                    &mut heavy.maker,
                    &heavy.ids,
                    CodeSymbol(symbol),
                    started.walk.tabled(row),
                    started.walk.name(row),
                    entry,
                    key,
                    &self.builder,
                );
                Stepped::Made(Made::Put(key))
            }
            body_ids::Stepped::Unkeyed(unkeyed) => Stepped::Made(Made::Unkeyed(unkeyed)),
        };
        say_how(&self.cx.span(FIRST_CALL_SPAN), &self.front, stepped);
        let kept = match stepped {
            Stepped::Found(key) => Ahead::Found { row: WalkRow(row), key },
            Stepped::Made(made) => {
                let mut kept: AVec<'_, u8> = Vec::new_in(self.alloc);
                kept.extend_from_slice(entry);
                Ahead::Made { row: WalkRow(row), made, entry: kept }
            }
        };
        self.ahead.push(kept);
        Ok(())
    }

    /// The code the waiting row asked for was refused (`why`, the worker's): the row is given
    /// back, waiting again, and the refusal is the parent's error naming its symbol, as the
    /// serial step's would be.
    pub(crate) fn refused(&mut self, why: CodeRefusal) -> ParentError {
        let Some(symbol) = self.last_asked else { return ParentError::NothingAsked };
        match self.withdraw() {
            Ok(()) => ParentError::CodeRefused { symbol, why },
            Err(lost) => lost,
        }
    }

    /// The waiting row's code will not come (its ask was late, or refused to another child):
    /// the row is given back, waiting again, so the walk holds no row begun.
    pub(crate) fn withdraw(&mut self) -> Result<(), ParentError> {
        let sym = self.last_asked.take().ok_or_else(|| ParentError::NothingAsked)?;
        let pos = self.in_flight.iter().position(|f| f.symbol == sym).ok_or_else(|| ParentError::NothingAsked)?;
        let InFlight { pending, symbol, .. } = self.in_flight.remove_swap(pos);
        let started = self.started.as_mut().ok_or_else(|| ParentError::NothingAsked)?;
        started.walk.abandon::<RunError>(pending).map_err(|why| ParentError::Walk { symbol, why })
    }

    /// The roots this parent's walk started from, once it started: what a worker's maker is
    /// made of (D194: the same maker the serial step would use, `Front::maker`).
    pub(crate) fn start(&self) -> Option<&F::Start> {
        self.started.as_ref().map(|started| &started.start)
    }

    /// The start's head from the roots (made now if they are not yet).
    pub(crate) fn head(&mut self) -> Result<StartHead, ParentError> {
        if self.started.is_none() && self.built == Built::No {
            self.built = Built::Head;
        }
        Ok(ensure(&mut self.started, &mut self.front, self.alloc)?.start.head())
    }

    /// Whether, and for what, the front end was built.
    pub(crate) fn built(&self) -> Built {
        self.built
    }

    /// Whether nothing of the front end has been made: no roots, no walk, no body ids, no maker.
    pub(crate) fn is_cold(&self) -> bool {
        self.started.is_none()
    }

    /// Whether the body ids and the maker have been made.
    pub(crate) fn is_heavy(&self) -> bool {
        self.started.as_ref().is_some_and(|started| started.heavy.is_some())
    }

    pub(crate) fn tally(&self) -> Tally {
        let mut t = self.tally;
        if let Some(heavy) = self.started.as_ref().and_then(|s| s.heavy.as_ref()) {
            let (make_ns, verify_ns) = self.front.maker_timings(&heavy.maker);
            t.make_ns = t.make_ns.saturating_add(make_ns);
            t.verify_ns = t.verify_ns.saturating_add(verify_ns);
        }
        t
    }

    /// Returns the `Send + Sync` [`PrefetchContext`] for spawning parallel Tier-0 / Tier-1 workers
    /// when the front end is already started (`!self.is_cold()`). Never triggers front-end loading
    /// on a 100% warm `Held::Today` boot-image hit (`self.is_cold() == true`).
    pub(crate) fn prefetch_context<'h>(&mut self) -> Option<PrefetchContext<'h>>
    where
        F: Front<Maker = VerifiedRunMaker<'h>>,
    {
        let started = self.started.as_mut()?;
        let heavy = match heavy(&mut self.front, &mut started.heavy, &started.start) {
            Ok(heavy) => heavy,
            Err(why) => {
                bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                return None;
            }
        };
        heavy.maker.prefetch_context()
    }

    /// Ensures the front end (`started` + `heavy`) is initialized and returns the `Send + Sync`
    /// [`PrefetchContext`] for lazily spawning parallel Tier-0 / Tier-1 workers on the first
    /// cache miss or `LowerAndOptimize` tier-up during an initially warm `Held::Today` run.
    pub(crate) fn ensure_pooled_context<'h>(&mut self) -> Result<Option<PrefetchContext<'h>>, ParentError>
    where
        F: Front<Maker = VerifiedRunMaker<'h>>,
    {
        let started = ensure(&mut self.started, &mut self.front, self.alloc)?;
        let heavy = heavy(&mut self.front, &mut started.heavy, &started.start)?;
        Ok(heavy.maker.prefetch_context())
    }

    /// The record walk's counts (its names' sizes among them), once it started.
    pub(crate) fn walk_counts(&self) -> Option<body_ids::Counts> {
        self.started.as_ref().map(|started| started.walk.counts())
    }

    pub(crate) fn lowering_counts<'h>(&self) -> LoweringCounts
    where
        F: Front<Maker = VerifiedRunMaker<'h>>,
    {
        self.started.as_ref().and_then(|s| s.heavy.as_ref()).map_or_else(LoweringCounts::default, |heavy| heavy.maker.lowering_counts())
    }

    /// Measured Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast-path telemetry for this run.
    #[allow(dead_code, reason = "telemetry accessor for Pillar #1 BZIR01 cutover stats")]
    pub(crate) fn unified_stats<'h>(&self) -> UnifiedFastPathStats
    where
        F: Front<Maker = VerifiedRunMaker<'h>>,
    {
        self.started
            .as_ref()
            .and_then(|s| s.heavy.as_ref())
            .map_or_else(UnifiedFastPathStats::default, |heavy| heavy.maker.unified_stats())
    }

    pub(crate) fn verified_closed_contents<'v>(&self, alloc: Alloc<'v>) -> crate::test_cache::VerifiedClosedContents<'v> {
        self.front.verified_closed_contents(alloc)
    }

    pub(crate) fn take_verified(&mut self) -> Option<crate::test_cache::VerifiedCache> {
        let maker = self.started.as_mut().and_then(|s| s.heavy.as_mut()).map(|h| &mut h.maker);
        self.front.take_verified(maker)
    }

    /// The bytes of code record `record` into `into`, from where the folder keeps them (a crash
    /// report reads the record the pc is in, run_fault.rs). Checks opt records served directly
    /// from CAS on first `Need` before falling back to the folder's `-O0` entries.
    pub(crate) fn read_record(&self, record: &RecordId, into: &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError> {
        if self.front.read_opt_record(record, into) {
            return Ok(());
        }
        self.folder.read(record, &self.front, &*self.store, into)
    }

    /// Walks the program's roots and already-placed closed groups on `Held::Other`, then checks
    /// every remaining `start_list` symbol via `walk.begin`:
    /// - CAS hits (`Begun::Stepped(Found(under))`) are unchanged workspace functions whose entries
    ///   are collected as [`OwnedGroup`]s (with their `Runnable` gate proof) to overlay directly
    ///   into the `BZBI01` boot image slab;
    /// - CAS misses (`Begun::Make(pending)`) are edited/new functions whose `pending` row is
    ///   abandoned immediately so they stay stubbed in `BZBI01` and compile lazily on demand.
    ///
    /// Every stepped row is also queued in `self.ahead` so if `BZBI01` construction is skipped,
    /// `Lazy::publication` serves those rows without double-stepping.
    pub(crate) fn collect_unchanged_workspace_groups<'g>(
        &mut self,
        symbols: &[Symbol],
        already_placed: &[([u8; 32], Runnable, CodeKey)],
        available_statics_in: &[[u8; 32]],
        alloc: Alloc<'g>,
    ) -> Result<AVec<'g, (OwnedGroup<'g>, Runnable)>, ParentError> {
        let mut out: AVec<'g, (OwnedGroup<'g>, Runnable)> = Vec::new_in(alloc);
        if symbols.is_empty() {
            return Ok(out);
        }
        let Lazy { front, folder, store, builder, alloc: lazy_alloc, started, ahead, .. } = self;
        let started = ensure(started, front, *lazy_alloc)?;
        let personality = started.start.head().personality;
        let builder = *builder;

        let mut placed_set: Set<[u8; 32], BuildKeyHasher, Alloc<'g>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(already_placed.len()) });
        let mut placed_sorted: AVec<'g, ([u8; 32], Runnable, CodeKey)> = Vec::with_capacity_in(already_placed.len(), alloc);
        for &(sym, proof, key) in already_placed {
            placed_set.insert(sym);
            placed_sorted.push((sym, proof, key));
        }
        placed_sorted.sort_unstable_by_key(|p| p.0);

        let mut avail_statics: Set<[u8; 32], BuildKeyHasher, Alloc<'g>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(available_statics_in.len().saturating_add(16)) });
        avail_statics.insert(blaze_ladder::symbols::tls_desc_symbol().0);
        for &st in available_statics_in {
            avail_statics.insert(st);
        }

        // 1. Step any already-placed closed rows reachable from the roots directly from their
        // verified `CodeKey` (Rule 74 `verify-once`, zero `verify_instance`) so their callees
        // (including unchanged workspace functions in `symbols`) become visible in `started.walk`.
        {
            let mut at = 0usize;
            while at < started.walk.len() {
                if started.walk.how(at) == How::Waiting
                    && let Some(cleared) = Cleared::placed(&started.walk, placed_sorted.as_slice(), at)
                {
                    let (WalkRow(row), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                        at += 1;
                        continue;
                    };
                    let _ = started.walk.step_placed::<RunError>(
                        row,
                        placed_key,
                        &**store,
                        front.form(),
                        MOST_WALKED,
                        &mut started.scratch,
                    );
                }
                at += 1;
            }
        }

        // 2. Bounded multi-pass scan over `symbols`: unchanged workspace callers stepped in pass k
        // reveal unchanged workspace callees in pass k + 1. Edited functions miss CAS and stay stubbed.
        const OVERLAY_PASSES_MOST: usize = 8;
        let mut collected: Set<[u8; 32], BuildKeyHasher, Alloc<'g>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(symbols.len()) });
        for _ in 0..OVERLAY_PASSES_MOST {
            let mut progressed = false;
            for &sym in symbols {
                if placed_set.contains(&sym.0) || collected.contains(&sym.0) {
                    continue;
                }
                let Some(row) = started.walk.row_of(&CodeSymbol(sym.0)) else {
                    continue;
                };
                if started.walk.how(row) != How::Waiting || started.walk.kind(row) != RowKind::Instance {
                    continue;
                }
                let heavy_ref = heavy(front, &mut started.heavy, &started.start)?;
                let cleared = match Cleared::gated(&started.walk, &heavy_ref.ids, row) {
                    Ok(cleared) => cleared,
                    Err(why) => {
                        // Never fail speculatively before the child calls `sym`.
                        bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                        continue;
                    }
                };
                let (WalkRow(row), proof) = cleared.into_parts();
                let tabled = started.walk.tabled(row);
                let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
                front.set_local_enclosers(&mut heavy_ref.maker, enclosers);
                let under = match started.walk.begin(
                    row,
                    &heavy_ref.ids,
                    &mut **store,
                    &builder,
                    &builder.producer,
                    &mut heavy_ref.maker,
                    front.form(),
                    MOST_WALKED,
                    &mut started.scratch,
                ) {
                    Ok(body_ids::Begun::Stepped(one)) => match one.stepped {
                        body_ids::Stepped::Found(under) => {
                            ahead.push(Ahead::Found { row: WalkRow(row), key: under });
                            under
                        }
                        body_ids::Stepped::Made(key) => {
                            front.record_made(&mut heavy_ref.maker, &heavy_ref.ids, CodeSymbol(sym.0), tabled, started.walk.name(row), started.scratch.made(), key, &builder);
                            ahead.push(ahead_of_step(row, Stepped::Made(Made::Put(key)), &started.scratch, *lazy_alloc));
                            continue;
                        }
                        body_ids::Stepped::Unkeyed(u) => {
                            ahead.push(ahead_of_step(row, Stepped::Made(Made::Unkeyed(u)), &started.scratch, *lazy_alloc));
                            continue;
                        }
                    },
                    Ok(body_ids::Begun::Make(pending)) => {
                        let _ = started.walk.abandon::<RunError>(pending);
                        continue;
                    }
                    Err(_) => continue,
                };
                progressed = true;

                // Copy entry bytes into `alloc` so `prepare_publication` and static resolution can
                // borrow `front` / `store` freely.
                let Ok(Some(entry_ref)) = store.get(under) else {
                    continue;
                };
                let entry_owned = Vec::from_slice_in(entry_ref, alloc);
                let Ok(record) = front.record_of(entry_owned.as_slice()) else {
                    continue;
                };
                let mut values: AVec<'g, u8> = Vec::new_in(alloc);
                if let Err(why) = prepare_publication(front, personality, Some(tabled), sym.0, record, &mut values) {
                    bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                    continue;
                }
                let mut named: AVec<'g, Symbol> = Vec::new_in(alloc);
                if front.statics_named(entry_owned.as_slice(), &mut named).is_err() {
                    continue;
                }
                let mut data: AVec<'g, Datum> = Vec::new_in(alloc);
                let mut vtable_ok = true;
                let mut new_statics: AVec<'g, [u8; 32]> = Vec::new_in(alloc);
                if let Err(why) = front.each_vtable(sym.0, entry_owned.as_slice(), &mut |vtable, vbytes| {
                    if !avail_statics.contains(&vtable.0) {
                        let vrec = RecordId(blaze_blake3::hash(vbytes));
                        match folder.kept(vrec, Kept::Vtable { under }, &mut **store) {
                            Ok(()) => {
                                data.push(Datum { symbol: vtable, record: vrec });
                                new_statics.push(vtable.0);
                            }
                            Err(why) => {
                                bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                                vtable_ok = false;
                            }
                        }
                    }
                    Ok(())
                }) {
                    bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                    vtable_ok = false;
                }
                if !vtable_ok {
                    continue;
                }
                // Resolve any newly reached static/thread-local dependencies from CAS (never making).
                let mut static_work: AVec<'g, usize> = Vec::new_in(alloc);
                for &d in started.walk.declared(row) {
                    let Ok(idx) = usize::try_from(d) else { continue };
                    if matches!(started.walk.kind(idx), RowKind::Static | RowKind::ThreadLocal)
                        && !avail_statics.contains(&started.walk.symbol(idx).0)
                    {
                        static_work.push(idx);
                    }
                }
                let mut statics_ok = true;
                let mut next = 0usize;
                while next < static_work.len() {
                    let sat = static_work[next];
                    next += 1;
                    let ssym = started.walk.symbol(sat).0;
                    if avail_statics.contains(&ssym) || new_statics.contains(&ssym) {
                        continue;
                    }
                    if started.walk.how(sat) != How::Waiting {
                        statics_ok = false;
                        break;
                    }
                    let heavy_ref = heavy(front, &mut started.heavy, &started.start)?;
                    let scleared = match Cleared::gated(&started.walk, &heavy_ref.ids, sat) {
                        Ok(scleared) => scleared,
                        Err(why) => {
                            bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                            statics_ok = false;
                            break;
                        }
                    };
                    let (WalkRow(srow), _) = scleared.into_parts();
                    let sunder = match started.walk.begin(
                        srow,
                        &heavy_ref.ids,
                        &mut **store,
                        &builder,
                        &builder.producer,
                        &mut heavy_ref.maker,
                        front.form(),
                        MOST_WALKED,
                        &mut started.scratch,
                    ) {
                        Ok(body_ids::Begun::Stepped(one)) => match one.stepped {
                            body_ids::Stepped::Found(sunder) => {
                                ahead.push(Ahead::Found { row: WalkRow(srow), key: sunder });
                                sunder
                            }
                            body_ids::Stepped::Made(key) => {
                                ahead.push(ahead_of_step(srow, Stepped::Made(Made::Put(key)), &started.scratch, *lazy_alloc));
                                statics_ok = false;
                                break;
                            }
                            body_ids::Stepped::Unkeyed(u) => {
                                ahead.push(ahead_of_step(srow, Stepped::Made(Made::Unkeyed(u)), &started.scratch, *lazy_alloc));
                                statics_ok = false;
                                break;
                            }
                        },
                        Ok(body_ids::Begun::Make(pending)) => {
                            let _ = started.walk.abandon::<RunError>(pending);
                            statics_ok = false;
                            break;
                        }
                        Err(_) => {
                            statics_ok = false;
                            break;
                        }
                    };
                    let Ok(Some(sentry_ref)) = store.get(sunder) else {
                        statics_ok = false;
                        break;
                    };
                    let sentry_owned = Vec::from_slice_in(sentry_ref, alloc);
                    let Ok(sdatum) = front.record_of(sentry_owned.as_slice()) else {
                        statics_ok = false;
                        break;
                    };
                    let srec = RecordId(blaze_blake3::hash(sdatum));
                    if let Err(why) = folder.kept(srec, Kept::Static { under: sunder }, &mut **store) {
                        bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                        statics_ok = false;
                        break;
                    }
                    data.push(Datum { symbol: Symbol(ssym), record: srec });
                    new_statics.push(ssym);
                    let _ = front.statics_named(sentry_owned.as_slice(), &mut named);
                    if let Err(why) = front.each_vtable(ssym, sentry_owned.as_slice(), &mut |vtable, vbytes| {
                        if !avail_statics.contains(&vtable.0) && !new_statics.contains(&vtable.0) {
                            let vrec = RecordId(blaze_blake3::hash(vbytes));
                            match folder.kept(vrec, Kept::Vtable { under: sunder }, &mut **store) {
                                Ok(()) => {
                                    data.push(Datum { symbol: vtable, record: vrec });
                                    new_statics.push(vtable.0);
                                }
                                Err(why) => {
                                    bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                                    statics_ok = false;
                                }
                            }
                        }
                        Ok(())
                    }) {
                        bstd::error::ignored(why, Ignore::SpeculativeOverlay);
                        statics_ok = false;
                    }
                    for &d in started.walk.declared(srow) {
                        let Ok(idx) = usize::try_from(d) else { continue };
                        if matches!(started.walk.kind(idx), RowKind::Static | RowKind::ThreadLocal) {
                            static_work.push(idx);
                        }
                    }
                }
                if !statics_ok {
                    continue;
                }
                named.sort_unstable();
                named.dedup();
                let all_named_available = named
                    .iter()
                    .all(|n| avail_statics.contains(&n.0) || new_statics.contains(&n.0));
                if !all_named_available {
                    continue;
                }
                for st in &new_statics {
                    avail_statics.insert(*st);
                }
                let rec_id = RecordId(blaze_blake3::hash(record));
                collected.insert(sym.0);
                out.push((
                    OwnedGroup {
                        data,
                        named,
                        values,
                        code: Row { symbol: sym, key: under, record: rec_id },
                    },
                    proof,
                ));
            }
            if !progressed {
                break;
            }
        }
        Ok(out)
    }

    /// Marks overlaid unchanged-workspace groups as already loaded into the child via `BZBI01`,
    /// keeping `self.folder`, `self.placed`, `self.told`, `self.ahead`, and `self.tally` in sync.
    pub(crate) fn note_boot_image_overlay_loaded(&mut self, groups: &[(OwnedGroup<'_>, Runnable)]) {
        let mut rows = 0usize;
        for (group, proof) in groups {
            let code = group.code;
            self.folder.note_preloaded(code.record, Some(code.key));
            self.placed.push((code.symbol.0, *proof, code.key));
            rows += 1;
            for datum in group.data.iter() {
                self.told.insert(datum.symbol.0);
                rows += 1;
            }
        }
        self.placed.sort_unstable_by_key(|p| p.0);
        self.placed.dedup_by_key(|p| p.0);
        if let Some(started) = self.started.as_ref() {
            let placed = &self.placed;
            let told = &self.told;
            self.ahead.retain(|entry| {
                let sym = started.walk.symbol(entry.row().0).0;
                placed.binary_search_by_key(&sym, |p| p.0).is_err() && !told.contains(&sym)
            });
        }
        self.tally.reached += rows;
        self.tally.found += rows;
        self.front.watch().see(Step::Placed { rows: u32::try_from(rows).unwrap_or(u32::MAX) });
    }

    /// The walked instance for `symbol` (when it is a walked fn, not a special record) and every
    /// static row reached while serving its last publication: `(symbol, tabled_item, name, key)`.
    pub(crate) fn walked_entered(&self, symbol: &Symbol, mut emit: impl FnMut(Symbol, ItemKey, &[u8], Option<CodeKey>)) {
        let Some(started) = self.started.as_ref() else { return };
        if let Some(row) = started.walk.row_of(&CodeSymbol(symbol.0)) {
            emit(*symbol, started.walk.tabled(row), started.walk.name(row), started.walk.key(row));
        }
        for &at in &self.statics {
            emit(
                Symbol(started.walk.symbol(at).0),
                started.walk.tabled(at),
                started.walk.name(at),
                started.walk.key(at),
            );
        }
    }

    /// The observed slot's attributable generic context.
    pub(crate) fn witness_call_context(&self, symbol: [u8; 32]) -> Option<blaze_ladder::symbols::CallContextKey> {
        let started = self.started.as_ref()?;
        let row = started.walk.row_of(&CodeSymbol(symbol))?;
        blaze_ladder::symbols::witness_call_context(started.walk.name(row)).map(|(context, _)| context)
    }

    /// What names `symbol` in a crash report (run_fault.rs): the walk's row for it is the
    /// instance's tabled item, and the names records give its path. A symbol with no row this
    /// run is a special record (the C entry shim, the thread-local getter or ender) or a row
    /// placed from today's start list and never stepped.
    pub(crate) fn name_of(&mut self, symbol: [u8; 32]) -> crate::run_fault::Named {
        use crate::run_fault::Named;
        let Some(started) = self.started.as_ref() else { return Named::NoRow };
        let Some(row) = started.walk.row_of(&CodeSymbol(symbol)) else { return Named::NoRow };
        let maker = started.heavy.as_ref().map(|heavy| &heavy.maker);
        self.front.named(maker, started.walk.tabled(row), started.walk.name(row))
    }

    /// Byte `site` of item `item`'s text for a crash's words (run_fault.rs: a trap row's
    /// construct), by the front and the walk's maker; `None` when neither places it.
    pub(crate) fn site_of(&mut self, item: ItemKey, site: u32) -> Option<crate::run_fault::SiteShown> {
        let maker = self.started.as_ref()?.heavy.as_ref().map(|heavy| &heavy.maker);
        self.front.site_shown(maker, item, site)
    }

    /// Seeds the folder's pure `(CodeKey -> RecordId)` memo to skip redundant BLAKE3 hashing on
    /// CAS hits.
    pub(crate) fn seed_key_record(&mut self, key: CodeKey, record: RecordId) {
        self.folder.seed_key_record(key, record);
    }

    /// Borrows the front end and code store for building a `WarmBootImage` from this run's groups.
    pub(crate) fn image_sources(&self) -> (&F, &dyn CodeStore) {
        (&self.front, &*self.store)
    }

    /// Resolves late-bound `core::panic::Location` source-position values for an opt `CodeRecord`
    /// via `self.front.for_publication(...)` (no-op when `view.positions() == 0`).
    pub(crate) fn resolve_opt_positions(
        &mut self,
        symbol: [u8; 32],
        record: &[u8],
        values: &mut AVec<'_, u8>,
    ) -> Result<(), ParentError> {
        let _ = self.front.for_publication(symbol, record, false, values)?;
        Ok(())
    }

    /// Fast, non-blocking O(1) CAS lookup for an already-persisted `BLZLIR02` payload when
    /// `self.started` and `heavy` already exist and `sym` already has a row in the walk.
    /// NEVER calls `ensure`, `heavy`, `step`, or `build_blzlir` (strictly sub-millisecond).
    pub(crate) fn fetch_cached_blzlir<'m, StoreD: blaze_core::Driver>(
        &self,
        sym: [u8; 32],
        base_key: [u8; 32],
        producer: blaze_ladder::run::make_one::export_lto::LtoProducerId,
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        lent: &'m blaze_cas::plain::Lent<StoreD, crate::store::plain_place::StoreAlloc>,
    ) -> Option<(&'m [u8], blaze_cas::Key)> {
        let code = CodeSymbol(sym);
        let started = self.started.as_ref()?;
        let row = started.walk.row_of(&code)?;
        if started.walk.kind(row) != RowKind::Instance {
            return None;
        }
        let tabled = started.walk.tabled(row);
        let heavy = started.heavy.as_ref()?;
        let body = heavy.ids.body_check(tabled)?;
        if body.reads.is_empty() {
            return None;
        }
        let lir_key = blaze_ladder::run::make_one::export_lto::built_lir_cache_key(
            producer,
            machine,
            code,
            base_key,
            body.key.0,
            body.reads,
        );
        let cas_key = blaze_cas::Key(blaze_ids::ContentId(lir_key));
        let held_lir = match lent.get(&cas_key) {
            Ok(Some(held_lir)) => held_lir,
            Ok(None) => return None,
            Err(why) => {
                bstd::error::ignored(why, Ignore::OptTierUp);
                return None;
            }
        };
        Some((held_lir.bytes, cas_key))
    }

    /// Prepares an owned, `Send` [`BlzlirJob`] descriptor for background `TierUpJob::LowerAndOptimize`
    /// when `BLZLIR02` is not yet in CAS (never blocking the parent loop on LIR lowering).
    /// Walks placed rows via `walk.begin` CAS hits if `sym` is not yet in `walk` (abandoning any
    /// `Begun::Make` immediately so no dangling `Making` row is left). Returns `None` if `sym` is
    /// not a runnable `Instance` (e.g. a special record or unchecked item).
    pub(crate) fn begin_blzlir_job(
        &mut self,
        sym: [u8; 32],
        base_key: [u8; 32],
        producer: blaze_ladder::run::make_one::export_lto::LtoProducerId,
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        shared: blaze_own::SharedAlloc<'static>,
    ) -> Option<BlzlirJob> {
        let code = CodeSymbol(sym);
        let started = match ensure(&mut self.started, &mut self.front, self.alloc) {
            Ok(started) => started,
            Err(why) => {
                bstd::error::ignored(why, Ignore::OptTierUp);
                return None;
            }
        };
        if started.walk.row_of(&code).is_none() && self.placed.binary_search_by_key(&sym, |p| p.0).is_ok() {
            let mut at = 0usize;
            while started.walk.row_of(&code).is_none() && at < started.walk.len() {
                if started.walk.how(at) == How::Waiting
                    && let Some(cleared) = Cleared::placed(&started.walk, self.placed.as_slice(), at)
                {
                    let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                        at += 1;
                        continue;
                    };
                    let _ = started.walk.step_placed::<RunError>(
                        r,
                        placed_key,
                        &*self.store,
                        self.front.form(),
                        MOST_WALKED,
                        &mut started.scratch,
                    );
                }
                at += 1;
            }
        }
        let row = started.walk.row_of(&code)?;
        if started.walk.kind(row) != RowKind::Instance {
            return None;
        }
        let tabled = started.walk.tabled(row);
        let heavy_ref = match heavy(&mut self.front, &mut started.heavy, &started.start) {
            Ok(heavy_ref) => heavy_ref,
            Err(why) => {
                bstd::error::ignored(why, Ignore::OptTierUp);
                return None;
            }
        };
        let cleared = match Cleared::placed(&started.walk, self.placed.as_slice(), row) {
            Some(cleared) => cleared,
            None => match Cleared::gated(&started.walk, &heavy_ref.ids, row) {
                Ok(cleared) => cleared,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::OptTierUp);
                    return None;
                }
            },
        };
        let (_, proof) = cleared.into_parts();
        let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
        let lir_cas_key = heavy_ref.ids.body_check(tabled).and_then(|body| {
            (!body.reads.is_empty()).then(|| {
                blaze_ladder::run::make_one::export_lto::built_lir_cache_key(
                    producer,
                    machine,
                    code,
                    base_key,
                    body.key.0,
                    body.reads,
                )
            })
        });
        let raw_name = started.walk.name(row);
        let mut name = Vec::with_capacity_in(raw_name.len(), shared);
        name.extend_from_slice(raw_name);
        Some(BlzlirJob { symbol: sym, base_key, tabled, name, proof, enclosers, lir_cas_key })
    }

    /// Fetches a cached `BLZLIR02` payload from `lent` CAS for hot instance `sym`, or lowers
    /// `(tabled, name)` on demand into a verified, libm-prepared `BLZLIR02` payload, persists it
    /// to `lent` CAS when keyed (non-empty body check reads), and returns a slice valid for `'t`
    /// (borrowed zero-copy from `lent` on a CAS hit, or copied into `out_local` on a miss).
    ///
    /// Returns `(blzlir_bytes, cas_key)` where `cas_key` is `Some(key)` whenever a `BLZLIR02`
    /// CAS record was read or written and should be rooted under the program's GC root.
    #[cfg_attr(not(test), allow(dead_code, reason = "on-demand BLZLIR02 builder retained for tests; drive_tiered never blocks on synchronous build_blzlir"))]
    #[expect(clippy::too_many_arguments, reason = "on-demand BLZLIR02 fetch/build: symbol, key inputs, CAS, and output arena")]
    pub(crate) fn fetch_or_build_blzlir<'m, 't, StoreD: blaze_core::Driver>(
        &mut self,
        sym: [u8; 32],
        base_key: [u8; 32],
        producer: blaze_ladder::run::make_one::export_lto::LtoProducerId,
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        lent: &'m blaze_cas::plain::Lent<StoreD, crate::store::plain_place::StoreAlloc>,
        out_local: &blaze_mem::ArenaLocal<'t>,
    ) -> Option<(&'t [u8], Option<blaze_cas::Key>)>
    where
        'm: 't,
    {
        let code = CodeSymbol(sym);
        let has_row = self.started.as_ref().and_then(|s| s.walk.row_of(&code));
        if has_row.is_none() {
            if self.codes != Codes::Serial || !self.in_flight.is_empty() {
                return None;
            }
            if self.placed.binary_search_by_key(&sym, |p| p.0).is_err() {
                return None;
            }
            let started = match ensure(&mut self.started, &mut self.front, self.alloc) {
                Ok(started) => started,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::OptTierUp);
                    return None;
                }
            };
            let mut at = 0usize;
            while started.walk.row_of(&code).is_none() && at < started.walk.len() {
                if started.walk.how(at) == How::Waiting
                    && let Some(cleared) = Cleared::placed(&started.walk, self.placed.as_slice(), at)
                {
                    let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                        at += 1;
                        continue;
                    };
                    if let Err(why) = started.walk.step_placed::<RunError>(
                        r,
                        placed_key,
                        &*self.store,
                        self.front.form(),
                        MOST_WALKED,
                        &mut started.scratch,
                    ) {
                        bstd::error::ignored(why, Ignore::OptTierUp);
                        return None;
                    }
                }
                at += 1;
            }
        }
        let started = self.started.as_mut()?;
        let row = started.walk.row_of(&code)?;
        if started.walk.kind(row) != RowKind::Instance {
            return None;
        }
        let tabled = started.walk.tabled(row);
        let heavy = match heavy(&mut self.front, &mut started.heavy, &started.start) {
            Ok(heavy) => heavy,
            Err(why) => {
                bstd::error::ignored(why, Ignore::OptTierUp);
                return None;
            }
        };
        let lir_key = heavy.ids.body_check(tabled).and_then(|body| {
            (!body.reads.is_empty()).then(|| {
                blaze_ladder::run::make_one::export_lto::built_lir_cache_key(
                    producer,
                    machine,
                    code,
                    base_key,
                    body.key.0,
                    body.reads,
                )
            })
        });
        if let Some(key) = lir_key {
            let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
            match lent.get(&cas_key) {
                Ok(Some(held_lir)) => return Some((held_lir.bytes, Some(cas_key))),
                Ok(None) => {}
                Err(why) => bstd::error::ignored(why, Ignore::OptTierUp),
            }
        }
        let cleared = match Cleared::placed(&started.walk, self.placed.as_slice(), row) {
            Some(cleared) => cleared,
            None => match Cleared::gated(&started.walk, &heavy.ids, row) {
                Ok(cleared) => cleared,
                Err(why) => {
                    bstd::error::ignored(why, Ignore::OptTierUp);
                    return None;
                }
            },
        };
        let (_, proof) = cleared.into_parts();
        let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
        self.front.set_local_enclosers(&mut heavy.maker, enclosers);
        let name = started.walk.name(row);
        let Ok(out_frame) = bstd::mem::Frame::new(bstd::mem::Tag::Other) else {
            return None;
        };
        let out_erased = blaze_own::Erased::new(&out_frame);
        let mut encoded: AVec<'_, u8> = Vec::new_in(out_erased.handle());
        if !self.front.build_blzlir(&mut heavy.maker, &proof, tabled, name, machine, &mut encoded)
            || encoded.is_empty()
        {
            return None;
        }
        let mut persisted_key = None;
        if let Some(key) = lir_key {
            let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
            match lent.put(
                &cas_key,
                blaze_cas::plain::Namespace::LOCAL,
                blaze_keyed::kind::ReservedTag::Code.tag(),
                encoded.as_slice(),
            ) {
                Ok(_) => persisted_key = Some(cas_key),
                Err(why) => bstd::error::ignored(why, Ignore::OptTierUp),
            }
        }
        let copied: &'t [u8] = out_local.alloc_slice_copy(encoded.as_slice());
        Some((copied, persisted_key))
    }

    /// Marks `groups` as already pre-loaded via a `WarmBootImage` (0 bytes sent over IPC),
    /// recording their crash-report keys and `Runnable::listed` proofs.
    pub(crate) fn note_boot_image_loaded(&mut self, groups: &[TodayGroup<'_>]) {
        for group in groups {
            let code = group.code();
            self.folder.note_preloaded(code.record, Some(code.key));
        }
        self.placed(groups);
    }

    /// `groups` placed ahead from today's start list: each code row's symbol among the placed
    /// with the list's proof (the walk steps such a row only to reach a callee), each datum's
    /// among the statics told (a later record reaching it sends it again never), each row
    /// reached and found.
    fn placed(&mut self, groups: &[TodayGroup<'_>]) {
        let mut rows = 0usize;
        for group in groups {
            self.placed.push((group.code().symbol.0, Runnable::listed(group), group.code().key));
            rows += 1;
            for datum in group.view().data() {
                self.told.insert(datum.symbol.0);
                rows += 1;
            }
        }
        self.placed.sort_unstable_by_key(|placed| placed.0);
        self.placed.dedup_by_key(|placed| placed.0);
        self.tally.reached += rows;
        self.tally.found += rows;
        self.front.watch().see(Step::Placed { rows: u32::try_from(rows).unwrap_or(u32::MAX) });
    }
}

/// The walk names a crash's places while it is alive (own_process.rs builds the report before
/// the walk is dropped).
impl<F: Front, D: Folder> crate::run_fault::Places for Lazy<'_, '_, F, D> {
    fn named(&mut self, symbol: [u8; 32]) -> crate::run_fault::Named {
        self.name_of(symbol)
    }

    fn site(&mut self, item: ItemKey, at: u32) -> Option<crate::run_fault::SiteShown> {
        self.site_of(item, at)
    }

    /// The item itself, no instance (a trap row's subject enum): `Front::named` with no name,
    /// which the maker's `instance_shown` reads as the bare item.
    fn item(&mut self, item: ItemKey) -> crate::run_fault::Named {
        let maker = self.started.as_ref().and_then(|started| started.heavy.as_ref()).map(|heavy| &heavy.maker);
        self.front.named(maker, item, &[])
    }
}

/// The roots and the walk, made on the first call (each root rooted, nothing stepped).
fn ensure<'s, 'a, F: Front>(slot: &'s mut Option<Started<'a, F::Start, F::Ids, F::Maker>>, front: &mut F, alloc: Alloc<'a>) -> Result<&'s mut Started<'a, F::Start, F::Ids, F::Maker>, ParentError> {
    let started = match slot.take() {
        Some(started) => started,
        None => {
            let start = front.start()?;
            let mut walk = Walk::new_in(alloc);
            for i in 0..start.root_count() {
                walk.root::<RunError>(start.root_row(i), MOST_WALKED).map_err(|why| ParentError::Walk { symbol: start.head().line.symbol.0, why })?;
            }
            Started { start, walk, scratch: Scratch::new_in(alloc), list: DeclaredList::new_in(alloc), heavy: None }
        }
    };
    Ok(slot.insert(started))
}

/// The body ids and the maker, made on the first row stepped.
fn heavy<'h, F: Front>(front: &mut F, slot: &'h mut Option<Heavy<F::Ids, F::Maker>>, start: &F::Start) -> Result<&'h mut Heavy<F::Ids, F::Maker>, ParentError> {
    let heavy = match slot.take() {
        Some(heavy) => heavy,
        None => {
            let ids = front.ids()?;
            let maker = front.maker(start, &ids)?;
            Heavy { ids, maker }
        }
    };
    Ok(slot.insert(heavy))
}

/// THE GATE for `row`, asked now (run_ids.rs `RunIds::runnable`): its fn's proof that it may
/// run, or the parent's stop naming the fn and why (rule 19).
fn clear<F: Front>(front: &mut F, started: &mut Started<'_, F::Start, F::Ids, F::Maker>, row: usize) -> Result<Cleared, ParentError> {
    let heavy = heavy(front, &mut started.heavy, &started.start)?;
    Cleared::gated(&started.walk, &heavy.ids, row)
}

/// Records `sizes` into `slot`'s bounded `CompileTopStats` (allocating it on first record from
/// `front.top_compile_alloc()`).
fn record_compile_sizes<F: Front>(
    slot: &mut Option<crate::compile_stats::CompileTopStats>,
    front: &F,
    sizes: &MakeSizes,
) {
    let stats = match slot.as_mut() {
        Some(stats) => stats,
        None => {
            let Some(shared) = front.top_compile_alloc() else {
                return;
            };
            slot.insert(crate::compile_stats::CompileTopStats::new_in(shared))
        }
    };
    stats.record_make_sizes(sizes.function.path.as_ref(), sizes);
}

/// Begins one walk row under [`Codes::Pooled`] for multi-demand compilation: CAS hits are stepped
/// immediately (and staged into `ahead` when `keep_ahead` is true), while CAS misses move the row
/// to `How::Making`, record it in `in_flight`, and return an owned [`PooledJob`] for a Tier-0 worker.
#[expect(clippy::too_many_arguments, reason = "begins one walk row under Codes::Pooled")]
fn begin_row_pooled<'a, F: Front>(
    cx: &Cx,
    front: &mut F,
    started: &mut Started<'a, F::Start, F::Ids, F::Maker>,
    store: &mut dyn CodeStore,
    builder: &Builder,
    ahead: &mut AVec<'a, Ahead<'a>>,
    in_flight: &mut AVec<'a, InFlight>,
    next_flight_seq: &mut u64,
    top_compile: &mut Option<crate::compile_stats::CompileTopStats>,
    row: usize,
    proof: Runnable,
    kind: FlightKind,
    keep_ahead: bool,
    alloc: Alloc<'a>,
    shared: blaze_own::SharedAlloc<'static>,
) -> Result<Option<PooledJob>, ParentError> {
    let symbol = started.walk.symbol(row).0;
    let tabled = started.walk.tabled(row);
    let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
    let heavy = heavy(front, &mut started.heavy, &started.start)?;
    front.set_local_enclosers(&mut heavy.maker, enclosers);
    let path = if front.watch().paths() { front.path_of(tabled) } else { None };
    front.watch().see(Step::Resolving { path: path.as_deref() });
    let span = cx.span(FIRST_CALL_SPAN);
    match started
        .walk
        .begin(row, &heavy.ids, store, builder, &builder.producer, &mut heavy.maker, front.form(), MOST_WALKED, &mut started.scratch)
        .map_err(|why| ParentError::Walk { symbol, why })?
    {
        body_ids::Begun::Stepped(one) => {
            let stepped = match one.stepped {
                body_ids::Stepped::Found(key) => Stepped::Found(key),
                body_ids::Stepped::Made(key) => {
                    if let Some(sizes) = front.take_last_make(&mut heavy.maker) {
                        record_compile_sizes(top_compile, front, &sizes);
                    }
                    front.record_made(&mut heavy.maker, &heavy.ids, CodeSymbol(symbol), tabled, started.walk.name(row), started.scratch.made(), key, builder);
                    Stepped::Made(Made::Put(key))
                }
                body_ids::Stepped::Unkeyed(unkeyed) => {
                    if let Some(sizes) = front.take_last_make(&mut heavy.maker) {
                        record_compile_sizes(top_compile, front, &sizes);
                    }
                    Stepped::Made(Made::Unkeyed(unkeyed))
                }
            };
            say_how(&span, front, stepped);
            if keep_ahead {
                ahead.push(ahead_of_step(row, stepped, &started.scratch, alloc));
            }
            Ok(None)
        }
        body_ids::Begun::Make(pending) => {
            let job = make_pooled_job(&started.walk, &pending, proof, symbol, shared);
            *next_flight_seq = next_flight_seq.saturating_add(1);
            in_flight.push(InFlight {
                pending,
                proof,
                symbol,
                kind,
                spec_depth: 0,
                seq: *next_flight_seq,
            });
            Ok(Some(job))
        }
    }
}

/// ONE step of the walk for the row `cleared` names, under its proof: the body ids and the
/// maker made if they are not yet, then, under [`Codes::Serial`], `Walk::one` in its span, whose
/// event says how it was answered (the only caller of `Walk::one`); under [`Codes::Pooled`],
/// `Walk::begin`: a row found is answered the same, and a row to be made is kept in `in_flight`
/// / `last_asked` for a worker ([`Took::Begun`]), its event said when its code comes ([`Lazy::made`]).
#[expect(clippy::too_many_arguments, reason = "the resolver's parts, borrowed apart")]
fn step<'a, F: Front>(
    cx: &Cx,
    front: &mut F,
    started: &mut Started<'_, F::Start, F::Ids, F::Maker>,
    store: &mut dyn CodeStore,
    builder: &Builder,
    codes: Codes,
    pooled: Option<(&mut AVec<'a, InFlight>, &mut Option<[u8; 32]>, &mut u64)>,
    top_compile: &mut Option<crate::compile_stats::CompileTopStats>,
    cleared: Cleared,
) -> Result<Took, ParentError> {
    // The proof was derived from this row by its maker (`Cleared::gated`, `Cleared::placed`):
    // it is this row's body's, by construction, and nothing here compares it again (rule 74).
    // The make takes it (D163): no instance is made without the gate's proof in hand.
    let (WalkRow(row), proof) = cleared.into_parts();
    let symbol = started.walk.symbol(row).0;
    let tabled = started.walk.tabled(row);
    let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
    let heavy = heavy(front, &mut started.heavy, &started.start)?;
    front.set_local_enclosers(&mut heavy.maker, enclosers);
    let path = if front.watch().paths() { front.path_of(tabled) } else { None };
    front.watch().see(Step::Resolving { path: path.as_deref() });
    let cx = cx.span(FIRST_CALL_SPAN);
    let one = match codes {
        Codes::Serial => {
            crate::code_pool::CodePool::walk_one(
                &mut started.walk,
                row,
                &heavy.ids,
                store,
                builder,
                &builder.producer,
                &mut heavy.maker,
                &proof,
                front.form(),
                MOST_WALKED,
                &mut started.scratch,
            )
            .map_err(|why| ParentError::Walk { symbol, why })?
            .stepped
        }
        Codes::Pooled => {
            let (in_flight, last_asked, next_flight_seq) = pooled.ok_or_else(|| ParentError::NotReady { symbol })?;
            if let Some(waiting) = *last_asked {
                return Err(ParentError::TwoAsked { symbol, asked: waiting });
            }
            match started.walk.begin(row, &heavy.ids, store, builder, &builder.producer, &mut heavy.maker, front.form(), MOST_WALKED, &mut started.scratch).map_err(|why| ParentError::Walk { symbol, why })? {
                body_ids::Begun::Stepped(one) => one.stepped,
                body_ids::Begun::Make(pending) => {
                    *next_flight_seq = next_flight_seq.saturating_add(1);
                    in_flight.push(InFlight {
                        pending,
                        proof,
                        symbol,
                        kind: FlightKind::Demand,
                        spec_depth: 0,
                        seq: *next_flight_seq,
                    });
                    *last_asked = Some(symbol);
                    return Ok(Took::Begun);
                }
            }
        }
    };
    // Total: a step's answer carries its key in the variant (body_ids.rs `Stepped`), and is
    // never waiting.
    let stepped = match one {
        body_ids::Stepped::Found(key) => Stepped::Found(key),
        body_ids::Stepped::Made(key) => {
            if let Some(sizes) = front.take_last_make(&mut heavy.maker) {
                record_compile_sizes(top_compile, front, &sizes);
            }
            front.record_made(&mut heavy.maker, &heavy.ids, CodeSymbol(symbol), tabled, started.walk.name(row), started.scratch.made(), key, builder);
            Stepped::Made(Made::Put(key))
        }
        body_ids::Stepped::Unkeyed(unkeyed) => {
            if let Some(sizes) = front.take_last_make(&mut heavy.maker) {
                record_compile_sizes(top_compile, front, &sizes);
            }
            Stepped::Made(Made::Unkeyed(unkeyed))
        }
    };
    say_how(&cx, front, stepped);
    Ok(Took::Stepped(stepped))
}

/// How a row was answered, as an event of `span` (its first call's, [`FIRST_CALL_SPAN`]) and
/// to the watch: the one place both [`Codes`] say it.
fn say_how<F: Front>(span: &Cx, front: &F, stepped: Stepped) {
    span.event(match stepped {
        Stepped::Found(_) => HOW_FOUND,
        Stepped::Made(Made::Put(_)) => HOW_MADE,
        Stepped::Made(Made::Unkeyed(Unkeyed::NoRecord)) => HOW_NO_RECORD,
        Stepped::Made(Made::Unkeyed(Unkeyed::Stale { .. })) => HOW_STALE,
    });
    front.watch().see(Step::Answered(match stepped {
        Stepped::Found(_) => Answered::Found,
        Stepped::Made(Made::Put(_)) => Answered::Made,
        Stepped::Made(Made::Unkeyed(_)) => Answered::Unkeyed,
    }));
}

/// The row `row` as [`step`] answered it, kept to be served at its own first call ([`Ahead`]):
/// a made entry copied out of the scratch (the next step's).
fn ahead_of_step<'a>(row: usize, stepped: Stepped, scratch: &Scratch<'_>, alloc: Alloc<'a>) -> Ahead<'a> {
    match stepped {
        Stepped::Found(key) => Ahead::Found { row: WalkRow(row), key },
        Stepped::Made(made) => {
            let mut entry: AVec<'_, u8> = Vec::new_in(alloc);
            entry.extend_from_slice(scratch.made());
            Ahead::Made { row: WalkRow(row), made, entry }
        }
    }
}

/// Row `row` served once: gated and stepped now if it is waiting (under [`Codes::Serial`]; under
/// `Pooled` the ready pass stepped it before, so a waiting row here is [`ParentError::NotReady`]),
/// else taken from what its step ahead answered (`twice`: makes the refusal when it is neither, a
/// row served already; made only then, so no error is built on the ways that do not return it).
#[expect(clippy::too_many_arguments, reason = "the resolver's parts, borrowed apart")]
fn serve<'a, F: Front>(
    cx: &Cx,
    front: &mut F,
    started: &mut Started<'a, F::Start, F::Ids, F::Maker>,
    store: &mut dyn CodeStore,
    builder: &Builder,
    codes: Codes,
    ahead: &mut AVec<'a, Ahead<'a>>,
    top_compile: &mut Option<crate::compile_stats::CompileTopStats>,
    row: usize,
    twice: impl FnOnce() -> ParentError,
) -> Result<Served<'a>, ParentError> {
    if started.walk.how(row) == How::Waiting {
        if codes == Codes::Pooled {
            return Err(ParentError::NotReady { symbol: started.walk.symbol(row).0 });
        }
        let cleared = clear(front, started, row)?;
        return Ok(match step(cx, front, started, store, builder, Codes::Serial, None, top_compile, cleared)? {
            Took::Stepped(Stepped::Found(key)) => Served::Found(key),
            Took::Stepped(Stepped::Made(made)) => Served::MadeNow(made),
            // `Serial` makes inside the step: it never begins a row.
            Took::Begun => return Err(ParentError::NotReady { symbol: started.walk.symbol(row).0 }),
        });
    }
    let Some(i) = ahead.iter().position(|one| one.row() == WalkRow(row)) else { return Err(twice()) };
    Ok(match ahead.remove_swap(i) {
        Ahead::Found { key, .. } => Served::Found(key),
        Ahead::Made { made, entry, .. } => Served::MadeAhead(made, entry),
    })
}

/// THE READY PASS, under [`Codes::Pooled`], before `row` is served: the row, then the statics
/// its answer will tell (the statics loop's own closure: each declared static or thread-local
/// not in `told`, then each of theirs), stepped in that order if waiting, each kept in `ahead`,
/// so the serve after it makes nothing on the command thread. `told` is only read: the serve
/// tells them. `false`: a row was begun or is already in `How::Making` and waits for its code.
#[expect(clippy::too_many_arguments, reason = "the resolver's parts, borrowed apart")]
fn ready<'a, F: Front>(
    cx: &Cx,
    front: &mut F,
    started: &mut Started<'a, F::Start, F::Ids, F::Maker>,
    store: &mut dyn CodeStore,
    builder: &Builder,
    in_flight: &mut AVec<'a, InFlight>,
    last_asked: &mut Option<[u8; 32]>,
    next_flight_seq: &mut u64,
    ahead: &mut AVec<'a, Ahead<'a>>,
    top_compile: &mut Option<crate::compile_stats::CompileTopStats>,
    told: &Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    readying: &mut AVec<'_, usize>,
    row: usize,
    alloc: Alloc<'a>,
) -> Result<bool, ParentError> {
    readying.clear();
    readying.push(row);
    let mut next = 0;
    while next < readying.len() {
        let at = readying[next];
        next += 1;
        match started.walk.how(at) {
            How::Making => return Ok(false),
            How::Waiting => {
                let cleared = clear(front, started, at)?;
                match step(cx, front, started, store, builder, Codes::Pooled, Some((in_flight, last_asked, next_flight_seq)), top_compile, cleared)? {
                    Took::Stepped(stepped) => ahead.push(ahead_of_step(at, stepped, &started.scratch, alloc)),
                    Took::Begun => return Ok(false),
                }
            }
            How::Done(_) => {}
        }
        // Done now (stepped here, kept ahead, or served before): its declared rows are read.
        for &callee in started.walk.declared(at) {
            let callee = callee as usize;
            if matches!(started.walk.kind(callee), RowKind::Static | RowKind::ThreadLocal)
                && !told.contains(&started.walk.symbol(callee).0)
                && !readying.contains(&callee)
            {
                readying.push(callee);
            }
        }
    }
    Ok(true)
}

/// The entry `served` answered: the store's under its key, the scratch's (made now), or the one
/// kept (made ahead). `symbol` names a refusal.
fn entry_of<'e>(served: &'e Served<'_>, store: &'e dyn CodeStore, scratch: &'e Scratch<'_>, symbol: [u8; 32]) -> Result<&'e [u8], ParentError> {
    match served {
        Served::Found(key) => store.get(*key).map_err(|why| ParentError::Store { symbol, why })?.ok_or_else(|| ParentError::NotStored { symbol }),
        // The made entry; an unkeyed one is not put, so these bytes are its only copy.
        Served::MadeNow(_) => Ok(scratch.made()),
        Served::MadeAhead(_, entry) => Ok(entry.as_slice()),
    }
}

/// The rows `row`'s entry declares, split by kind: an instance's symbol onto `declares` (its
/// slot is told before the record is published); a static not told yet onto `statics`, and
/// into `told` at once (so a cycle of statics is one batch, each once).
fn callees(walk: &Walk<'_>, row: usize, declares: &mut AVec<'_, Symbol>, told: &mut Set<[u8; 32], BuildKeyHasher, Alloc<'_>>, statics: &mut AVec<'_, usize>) {
    for &callee in walk.declared(row) {
        let callee = callee as usize;
        let symbol = walk.symbol(callee).0;
        match walk.kind(callee) {
            RowKind::Instance => declares.push(Symbol(symbol)),
            // A thread-local's row is its template's datum, sent as a static's is.
            RowKind::Static | RowKind::ThreadLocal => {
                if told.insert(symbol) {
                    statics.push(callee);
                }
            }
        }
    }
}

fn count(tally: &mut Tally, served: &Served<'_>) {
    tally.reached += 1;
    match served {
        Served::Found(_) => tally.found += 1,
        Served::MadeNow(Made::Put(_)) | Served::MadeAhead(Made::Put(_), _) => tally.made += 1,
        Served::MadeNow(Made::Unkeyed(_)) | Served::MadeAhead(Made::Unkeyed(_), _) => tally.unkeyed += 1,
    }
}

/// The key of `served`'s row in the next start list: its key, or, for an unkeyed instance, its
/// entry's content key.
fn listed_key(served: &Served<'_>, entry: &[u8]) -> CodeKey {
    match served {
        Served::Found(key) | Served::MadeNow(Made::Put(key)) | Served::MadeAhead(Made::Put(key), _) => *key,
        Served::MadeNow(Made::Unkeyed(_)) | Served::MadeAhead(Made::Unkeyed(_), _) => content_key(entry),
    }
}

/// The key `served`'s entry is stored under (found, or made and put: its content key); `None`
/// for an unkeyed instance's, never put. What a datum it carries is kept by ([`Folder::kept`]).
fn stored(served: &Served<'_>) -> Option<CodeKey> {
    match served {
        Served::Found(key) | Served::MadeNow(Made::Put(key)) | Served::MadeAhead(Made::Put(key), _) => Some(*key),
        Served::MadeNow(Made::Unkeyed(_)) | Served::MadeAhead(Made::Unkeyed(_), _) => None,
    }
}

/// A cached optimized record can use data that inlining added, but cannot bring new data of
/// its own. Return the exact targets checked by the wire writer, only if they can all stand.
fn opt_publication<'b>(
    bytes: &'b [u8],
    mut placed: impl FnMut(Symbol) -> bool,
    mut named: impl FnMut(Symbol),
) -> Option<blaze_tier::record::RecordView<'b>> {
    let view = blaze_tier::record::read(bytes).ok()?;
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut ready = true;
    blaze_ladder::code_records::statics::each_code_static_named(&view, |target| {
        let symbol = Symbol(target.0);
        ready = ready && (symbol.0 == descriptor || placed(symbol));
        named(symbol);
    });
    ready.then_some(view)
}

impl<F: Front, D: Folder> Resolve for Lazy<'_, '_, F, D> {
    #[cfg(test)]
    fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
        let mut values = Vec::new_in(self.alloc);
        let answer = self.publication(symbol, &mut values)?;
        assert!(values.is_empty(), "the position-free model expected a plain publication");
        Ok(answer)
    }

    fn publication(&mut self, symbol: &Symbol, values: &mut AVec<'_, u8>) -> Result<Resolved<'_>, ParentError> {
        let Lazy { cx, front, folder, store, builder, alloc, started, placed, declares, ahead, told, data, statics, named, tally, built, codes, in_flight, next_flight_seq, unknown_probes, settled_unknown, last_asked, held_errors, walked, readying, opt_buf, last_start_record, last_start_values, last_start_named, top_compile, last_served_row, speculative_begun: _, executed_speculative: _ } = self;
        *last_start_record = None;
        last_start_values.clear();
        last_start_named.clear();
        *last_served_row = None;
        let codes = *codes;
        // What the last answer queued and the one writer did not take is not on the wire.
        folder.begin();
        // Surface a held speculative error ONLY now that the child actually asked for `symbol`.
        if let Some(pos) = held_errors.iter().position(|(sym, _)| *sym == symbol.0) {
            let (_, err) = held_errors.remove_swap(pos);
            return Err(err);
        }
        // Legacy single-ask cursor (`test_drive.rs` / `asked()`): wait while it is active.
        // Under multi-demand `drive_tiered`, `last_asked` is `None`, so unrelated `in_flight` rows
        // never head-of-line block a ready symbol.
        if last_asked.is_some() {
            return Ok(Resolved::Waiting);
        }
        if let Some(flight) = in_flight.iter_mut().find(|f| f.symbol == symbol.0) {
            flight.kind = FlightKind::Demand;
            flight.spec_depth = 0;
            *last_asked = Some(symbol.0);
            return Ok(Resolved::Waiting);
        }
        // The forward walk's bound is the need's: under `Pooled` it is kept across the need's
        // waits, and set back once the need is reached or unknown.
        if codes == Codes::Serial {
            *walked = 0;
        }
        // The profile's why (rule 16): the first need that built the front end, by its symbol.
        if started.is_none() && *built == Built::No {
            *built = Built::Need { symbol: symbol.0 };
        }
        let started = ensure(started, front, *alloc)?;
        let builder = *builder;
        let code = CodeSymbol(symbol.0);
        declares.clear();
        data.clear();
        statics.clear();
        named.clear();
        let mut row = started.walk.row_of(&code);
        // A callee of a record placed from today's list: the placed rows on the way are stepped
        // directly from their verified `CodeKey` (Rule 74 `verify-once`, zero `verify_instance`)
        // until the walk reaches it; no row the program has not run is stepped.
        let mut at = 0;
        while row.is_none() && at < started.walk.len() {
            if started.walk.how(at) == How::Waiting
                && let Some(cleared) = Cleared::placed(&started.walk, placed.as_slice(), at)
            {
                let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                    at += 1;
                    continue;
                };
                let sym = started.walk.symbol(r).0;
                started
                    .walk
                    .step_placed::<RunError>(r, placed_key, &**store, front.form(), MOST_WALKED, &mut started.scratch)
                    .map_err(|why| ParentError::Walk { symbol: sym, why })?;
                row = started.walk.row_of(&code);
            }
            at += 1;
        }
        // No instance the walk has reached: a special record of the run (the shim, the getter,
        // the ender), asked first, as it is never a row.
        if row.is_none()
            && let Some(made) = started.start.special(&code, &builder, &mut **store, *alloc)?
        {
            cx.span(FIRST_CALL_SPAN).event(HOW_SPECIAL);
            let entry = store.get(made.key).map_err(|why| ParentError::Store { symbol: symbol.0, why })?.ok_or_else(|| ParentError::NotStored { symbol: symbol.0 })?;
            let record = front.record_of(entry).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
            prepare_publication(&mut *front, started.start.head().personality, None, symbol.0, record, values)?;
            let id = folder.file(record)?;
            started.list.clear();
            front.form().declared(entry, &mut started.list).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
            if !started.list.statics().is_empty() || !started.list.thread_locals().is_empty() {
                return Err(ParentError::SpecialStatic { symbol: symbol.0 });
            }
            front.statics_named(entry, named).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
            named.sort_unstable();
            named.dedup();
            for i in 0..started.list.len() {
                let callee = started.walk.root::<RunError>(started.list.row(i), MOST_WALKED).map_err(|why| ParentError::Walk { symbol: symbol.0, why })?;
                declares.push(Symbol(started.walk.symbol(callee).0));
            }
            tally.reached += 1;
            match made.found {
                true => tally.found += 1,
                false => tally.made += 1,
            }
            front.watch().see(Step::Answered(if made.found { Answered::Found } else { Answered::Made }));
            folder.kept(id, Kept::Code(made.key), &mut **store)?;
            return Ok(Resolved::Record { key: made.key, record: id, declares: declares.as_slice(), data: &[], named: named.as_slice(), sent: folder.take() });
        }
        // Still unreached (the start list's cap broke the chain to it): walk forward from the
        // roots, stepping each row still waiting in walk order, at most `MOST_WALKED`, until the
        // walk declares it. Each is kept to be served at its own first call ([`Ahead`]).
        // `Unknown` is left for a symbol no record declares.
        let mut at = 0;
        while row.is_none() && at < started.walk.len() {
            if started.walk.how(at) == How::Waiting {
                if *walked == MOST_WALKED {
                    return Err(ParentError::TooFar { symbol: symbol.0, most: MOST_WALKED });
                }
                *walked += 1;
                let cleared = clear(front, started, at)?;
                let pooled = (codes == Codes::Pooled).then_some((&mut *in_flight, &mut *last_asked, &mut *next_flight_seq));
                match step(cx, front, started, &mut **store, &builder, codes, pooled, top_compile, cleared)? {
                    Took::Stepped(stepped) => ahead.push(ahead_of_step(at, stepped, &started.scratch, *alloc)),
                    // Its code comes later ([`Lazy::made`] keeps it ahead); the walk goes on then.
                    Took::Begun => return Ok(Resolved::Waiting),
                }
                row = started.walk.row_of(&code);
            }
            at += 1;
        }
        *walked = 0;
        let Some(row) = row else {
            // If `begin_pooled_demand` already settled `symbol` as `Unknown`, settle immediately
            // even while unrelated speculative jobs remain in `in_flight`.
            if let Some(pos) = settled_unknown.iter().position(|s| *s == symbol.0) {
                settled_unknown.remove_swap(pos);
                return Ok(Resolved::Unknown);
            }
            // Otherwise wait only within the bounded in-flight window (`pick_unknown_in_flight`).
            if codes == Codes::Pooled
                && let Some(waiting_on) =
                    pick_unknown_in_flight(symbol.0, started.walk.len(), in_flight.as_slice(), unknown_probes)
            {
                *last_asked = Some(waiting_on);
                return Ok(Resolved::Waiting);
            }
            return Ok(Resolved::Unknown);
        };
        clear_unknown_state(symbol.0, unknown_probes, settled_unknown);
        // A static or a thread-local is no call target: its symbol is never a need (the child
        // binds its word).
        if matches!(started.walk.kind(row), RowKind::Static | RowKind::ThreadLocal) {
            return Ok(Resolved::Unknown);
        }
        // Under `Pooled`, nothing is made below: the row and the statics its answer tells are
        // stepped first, each kept ahead, and a row begun waits for its code.
        if codes == Codes::Pooled && !ready(cx, front, started, &mut **store, &builder, in_flight, last_asked, next_flight_seq, ahead, top_compile, told, readying, row, *alloc)? {
            return Ok(Resolved::Waiting);
        }
        // A row stepped ahead is served once, from what its step answered; any other row that is
        // not waiting was served already.
        let served = serve(cx, front, started, &mut **store, &builder, codes, ahead, top_compile, row, || ParentError::ResolvedTwice { symbol: symbol.0 })?;
        count(tally, &served);
        let entry = entry_of(&served, &**store, &started.scratch, symbol.0)?;
        let under = stored(&served);
        // An unkeyed instance's row in the next list: its entry's content key.
        let key = listed_key(&served, entry);
        opt_buf.clear();
        let opt_candidate = front.opt_record_for(*symbol, key, opt_buf);
        front.statics_named(entry, named).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
        callees(&started.walk, row, declares, told, statics);
        front.each_vtable(symbol.0, entry, &mut |vtable, datum| {
            if told.insert(vtable.0) {
                data.push(Datum { symbol: vtable, record: folder.file(datum)? });
                if opt_candidate {
                    let view = blaze_code::datum::DatumView::read(datum)
                        .map_err(|why| ParentError::Entry { symbol: symbol.0, why: EntryError::VtableDatum(why) })?;
                    blaze_ladder::code_records::statics::each_datum_static_named(&view, |target| last_start_named.push(Symbol(target.0)));
                }
            }
            Ok(())
        })?;
        // The datum walk reuses scratch. A keyed entry can be read by key after it; only an
        // unkeyed entry made into scratch must be saved.
        let served = match served {
            Served::MadeNow(Made::Put(key)) if !statics.is_empty() => Served::Found(key),
            Served::MadeNow(made) if !statics.is_empty() => Served::MadeAhead(made, Vec::from_slice_in(entry, *alloc)),
            served => served,
        };
        for datum in data.iter() {
            folder.kept(datum.record, under.map_or(Kept::Unkept, |under| Kept::Vtable { under }), &mut **store)?;
        }
        // The statics the record reaches and this run has not told, each served once and its
        // datum filed; their own callees after them (a static's value names statics, and fns
        // from step 2 on: those are declared like the record's own).
        let datum_names = named.len();
        let mut next = 0;
        while next < statics.len() {
            let at = statics[next];
            next += 1;
            let static_ = started.walk.symbol(at).0;
            let served = serve(cx, front, started, &mut **store, &builder, codes, ahead, top_compile, at, || ParentError::StaticServed { symbol: static_ })?;
            let entry = entry_of(&served, &**store, &started.scratch, static_)?;
            let datum = front.record_of(entry).map_err(|why| ParentError::Entry { symbol: static_, why })?;
            let sunder = stored(&served);
            let filed = folder.file_keyed(sunder, datum)?;
            data.push(Datum { symbol: Symbol(static_), record: filed });
            front.statics_named(entry, named).map_err(|why| ParentError::Entry { symbol: static_, why })?;
            callees(&started.walk, at, declares, told, statics);
            let svtables = data.len();
            front.each_vtable(static_, entry, &mut |vtable, vdatum| {
                if told.insert(vtable.0) {
                    data.push(Datum { symbol: vtable, record: folder.file(vdatum)? });
                }
                Ok(())
            })?;
            folder.kept(filed, sunder.map_or(Kept::Unkept, |under| Kept::Static { under }), &mut **store)?;
            for vdatum in data.iter().skip(svtables) {
                folder.kept(vdatum.record, sunder.map_or(Kept::Unkept, |under| Kept::Vtable { under }), &mut **store)?;
            }
            count(tally, &served);
        }
        let entry = entry_of(&served, &**store, &started.scratch, symbol.0)?;
        let baseline = front.record_of(entry).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
        // The entire baseline data batch is now filed. An optimized record can use any of it
        // or previously sent data. Keep exact names for the wire, and baseline names for replay.
        let opt_hit = opt_candidate
            && opt_publication(opt_buf.as_slice(), |target| told.contains(&target.0), |target| last_start_named.push(target)).is_some();
        let record_to_send = if opt_hit {
            last_start_named.extend_from_slice(&named[datum_names..]);
            core::mem::swap(named, last_start_named);
            last_start_named.sort_unstable();
            last_start_named.dedup();
            opt_buf.as_slice()
        } else {
            baseline
        };
        prepare_publication(&mut *front, started.start.head().personality, Some(started.walk.tabled(row)), symbol.0, record_to_send, values)?;
        let id = if opt_hit {
            let o0_id = RecordId(blaze_blake3::hash(baseline));
            *last_start_record = Some(o0_id);
            let opt_id = folder.file(record_to_send)?;
            if opt_id != o0_id
                && blaze_tier::record::read(baseline).is_ok_and(|view| view.position_slots() != 0)
            {
                let _ = front.for_publication(symbol.0, baseline, false, last_start_values)?;
            }
            opt_id
        } else {
            folder.file_keyed(under, record_to_send)?
        };
        folder.kept(id, if opt_hit { Kept::Unkept } else { Kept::Code(key) }, &mut **store)?;
        if opt_hit {
            front.opt_selected(*symbol);
        }
        named.sort_unstable();
        named.dedup();
        *last_served_row = Some(row);
        Ok(Resolved::Record { key, record: id, declares: declares.as_slice(), data: data.as_slice(), named: named.as_slice(), sent: folder.take() })
    }

    fn try_unsolicited_with_native(
        &mut self,
        symbol: &Symbol,
        values: &mut AVec<'_, u8>,
        needs_native: &mut bool,
    ) -> Result<Resolved<'_>, ParentError> {
        if self.last_asked.is_some()
            || self.in_flight.iter().any(|f| f.symbol == symbol.0)
            || self.held_errors.iter().any(|(s, _)| *s == symbol.0)
        {
            return Ok(Resolved::Waiting);
        }
        let row = {
            let Some(started) = self.started.as_ref() else {
                return Ok(Resolved::Waiting);
            };
            let Some(row) = started.walk.row_of(&CodeSymbol(symbol.0)) else {
                return Ok(Resolved::Waiting);
            };
            if started.walk.kind(row) != RowKind::Instance {
                return Ok(Resolved::Waiting);
            }
            if !self.ahead.iter().any(|one| one.row() == WalkRow(row)) {
                return Ok(Resolved::Waiting);
            }
            row
        };
        // Ensure every transitive un-`told` static/TLS row is already ready (in `ahead` or a
        // `HomeCodeStore` hit). NEVER begin new `How::Making` work, NEVER mutate `last_asked`,
        // and NEVER surface speculative errors.
        {
            let Lazy { front, store, builder, alloc, started, ahead, told, readying, .. } = self;
            let Some(started) = started.as_mut() else {
                return Ok(Resolved::Waiting);
            };
            readying.clear();
            readying.push(row);
            let mut next = 0usize;
            while next < readying.len() {
                let at = readying[next];
                next += 1;
                if at != row {
                    match started.walk.how(at) {
                        How::Making => return Ok(Resolved::Waiting),
                        How::Done(_) => {
                            if !ahead.iter().any(|one| one.row() == WalkRow(at)) {
                                return Ok(Resolved::Waiting);
                            }
                        }
                        How::Waiting => {
                            let cleared = match clear(front, started, at) {
                                Ok(cleared) => cleared,
                                Err(why) => {
                                    bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                                    return Ok(Resolved::Waiting);
                                }
                            };
                            let (WalkRow(r), _proof) = cleared.into_parts();
                            let tabled = started.walk.tabled(r);
                            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, r, tabled);
                            let heavy = match heavy(front, &mut started.heavy, &started.start) {
                                Ok(heavy) => heavy,
                                Err(why) => {
                                    bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                                    return Ok(Resolved::Waiting);
                                }
                            };
                            front.set_local_enclosers(&mut heavy.maker, enclosers);
                            match started.walk.begin(
                                r,
                                &heavy.ids,
                                &mut **store,
                                builder,
                                &builder.producer,
                                &mut heavy.maker,
                                front.form(),
                                MOST_WALKED,
                                &mut started.scratch,
                            ) {
                                Ok(body_ids::Begun::Stepped(one)) => {
                                    let raw_stepped = one.stepped;
                                    drop(one);
                                    let ssym = started.walk.symbol(r).0;
                                    let stepped = match raw_stepped {
                                        body_ids::Stepped::Found(key) => Stepped::Found(key),
                                        body_ids::Stepped::Made(key) => {
                                            front.record_made(
                                                &mut heavy.maker,
                                                &heavy.ids,
                                                CodeSymbol(ssym),
                                                tabled,
                                                started.walk.name(r),
                                                started.scratch.made(),
                                                key,
                                                builder,
                                            );
                                            Stepped::Made(Made::Put(key))
                                        }
                                        body_ids::Stepped::Unkeyed(unkeyed) => Stepped::Made(Made::Unkeyed(unkeyed)),
                                    };
                                    ahead.push(ahead_of_step(r, stepped, &started.scratch, *alloc));
                                }
                                Ok(body_ids::Begun::Make(pending)) => {
                                    if let Err(why) = started.walk.abandon::<RunError>(pending) {
                                        bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                                    }
                                    return Ok(Resolved::Waiting);
                                }
                                Err(why) => {
                                    bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                                    return Ok(Resolved::Waiting);
                                }
                            }
                        }
                    }
                }
                for &callee in started.walk.declared(at) {
                    let callee = callee as usize;
                    if matches!(started.walk.kind(callee), RowKind::Static | RowKind::ThreadLocal)
                        && !told.contains(&started.walk.symbol(callee).0)
                        && !readying.contains(&callee)
                    {
                        readying.push(callee);
                    }
                }
            }
        }
        self.publication_with_native(symbol, values, needs_native)
    }

    fn watch(&self) -> &dyn Watch {
        self.front.watch()
    }

    fn last_start_list_record(&self) -> Option<RecordId> {
        self.last_start_record
    }

    fn last_start_list_values(&self) -> &[u8] {
        self.last_start_values.as_slice()
    }

    fn last_start_list_named(&self) -> Option<&[Symbol]> {
        self.last_start_record.map(|_| self.last_start_named.as_slice())
    }

    fn clock(&self) -> Option<blaze_core::wait::Monotonic> {
        self.front.clock()
    }

    fn note_need_rpc(&mut self) {
        self.tally.need_rpcs = self.tally.need_rpcs.saturating_add(1);
    }

    fn note_need_serve_ns(&mut self, ns: u64) {
        self.tally.need_serve_ns = self.tally.need_serve_ns.saturating_add(ns);
    }
}

/// Before the spawn, onto `out`: the personality routine named ([`Needs::name_personality`],
/// first, so no `Publish` precedes it), then today's start list (`today`, the rows under
/// today's certificate) placed. A first answer's group (start_list.rs: its data, the statics
/// it names, its code row) is kept WHOLE or left out whole: out when the folder does not hold
/// its record's bytes or one of its data's ([`Folder::ahead`]: a file, or an entry the store
/// holds, then sent inline before the frames), or when it names a static that neither a
/// group kept before it nor its own data send (a group left out takes its data with it, so
/// a later namer of those goes too); the thread-local descriptor is no datum, and the one
/// writer tells it before the first record naming it. Whatever is left out is resolved at its
/// first call like any other (rule 3: nothing is published that is not there). The start's
/// head: the list's when there is one (nothing of the front end is made), else the roots'.
/// A positioned group (start_list.rs version 5) is kept with its values rows, which
/// `Needs::place_ahead` sends in its `Positioned`: the list is today's, so they are today's
/// positions and this replay needs no source lookup. A group left out for a file the folder
/// does not hold still takes its data with it, which is why a later group's names are checked
/// here. `kept` holds the groups placed (each a [`TodayGroup`]: the list is today's, so each
/// group's row runs under the list's proof, run_ids.rs `Runnable::listed`).
pub(crate) fn ahead_of<'b, F: Front, D: Folder, A: Allocator>(
    today: Option<TodayRows<'b>>,
    lazy: &mut Lazy<'_, '_, F, D>,
    needs: &mut Needs<'_>,
    kept: &mut CapVec<TodayGroup<'b>>,
    out: &mut std::vec::Vec<u8, A>,
) -> Result<StartHead, ParentError> {
    let Some(today) = today else {
        let head = lazy.head()?;
        needs.name_personality(head.personality, out)?;
        return Ok(head);
    };
    let head = today.head();
    needs.name_personality(head.personality, out)?;
    place_groups(today.groups(), lazy, needs, kept, out)?;
    Ok(head)
}

/// Like [`ahead_of`], for a start list written under another certificate (`Held::Other`): always
/// derives today's fresh `StartHead` from `lazy.head()?` (never reusing the prior list's head),
/// and pre-places ONLY groups whose code content key is in `closed` (proven closed under today's
/// `closed_crates_digest` with zero workspace items in `tabled`, `name`, `reads`, `statics`,
/// `thread_locals`, `declared`, or `PositionRow`s). Every workspace function (and any group
/// whose statics/bytes do not stand) is left out and resolved at its first call.
pub(crate) fn ahead_of_closed<'b, F: Front, D: Folder, A: Allocator>(
    symbols: start_list::Symbols<'b>,
    closed: &crate::test_cache::VerifiedClosedContents<'_>,
    lazy: &mut Lazy<'_, '_, F, D>,
    needs: &mut Needs<'_>,
    kept: &mut CapVec<TodayGroup<'b>>,
    out: &mut std::vec::Vec<u8, A>,
) -> Result<StartHead, ParentError> {
    let head = lazy.head()?;
    needs.name_personality(head.personality, out)?;
    if !closed.is_empty() {
        place_groups(symbols.closed_groups(closed), lazy, needs, kept, out)?;
    }
    Ok(head)
}

struct OptOverride<'a> {
    record: RecordId,
    values: AVec<'a, u8>,
    named: AVec<'a, Symbol>,
}

fn place_groups<'b, F: Front, D: Folder, A: Allocator>(
    groups: impl Iterator<Item = TodayGroup<'b>>,
    lazy: &mut Lazy<'_, '_, F, D>,
    needs: &mut Needs<'_>,
    kept: &mut CapVec<TodayGroup<'b>>,
    out: &mut std::vec::Vec<u8, A>,
) -> Result<(), ParentError> {
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    // The statics the groups kept so far send.
    let mut on: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> = Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc: lazy.alloc, capacity: None });
    // Optional opt overrides aligned 1:1 with `kept` for groups whose
    // opt `CodeRecord` hits CAS (`Front::opt_record_for`), matching `Lazy::publication`.
    let alloc = lazy.alloc;
    let mut record_overrides = with alloc = alloc {
        let mut overrides = CapScratch::with_capacity(kept.len());
        for _ in 0..kept.len() {
            overrides.push(None);
        }
        overrides
    };
    for group in groups {
        let view = group.view();
        // Its names first: a group that does not stand is left out before any of its bytes
        // is looked for.
        let stands = |symbol: Symbol| symbol.0 == descriptor || needs.sent.contains(&symbol.0) || on.contains(&symbol.0) || view.data().any(|datum| datum.symbol == symbol);
        if !view.named().all(stands) {
            continue;
        }
        // A positioned group's values are invariant (either today's certificate or closed
        // toolchain/dep items under today's `closed_crates_digest`). Each record's bytes are
        // looked for through the folder (its file; or the store, queued to be sent inline),
        // the code row by its key (substituting a cached opt record — positioned or
        // position-free — when present and its position values resolve cleanly).
        let Lazy { folder, front, store, opt_buf, .. } = &mut *lazy;
        folder.begin();
        let mut whole = true;
        for datum in view.data() {
            whole = whole && folder.ahead(datum.symbol, &datum.record, None, &*front, &**store)?;
        }
        let mut opt_override = None;
        if whole {
            let code = group.code();
            opt_buf.clear();
            if front.opt_record_for(code.symbol, code.key, opt_buf) {
                let mut named = Vec::new_in(alloc);
                if let Some(opt_view) = opt_publication(opt_buf.as_slice(), stands, |target| named.push(target)) {
                    // The certified canonical names already verify the data batch. Preserve its
                    // descriptor setup even when the opt record itself does not use it.
                    if view.named().any(|target| target.0 == descriptor) {
                        named.push(Symbol(descriptor));
                    }
                    let mut opt_vals: AVec<'_, u8> = Vec::new_in(alloc);
                    let want = opt_view.position_slots().checked_mul(4);
                    let vals_ok = if opt_view.position_slots() == 0 {
                        true
                    } else {
                        match front.for_publication(code.symbol.0, opt_buf.as_slice(), false, &mut opt_vals) {
                            Ok(_) => Some(opt_vals.len()) == want,
                            Err(why) => {
                                bstd::error::ignored(why, Ignore::OptTierUp);
                                false
                            }
                        }
                    };
                    if vals_ok {
                        let id = folder.file(opt_buf.as_slice())?;
                        folder.kept(id, Kept::Unkept, &mut **store)?;
                        front.opt_selected(code.symbol);
                        opt_override = Some(OptOverride { record: id, values: opt_vals, named });
                    }
                }
            }
            if opt_override.is_none() {
                whole = folder.ahead(code.symbol, &code.record, Some(code.key), &*front, &**store)?;
            }
        }
        if !whole {
            // What this group queued is dropped as not sent.
            folder.begin();
            continue;
        }
        // The group's bytes on the wire before any frame names them (the one writer's).
        needs.send(folder.take(), out)?;
        for datum in view.data() {
            on.insert(datum.symbol.0);
        }
        with alloc = alloc {
            kept.push(group);
            record_overrides.push(opt_override);
        }
    }
    needs.place_ahead_with_records(kept.as_slice(), record_overrides.as_slice(), out)?;
    lazy.placed(kept.as_slice());
    Ok(())
}

/// What a symbol is to this run once met (finding 9); a symbol not in [`Needs::met`] is met
/// by no need and no record: neither declared nor asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Met {
    /// Declared through `Slot` (a record's target, or the personality routine) and not
    /// answered yet: a need of it resolves it.
    Declared(Slot),
    /// Resolved, or placed from today's start list: published through `slot`. `key` carries the
    /// canonical `-O0` [`CodeKey`] when known so O(1) Tier-1 opt tier-up lookup never scans `first`.
    Published { slot: Slot, record: RecordId, key: Option<CodeKey> },
    /// Resolved to nothing: every need of it is `Failed`. `slot`: its slot when one was
    /// declared (a record's target that no record answers), none when only a need named it.
    Unknown { slot: Option<Slot> },
}

impl Met {
    fn slot(self) -> Option<Slot> {
        match self {
            Met::Declared(slot) | Met::Published { slot, .. } => Some(slot),
            Met::Unknown { slot } => slot,
        }
    }
}

/// A batch of static/vtable datums sent on the wire for an unsolicited speculative publish that
/// has not yet been emitted into `Needs::first`. Pulled in automatically (in wire topological
/// order) if any actually-executed function names one of its statics (Rule 74/76).
struct SpecBatch<'a> {
    data: AVec<'a, Datum>,
    named: AVec<'a, Symbol>,
}

/// Deferred start-list group for a [`SpeculatedSym`] published unsolicited to the child: promoted
/// into `Needs::first` ONLY if [`Needs::mark_executed`] proves the child actually called it
/// (`Up::Need` or non-zero `TierUpUp::Heat`).
struct SpecGroup<'a> {
    row: Row,
    named: AVec<'a, Symbol>,
}

/// The parent's slot bookkeeping (the module's doc): every symbol met, the slots numbered, the
/// pairs not yet told, and the first-answer order the next start list is.
pub(crate) struct Needs<'a> {
    /// Each symbol met, by its bytes; at most [`MOST_SLOTS`] (rule 18, checked at each insert).
    met: ByHash<[u8; 32], Met, Alloc<'a>>,
    /// Each declared slot's symbol, by slot: slots are dense, in the order they were numbered.
    slots: AVec<'a, Symbol>,
    /// Pairs numbered and not yet told: one `Declare` before the next `Publish`.
    pairs: AVec<'a, Declared>,
    /// The first answers with a record, in order, up to the start list's cap (the window).
    first: start_list::Rows<'a>,
    /// The statics on the child (each in a `Data` sent), by symbol.
    sent: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// Statics already emitted into `self.first` (`start_list`), so executed functions that share
    /// a static previously sent for an unexecuted speculative publish still emit a self-contained
    /// `start_list`.
    first_sent: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// Wire datum batches sent for speculative publishes, indexed by wire order.
    spec_batches: AVec<'a, SpecBatch<'a>>,
    /// Maps each static symbol sent in a speculative batch to its `spec_batches` index.
    spec_datum_batch: ByHash<[u8; 32], usize, Alloc<'a>>,
    /// Unsolicited speculative publishes not yet proven executed by the child.
    speculated: ByHash<[u8; 32], SpecGroup<'a>, Alloc<'a>>,
    /// The records published, by id: every static each names was on the child before
    /// it, so publishing one again needs nothing more.
    cleared: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// The current run's values for records carrying source positions, kept until its last
    /// need so a repeat publication sends the same values. These groups cannot be replayed.
    positioned: ByHash<[u8; 32], AVec<'a, u8>, Alloc<'a>>,
    /// The data of the `Data` at hand (those not sent before), reused.
    batch: AVec<'a, Datum>,
    /// The next message's id.
    next_id: u64,
    /// A `Publish` (or `Positioned`) was written: no program-defined C name may be declared
    /// after it ([`Needs::declare_c_defined`]).
    published: bool,
    /// The start list's window closed: a first answer's group did not fit under its cap, so no
    /// later answer (which may stand on that group's statics) is kept.
    closed: bool,
    /// A placed group's data and names, gathered from its rows ([`Needs::place_ahead`]), reused.
    group_data: AVec<'a, Datum>,
    group_named: AVec<'a, Symbol>,
    /// The placed groups' slots, in the list's order ([`Needs::place_ahead`]), reused.
    group_slots: AVec<'a, Slot>,
    alloc: Alloc<'a>,
    /// The start list's count ([`StartTally`]): code rows and datum rows placed, first answers,
    /// symbols asked of the resolver.
    placed: usize,
    placed_data: usize,
    /// Positioned groups placed from today's list, their values the list's.
    placed_positioned: usize,
    answered: usize,
    resolved: usize,
    /// Where the program struck, as its crash handler told it (`Up::Fault`): the first one
    /// read, said by name once the program has ended (run_fault.rs).
    fault: Option<blaze_launch::wire::fault::Fault>,
    /// Native library armed for lazy mid-run delivery (`arm_lazy_native`): sent at most once,
    /// before the first impure/foreign record or datum (or warm impure pre-publish batch).
    pending_native: Option<(RecordId, &'a [Symbol])>,
}

/// What a `Publish` stands on ([`Needs::publish`]): how the statics its record names are on the
/// child before it.
#[derive(Clone, Copy)]
enum Stands<'n> {
    /// A record answered now, or a start-list group placed (its rows hold the same two lists,
    /// as the run that wrote it sent them): `data` (its datums and theirs, each sent in one
    /// `Data` before it unless sent already) and `named`, every static the record and those
    /// datums name: each must be on the child once `data` is, or the publish is refused by name.
    Answered { named: &'n [Symbol], data: &'n [Datum] },
    /// A record published before in this run: what it names went then.
    Again,
}

impl<'a> Needs<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Needs<'a> {
        Needs {
            met: ByHash::new_in(alloc),
            slots: Vec::new_in(alloc),
            pairs: Vec::new_in(alloc),
            first: start_list::Rows::new_in(alloc),
            sent: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            first_sent: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            spec_batches: Vec::new_in(alloc),
            spec_datum_batch: ByHash::new_in(alloc),
            speculated: ByHash::new_in(alloc),
            cleared: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            positioned: ByHash::new_in(alloc),
            batch: Vec::new_in(alloc),
            next_id: 0,
            published: false,
            closed: false,
            group_data: Vec::new_in(alloc),
            group_named: Vec::new_in(alloc),
            group_slots: Vec::new_in(alloc),
            alloc,
            placed: 0,
            placed_data: 0,
            placed_positioned: 0,
            answered: 0,
            resolved: 0,
            fault: None,
            pending_native: None,
        }
    }

    /// Where the program struck, when its crash handler told the parent (the first report).
    pub(crate) fn fault(&self) -> Option<blaze_launch::wire::fault::Fault> {
        self.fault
    }

    /// Visits every currently published `(symbol, wire_slot, record_id)` in deterministic slot order.
    pub(crate) fn for_each_published(&self, mut f: impl FnMut([u8; 32], Slot, RecordId)) {
        for sym in self.slots.iter() {
            if let Some(Met::Published { slot, record, .. }) = self.met.get(&sym.0) {
                f(sym.0, *slot, *record);
            }
        }
    }

    /// The start list's line of the closing count: what was placed, answered and asked, with
    /// `built` (the resolver's: whether the front end was built, and for what) and `held` (what
    /// the list was at the start).
    pub(crate) fn start_tally(&self, built: Built, held: ListHeld) -> StartTally {
        StartTally { placed: self.placed, answered: self.answered, data: self.placed_data, positioned: self.placed_positioned, resolved: self.resolved, built, held }
    }

    /// THE ONE WRITER OF `Publish` (rule 76; run.md, "Statics in the run"): the pairs not yet
    /// told in one `Declare`, then what the record stands on ([`Stands`]): the data not sent
    /// yet in one `Data` (a cycle of statics is one batch: the child gives every datum of a
    /// batch its room before it fills any), each static the record or a datum names checked to
    /// be on the child, and only then `slot`'s `Publish` of `record`. A static named and never
    /// sent is refused by name, before any `Publish`: the child would stop on it
    /// (run_mode.rs `StaticNotTold`).
    fn publish<A: Allocator>(&mut self, slot: Slot, record: RecordId, stands: Stands<'_>, out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        self.declare(out)?;
        match stands {
            Stands::Answered { named, data } => {
                self.batch.clear();
                for datum in data {
                    if self.sent.insert(datum.symbol.0) {
                        self.batch.push(*datum);
                    }
                }
                if !self.batch.is_empty() {
                    let id = self.id();
                    Down::Data { data: List::of(self.batch.as_slice()) }.encode(id, out)?;
                }
                // The thread-local descriptor is the child's own (its key and root are facts of
                // that process): named once, with the key's destructor, before the first record
                // naming it (wire/thread_locals.rs). Each thread-local's template went in `data`.
                let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
                if named.iter().any(|it| it.0 == descriptor) && self.sent.insert(descriptor) {
                    let id = self.id();
                    let ender = Symbol(blaze_ladder::tls_index::tls_ender_symbol().0);
                    Down::ThreadLocals { descriptor: Symbol(descriptor), ender }.encode(id, out)?;
                }
                for static_ in named {
                    if !self.sent.contains(&static_.0) {
                        let instance = self.slots.get(slot.0 as usize).map(|s| s.0);
                        let touches_tls = named.iter().any(|it| it.0 == descriptor);
                        return Err(ParentError::StaticUnsent { record: record.0, symbol: static_.0, instance, touches_tls });
                    }
                }
                self.cleared.insert(record.0);
            }
            Stands::Again => {
                if !self.cleared.contains(&record.0) {
                    return Err(ParentError::NotCleared { record: record.0 });
                }
            }
        }
        let id = self.id();
        self.published = true;
        match self.positioned.get(&record.0) {
            Some(values) => Down::Positioned { slot, tier: Tier::Zero, record, values: values.as_slice() },
            None => Down::Publish { slot, tier: Tier::Zero, record },
        }.encode(id, out)?;
        Ok(())
    }

    /// Wire output buffer type shared with `Down::encode` and `run.send`.
    /// THE ONE WRITER OF `Bytes` (run schema 6, blaze-launch wire/bytes.rs): each record
    /// `sent` carries, whole, in consecutive parts of at most `BYTES_PART_MOST`, BEFORE any
    /// frame that names it (the folder hands them over first: [`Folder::take`]). Each record in
    /// `sent` is 1 byte to `BYTES_RECORD_MOST` long (run_bytes.rs refuses any other by name), so
    /// every part has the shape the child's decode takes; the child checks the rest (the order,
    /// the sum, the digest) and refuses a breach by name.
    pub(crate) fn send<A: Allocator>(&mut self, sent: Sent<'_>, out: &mut WireOut<A>) -> Result<(), ParentError> {
        for (record, bytes) in sent.each() {
            self.send_one(record, bytes, out)?;
        }
        Ok(())
    }

    fn send_one<A: Allocator>(&mut self, record: RecordId, bytes: &[u8], out: &mut WireOut<A>) -> Result<(), ParentError> {
        let total = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        let chunk = usize::try_from(BYTES_PART_MOST).unwrap_or(usize::MAX);
        let mut at = 0u64;
        for part in bytes.chunks(chunk) {
            let id = self.id();
            Down::Bytes { record, at, total, part }.encode(id, out)?;
            at += u64::try_from(part.len()).unwrap_or(u64::MAX);
        }
        Ok(())
    }

    /// Whether `symbol` has already been published (or settled unknown) for this child.
    pub(crate) fn is_settled(&self, symbol: &Symbol) -> bool {
        matches!(self.met.get(&symbol.0), Some(Met::Published { .. } | Met::Unknown { .. }))
    }

    /// O(1) lookup of `(Slot, CodeKey)` for a published symbol (used by Tier-1 opt tier-up and
    /// proactive PGO promotion without scanning `self.first`).
    pub(crate) fn symbol_slot_key(&self, symbol: &[u8; 32]) -> Option<(Slot, CodeKey)> {
        match self.met.get(symbol).copied() {
            Some(Met::Published { slot, key: Some(key), .. }) => Some((slot, key)),
            _ => None,
        }
    }

    /// O(1) lookup of the currently published [`RecordId`] for `symbol`, if published.
    pub(crate) fn published_record(&self, symbol: &[u8; 32]) -> Option<RecordId> {
        match self.met.get(symbol).copied() {
            Some(Met::Published { record, .. }) => Some(record),
            _ => None,
        }
    }

    /// O(1) lookup of the [`Symbol`] numbered for `slot`, if declared.
    pub(crate) fn slot_symbol(&self, slot: Slot) -> Option<Symbol> {
        self.slots.get(slot.0 as usize).copied()
    }

    /// Resolves `need` (`Needed::Symbol` or `Needed::Slot`) to its [`Symbol`], refusing an
    /// undeclared slot by name.
    pub(crate) fn decode_symbol(&self, need: Needed) -> Result<Symbol, ParentError> {
        match need {
            Needed::Symbol(symbol) => Ok(symbol),
            Needed::Slot(slot) => self
                .slots
                .get(slot.0 as usize)
                .copied()
                .ok_or_else(|| ParentError::UndeclaredSlot { slot: slot.0 }),
        }
    }

    /// Non-blocking O(1) fast path: answers `need` onto `out` when its symbol is already
    /// `Published` or `Unknown` without touching the resolver. Returns `Ok(true)` if answered,
    /// `Ok(false)` if still unresolved. Promotes a previously unsolicited speculative publish to
    /// executed so it enters `self.first` (`start_list`).
    pub(crate) fn try_answer_settled<A: Allocator>(&mut self, need: Needed, out: &mut std::vec::Vec<u8, A>) -> Result<bool, ParentError> {
        let symbol = self.decode_symbol(need)?;
        match self.met.get(&symbol.0).copied() {
            Some(Met::Published { slot, record, .. }) => {
                self.mark_executed(ExecutedSym(symbol))?;
                self.publish(slot, record, Stands::Again, out).map(|()| true)
            }
            Some(Met::Unknown { .. }) => self.failed(need, out).map(|()| true),
            Some(Met::Declared(_)) | None => Ok(false),
        }
    }

    /// Promotes a previously unsolicited speculative publish (`SpeculatedSym`) into
    /// `self.first` (`start_list`) once the child actually demanded it (`Up::Need`) or reported
    /// non-zero execution heat (`TierUpUp::Heat` / `TierUpUp::Request`). Returns `Ok(true)` if
    /// `sym` was promoted from the speculative set, `Ok(false)` if it was already recorded or
    /// not speculated.
    pub(crate) fn mark_executed(&mut self, sym: ExecutedSym) -> Result<bool, ParentError> {
        let Some(group) = self.speculated.remove(&sym.0.0) else {
            return Ok(false);
        };
        self.resolved += 1;
        self.record_first_answer_with_deps(group.row, &[], group.named.as_slice())?;
        Ok(true)
    }

    /// Returns `true` when `symbol` was published AND proven executed (placed from prior
    /// `start_list`/`BZBI01`, demanded via `Up::Need`, or promoted via `mark_executed`), rather
    /// than remaining an uncalled unsolicited speculative publish.
    pub(crate) fn is_executed(&self, symbol: &[u8; 32]) -> bool {
        matches!(self.met.get(symbol), Some(Met::Published { .. })) && !self.speculated.contains_key(symbol)
    }

    /// Records the first `Up::Fault` received from the child's crash handler.
    pub(crate) fn record_fault(&mut self, fault: blaze_launch::wire::fault::Fault) {
        if self.fault.is_none() {
            self.fault = Some(fault);
        }
    }

    /// Answers `need` with `Down::Failed { why: Failure::Overran { bound } }` when its compile
    /// exceeded `JitConfig::demand_bound` (Rule 18).
    pub(crate) fn fail_overran<A: Allocator>(
        &mut self,
        need: Needed,
        bound: blaze_run::Nanos,
        out: &mut std::vec::Vec<u8, A>,
    ) -> Result<(), ParentError> {
        let id = self.id();
        Down::Failed { need, why: Failure::Overran { bound: bound.0 } }.encode(id, out)?;
        Ok(())
    }

    /// Publishes one already-resolved record proactively into `out` (batch pre-publishing for
    /// `blaze test` suites): frames inline `inline_bytes` first, records any source-position
    /// `values`, declares `symbol` and every callee in `declares`, enters `Met::Published`, and
    /// emits `Data`/`ThreadLocals`/`Publish`/`Positioned` through the one writer ([`Self::publish`]).
    /// Returns `Ok(false)` without emitting anything if `symbol` is already settled.
    #[expect(clippy::too_many_arguments, reason = "each slice is one pre-resolved part of a publication")]
    pub(crate) fn publish_precomputed<A: Allocator>(
        &mut self,
        symbol: Symbol,
        record: RecordId,
        declares: &[Symbol],
        data: &[Datum],
        named: &[Symbol],
        values: &[u8],
        inline_bytes: &[(RecordId, &[u8])],
        out: &mut WireOut<A>,
    ) -> Result<bool, ParentError> {
        if self.is_settled(&symbol) {
            return Ok(false);
        }
        for &(rec, bytes) in inline_bytes {
            self.send_one(rec, bytes, out)?;
        }
        if !values.is_empty() {
            self.positioned.insert(record.0, Vec::from_slice_in(values, self.alloc));
        }
        let slot = self.slot_of(symbol)?;
        for &each in declares {
            self.slot_of(each)?;
        }
        self.enter(symbol, Met::Published { slot, record, key: None })?;
        self.publish(slot, record, Stands::Answered { named, data }, out)?;
        self.placed += 1;
        self.placed_data += self.batch.len();
        Ok(true)
    }

    /// THE ORDER OF C NAMES (D175): every C name the program itself defines (a C unit's global
    /// function, a Rust item exported under its C name), each by its `Symbol::of_name`, given
    /// its slot and told in one `Declare` BEFORE the first `Publish`. The child resolves a
    /// record's C name to a declared slot before its strategy (run_mode/bind.rs), so a name the
    /// program defines is never bound to the process's or the table's definition. After a
    /// `Publish` it is refused ([`ParentError::CDefinedLate`]); the child refuses the converse
    /// (a declaration of a name it already bound: run_mode.rs `DefinedAfterBound`). A C name
    /// the program defines as DATA has no slot: it goes in the first record's `Data` as any
    /// static does, under the same symbol.
    #[expect(dead_code, reason = "D175: called once the front end registers the program's own C names (the checker's writer's item), before `ahead_of`")]
    pub(crate) fn declare_c_defined<A: Allocator>(&mut self, functions: &[Symbol], out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        if let Some(first) = functions.first()
            && self.published
        {
            return Err(ParentError::CDefinedLate { symbol: first.0 });
        }
        for &symbol in functions {
            self.slot_of(symbol)?;
        }
        self.declare(out)
    }

    fn id(&mut self) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    /// This run's first answers with a record, in order, each as its group (its data sent, the
    /// statics it names, its code row; at most the start list's cap): the rows of the list
    /// written at exit.
    pub(crate) fn first(&self) -> &start_list::Rows<'a> {
        &self.first
    }

    /// `symbol` entered as `met`: a symbol not met before counts against [`MOST_SLOTS`].
    fn enter(&mut self, symbol: Symbol, met: Met) -> Result<(), ParentError> {
        if !self.met.contains_key(&symbol.0) && self.met.len() >= MOST_SLOTS as usize {
            return Err(ParentError::Full);
        }
        self.met.insert(symbol.0, met);
        Ok(())
    }

    /// `symbol`'s slot: its own, or the next one numbered, its pair kept for the next `Declare`.
    fn slot_of(&mut self, symbol: Symbol) -> Result<Slot, ParentError> {
        let met = self.met.get(&symbol.0).copied();
        if let Some(slot) = met.and_then(Met::slot) {
            return Ok(slot);
        }
        let number = u32::try_from(self.slots.len()).map_err(|_| ParentError::Full)?;
        if number >= MOST_SLOTS {
            return Err(ParentError::Full);
        }
        let slot = Slot(number);
        // Unknown before it was declared stays unknown, now through its slot.
        let entered = match met {
            Some(Met::Unknown { .. }) => Met::Unknown { slot: Some(slot) },
            Some(Met::Declared(_) | Met::Published { .. }) | None => Met::Declared(slot),
        };
        self.enter(symbol, entered)?;
        self.slots.push(symbol);
        self.pairs.push(Declared { symbol, slot });
        Ok(slot)
    }

    /// `symbol` resolved to nothing: its slot kept, when it has one.
    fn settle_unknown(&mut self, symbol: Symbol) -> Result<(), ParentError> {
        let slot = self.met.get(&symbol.0).copied().and_then(Met::slot);
        self.enter(symbol, Met::Unknown { slot })
    }

    /// A record answered for the first time, just published: a group of the next start list
    /// while the window is open, the data its `Publish` stood on as sent now (the batch: each
    /// datum once, in the group of its first namer) and `named`, then its row. The window
    /// closes at the first group that does not fit under the cap: no later answer is kept (it
    /// may stand on that group's statics), and nothing fails.
    fn first_answer(&mut self, row: Row, named: &[Symbol]) -> Result<(), ParentError> {
        let direct_data = core::mem::replace(&mut self.batch, Vec::new_in(self.alloc));
        let res = self.record_first_answer_with_deps(row, direct_data.as_slice(), named);
        self.batch = direct_data;
        res
    }

    /// Commits one executed group to `self.first`, pulling in any speculative wire datum batches
    /// needed to satisfy `direct_named` (and their transitive static dependencies) in wire
    /// topological order so `start_list` stays 100% self-contained without ever adding uncalled
    /// speculative functions.
    fn record_first_answer_with_deps(
        &mut self,
        row: Row,
        direct_data: &[Datum],
        direct_named: &[Symbol],
    ) -> Result<(), ParentError> {
        self.answered += 1;
        if self.closed {
            return Ok(());
        }
        let mut pull_batches: AVec<'_, usize> = Vec::new_in(self.alloc);
        if !self.spec_datum_batch.is_empty() {
            let mut work: AVec<'_, Symbol> = Vec::with_capacity_in(direct_named.len(), self.alloc);
            work.extend_from_slice(direct_named);
            let mut wi = 0usize;
            while wi < work.len() {
                let sym = work[wi];
                wi += 1;
                if self.first_sent.contains(&sym.0) {
                    continue;
                }
                if let Some(&batch_idx) = self.spec_datum_batch.get(&sym.0)
                    && !pull_batches.contains(&batch_idx)
                {
                    pull_batches.push(batch_idx);
                    for &dep in self.spec_batches[batch_idx].named.iter() {
                        work.push(dep);
                    }
                }
            }
            pull_batches.sort_unstable();
        }
        let values: &[u8] = self.positioned.get(&row.record.0).map_or(&[], |values| values.as_slice());
        if pull_batches.is_empty() {
            let mut filtered_data: AVec<'_, Datum> = Vec::with_capacity_in(direct_data.len(), self.alloc);
            for &datum in direct_data {
                if !self.first_sent.contains(&datum.symbol.0) {
                    filtered_data.push(datum);
                }
            }
            if !self.first.fits(start_list::Rows::group_rows(filtered_data.len(), direct_named.len(), values.len())) {
                self.closed = true;
                return Ok(());
            }
            for &datum in filtered_data.iter() {
                self.first_sent.insert(datum.symbol.0);
            }
            let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
            if direct_named.iter().any(|it| it.0 == descriptor) {
                self.first_sent.insert(descriptor);
            }
            return self
                .first
                .push_answer(filtered_data.as_slice(), direct_named, values, row)
                .map_err(ParentError::StartList);
        }
        let mut combined_data: AVec<'_, Datum> = Vec::new_in(self.alloc);
        let mut seen_in_batch: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc: self.alloc, capacity: None });
        let mut combined_named: AVec<'_, Symbol> = Vec::with_capacity_in(direct_named.len(), self.alloc);
        combined_named.extend_from_slice(direct_named);
        for &batch_idx in pull_batches.iter() {
            for &datum in self.spec_batches[batch_idx].data.iter() {
                if !self.first_sent.contains(&datum.symbol.0) && seen_in_batch.insert(datum.symbol.0) {
                    combined_data.push(datum);
                }
            }
            combined_named.extend_from_slice(self.spec_batches[batch_idx].named.as_slice());
        }
        for &datum in direct_data {
            if !self.first_sent.contains(&datum.symbol.0) && seen_in_batch.insert(datum.symbol.0) {
                combined_data.push(datum);
            }
        }
        combined_named.sort_unstable();
        combined_named.dedup();
        if !self.first.fits(start_list::Rows::group_rows(combined_data.len(), combined_named.len(), values.len())) {
            self.closed = true;
            return Ok(());
        }
        for &datum in combined_data.iter() {
            self.first_sent.insert(datum.symbol.0);
        }
        let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
        if combined_named.iter().any(|it| it.0 == descriptor) {
            self.first_sent.insert(descriptor);
        }
        self.first
            .push_answer(combined_data.as_slice(), combined_named.as_slice(), values, row)
            .map_err(ParentError::StartList)
    }

    /// The pairs numbered since the last `Declare`, told in one.
    fn declare<A: Allocator>(&mut self, out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        if self.pairs.is_empty() {
            return Ok(());
        }
        let id = self.id();
        Down::Declare { pairs: List::of(self.pairs.as_slice()) }.encode(id, out)?;
        self.pairs.clear();
        Ok(())
    }

    /// The program's native library `library` told as the run's FIRST frame (blaze-launch
    /// wire/run.rs `Down::Native`, its one rule): each Rust word's symbol, in word order, given
    /// its slot (pair i fills word i), in one `Native` instead of a `Declare`. Each symbol is met
    /// as declared, so the C's first call of a word is a need of it like any. Before any slot
    /// is numbered (the personality's and today's list's come after), else
    /// [`ParentError::NativeLate`]. A run whose image holds no native code never calls it.
    pub(crate) fn tell_native<A: Allocator>(&mut self, library: RecordId, words: &[Symbol], out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        if !self.slots.is_empty() {
            return Err(ParentError::NativeLate { slots: self.slots.len() });
        }
        // Each numbered here is a pair not yet told (`slot_of`), in word order: none was before.
        for &symbol in words {
            self.slot_of(symbol)?;
        }
        let id = self.id();
        Down::Native { library, words: List::of(self.pairs.as_slice()) }.encode(id, out)?;
        // Told in the `Native`: not again in the next `Declare`.
        self.pairs.clear();
        Ok(())
    }

    /// Arms a lazy native library to be delivered on demand ([`Self::flush_pending_native`])
    /// before the first foreign/impure publication, instead of eagerly at start.
    pub(crate) fn arm_lazy_native(&mut self, library: RecordId, words: &'a [Symbol]) {
        self.pending_native = Some((library, words));
    }

    /// Sends `Down::Native` lazily mid-run (after slots have already been numbered) before
    /// publishing a foreign record or datum. Flushes any pending `Declare` pairs first, assigns
    /// or reuses each word's slot in word order, and encodes `Down::Native` carrying all
    /// `words.len()` pairs. Any newly numbered word slots are declared by `Down::Native` itself.
    pub(crate) fn tell_native_lazy<A: Allocator>(
        &mut self,
        library: RecordId,
        words: &[Symbol],
        out: &mut WireOut<A>,
    ) -> Result<(), ParentError> {
        self.declare(out)?;
        let mut all = with alloc = self.alloc { CapScratch::with_capacity(words.len()) };
        for &symbol in words {
            let slot = self.slot_of(symbol)?;
            with alloc = self.alloc {
                all.push(Declared { symbol, slot });
            }
        }
        let id = self.id();
        Down::Native { library, words: List::of(all.as_slice()) }.encode(id, out)?;
        // Newly numbered word slots were declared in `Down::Native`: not again in the next `Declare`.
        self.pairs.clear();
        Ok(())
    }

    /// Sends the armed lazy native library if not yet sent; a no-op once sent or when unarmed.
    pub(crate) fn flush_pending_native<A: Allocator>(&mut self, out: &mut WireOut<A>) -> Result<(), ParentError> {
        let Some((library, words)) = self.pending_native.take() else {
            return Ok(());
        };
        self.tell_native_lazy(library, words, out)
    }

    /// The program's personality routine named before anything is published (UNWIND.md 3.3,
    /// piece P3; blaze-launch wire/personality.rs): its symbol's slot numbered and told in a
    /// `Declare`, then `Down::Personality` naming that slot, once. The symbol is NOT resolved:
    /// its record is made at the routine's first call (the first throw), like any fn's, through
    /// the slot's thunk. `None` (built `panic = "abort"`) sends nothing.
    pub(crate) fn name_personality<A: Allocator>(&mut self, personality: Option<CodeSymbol>, out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        let Some(symbol) = personality else { return Ok(()) };
        let slot = self.slot_of(Symbol(symbol.0))?;
        self.declare(out)?;
        let id = self.id();
        Down::Personality { slot }.encode(id, out)?;
        Ok(())
    }

    /// Today's start list placed before any need is read (run.md D124: "its rows are published
    /// as they are before `Begin`, nothing keyed or looked up"): every code row's slot told in
    /// one `Declare`, then each group in the list's order as its run sent it, through the one
    /// writer ([`Needs::publish`] with the group's data and names: its data not on the child
    /// yet in one `Data`, the descriptor told if it names it, each static it names checked on
    /// the child, then its `Publish`); each group is this run's first answer of its symbol, so a
    /// need of it later resolves nothing. `groups` are the groups kept whole ([`ahead_of`]),
    /// each whole by its type (a group always ends in its code row).
    pub(crate) fn place_ahead<A: Allocator>(&mut self, groups: &[TodayGroup<'_>], out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        self.place_ahead_with_records(groups, &[], out)
    }

    /// Like [`Self::place_ahead`], publishing `record_overrides[i]` (e.g. a CAS-loaded opt
    /// `CodeRecord` with its own resolved position values) on the wire and in `self.met` when
    /// `Some`, while recording the canonical `-O0` `Row` and `-O0` position values into
    /// `self.first` so the persisted `start_list` stays canonical.
    fn place_ahead_with_records<A: Allocator>(
        &mut self,
        groups: &[TodayGroup<'_>],
        record_overrides: &[Option<OptOverride<'_>>],
        out: &mut std::vec::Vec<u8, A>,
    ) -> Result<(), ParentError> {
        self.group_slots.clear();
        for (i, group) in groups.iter().enumerate() {
            let row = group.code();
            let publish_record = record_overrides.get(i).and_then(Option::as_ref).map_or(row.record, |opt| opt.record);
            let slot = self.slot_of(row.symbol)?;
            self.enter(row.symbol, Met::Published { slot, record: publish_record, key: Some(row.key) })?;
            self.group_slots.push(slot);
        }
        self.declare(out)?;
        let slots = core::mem::replace(&mut self.group_slots, Vec::new_in(self.alloc));
        for (i, (group, slot)) in groups.iter().zip(slots.iter().copied()).enumerate() {
            let (view, row) = (group.view(), group.code());
            let override_entry = record_overrides.get(i).and_then(Option::as_ref);
            let record = override_entry.map_or(row.record, |opt| opt.record);
            self.group_data.clear();
            self.group_data.extend(view.data());
            self.group_named.clear();
            self.group_named.extend(view.named());
            // A positioned group: keep canonical `-O0` values under `row.record.0` for `first_answer`,
            // and store opt's own resolved position values under `record.0` when overridden.
            if view.values().next().is_some() {
                let mut values: AVec<'a, u8> = Vec::new_in(self.alloc);
                for chunk in view.values() {
                    values.extend_from_slice(chunk);
                }
                self.positioned.insert(row.record.0, values);
                if record == row.record {
                    self.placed_positioned += 1;
                }
            }
            if let Some(opt) = override_entry
                && !opt.values.is_empty()
            {
                self.positioned.insert(opt.record.0, Vec::from_slice_in(opt.values.as_slice(), self.alloc));
                self.placed_positioned += 1;
            }
            // The group's two lists out of `self` while the one writer borrows it, then back.
            let data = core::mem::replace(&mut self.group_data, Vec::new_in(self.alloc));
            let named = core::mem::replace(&mut self.group_named, Vec::new_in(self.alloc));
            let wire_named = override_entry.map_or(named.as_slice(), |opt| opt.named.as_slice());
            let placed = self.publish(slot, record, Stands::Answered { named: wire_named, data: data.as_slice() }, out).and_then(|()| self.first_answer(row, named.as_slice()));
            self.placed += 1;
            self.placed_data += data.len();
            self.group_data = data;
            self.group_named = named;
            if let Err(why) = placed {
                self.group_slots = slots;
                return Err(why);
            }
        }
        self.group_slots = slots;
        Ok(())
    }

    /// Synchronizes parent slot, static, and start-list bookkeeping with a `WarmBootImage`
    /// (`BZBI01`) that the child maps via `BLAZE_LAUNCH_IMAGE` and verifies against the CAS
    /// digest in its filename. All image slots `0..slot_count` are registered as already declared on the
    /// child (bound slots as `Met::Published`, stubbed slots as `Met::Declared`), all image
    /// statics (including `tls_desc_symbol` when present) are marked sent, and `groups` are
    /// recorded into `self.first` so the start list written at exit stays complete.
    pub(crate) fn load_boot_image(
        &mut self,
        view: &crate::boot_image::ImageView<'_>,
        groups: &[TodayGroup<'_>],
    ) -> Result<(), ParentError> {
        self.load_boot_image_head(view)?;
        // Record the pre-loaded groups into `self.first` and tallies so `start_list` written at
        // exit and the profile counts match `place_ahead` identically.
        for group in groups {
            let (gview, row) = (group.view(), group.code());
            if let Some(Met::Published { key, .. }) = self.met.get_mut(&row.symbol.0) {
                *key = Some(row.key);
            }
            self.batch.clear();
            for datum in gview.data() {
                self.batch.push(datum);
            }
            self.group_named.clear();
            self.group_named.extend(gview.named());
            if gview.values().next().is_some() {
                let mut values: AVec<'a, u8> = Vec::new_in(self.alloc);
                for chunk in gview.values() {
                    values.extend_from_slice(chunk);
                }
                self.positioned.insert(row.record.0, values);
                self.placed_positioned += 1;
            }
            let named = core::mem::replace(&mut self.group_named, Vec::new_in(self.alloc));
            let res = self.first_answer(row, named.as_slice());
            self.group_named = named;
            res?;
            self.placed += 1;
            self.placed_data += gview.data().len();
        }
        Ok(())
    }

    /// Variant of [`Self::load_boot_image`] taking [`start_list::Group`] items (used when a
    /// `BZBI01` slab combines `Held::Other` closed groups with unchanged workspace overlay groups).
    pub(crate) fn load_boot_image_groups<'g>(
        &mut self,
        view: &crate::boot_image::ImageView<'_>,
        groups: impl Iterator<Item = start_list::Group<'g>>,
    ) -> Result<(), ParentError> {
        self.load_boot_image_head(view)?;
        for group in groups {
            if let Some(Met::Published { key, .. }) = self.met.get_mut(&group.code.symbol.0) {
                *key = Some(group.code.key);
            }
            self.batch.clear();
            self.batch.extend_from_slice(group.data);
            self.group_named.clear();
            self.group_named.extend_from_slice(group.named);
            if !group.values.is_empty() {
                let values = Vec::from_slice_in(group.values, self.alloc);
                self.positioned.insert(group.code.record.0, values);
                self.placed_positioned += 1;
            }
            let named = core::mem::replace(&mut self.group_named, Vec::new_in(self.alloc));
            let res = self.first_answer(group.code, named.as_slice());
            self.group_named = named;
            res?;
            self.placed += 1;
            self.placed_data += group.data.len();
        }
        Ok(())
    }

    pub(crate) fn load_boot_image_head(&mut self, view: &crate::boot_image::ImageView<'_>) -> Result<(), ParentError> {
        let slot_count = view.slot_count();
        for i in 0..slot_count {
            let entry = view.slot(i);
            let sym = Symbol(entry.symbol);
            let slot = Slot(u32::try_from(i).map_err(|_| ParentError::Full)?);
            if slot.0 >= MOST_SLOTS {
                return Err(ParentError::Full);
            }
            self.slots.push(sym);
            let met = if entry.code_off != crate::boot_image::NONE_U32 {
                let record = RecordId(entry.record_id);
                self.cleared.insert(record.0);
                self.published = true;
                Met::Published { slot, record, key: None }
            } else {
                Met::Declared(slot)
            };
            self.enter(sym, met)?;
        }
        for i in 0..view.static_count() {
            match view.static_entry(i) {
                Ok(st) => {
                    self.sent.insert(st.symbol);
                }
                Err(why) => bstd::error::ignored(why, Ignore::BootImageStaticEntry),
            }
        }
        Ok(())
    }

    /// Every whole frame at the start of `inbox` answered onto the end of `out`, asking
    /// `resolve` for each symbol not resolved yet: the bytes taken (the rest is a frame not all
    /// here yet). Each frame takes at least its 4-byte length, so the loop ends. A need the
    /// resolver answers [`Resolved::Waiting`] stops the loop at its frame, not taken: the caller
    /// serves the rest again once the code came (D194).
    pub(crate) fn serve<R: Resolve + ?Sized, A: Allocator>(&mut self, resolve: &mut R, inbox: &[u8], out: &mut std::vec::Vec<u8, A>) -> Result<usize, ParentError> {
        let mut taken = 0;
        while let Some((item, len)) = split(&inbox[taken..])? {
            let (_, up) = Up::decode(item)?;
            match up {
                Up::Need { need, .. } => {
                    let clock = resolve.clock();
                    let began = clock.map(|c| blaze_core::wait::Clock::now(&c));
                    let answered = self.answer(need, resolve, out)?;
                    if let (Some(t0), Some(c)) = (began, clock) {
                        let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
                        resolve.note_need_serve_ns(ns);
                    }
                    if !answered {
                        return Ok(taken);
                    }
                    resolve.note_need_rpc();
                }
                // No ask: nothing answers it; the first is kept to be said by name.
                Up::Fault { fault } => {
                    self.record_fault(fault);
                }
            }
            taken += len;
        }
        Ok(taken)
    }

    /// One need answered onto the end of `out`: `true`; `false` when the resolver answered
    /// [`Resolved::Waiting`], with nothing told and nothing counted (the need is asked again).
    pub(crate) fn answer<R: Resolve + ?Sized, A: Allocator>(&mut self, need: Needed, resolve: &mut R, out: &mut std::vec::Vec<u8, A>) -> Result<bool, ParentError> {
        let symbol = self.decode_symbol(need)?;
        match self.met.get(&symbol.0).copied() {
            Some(Met::Published { slot, record, .. }) => {
                self.mark_executed(ExecutedSym(symbol))?;
                self.publish(slot, record, Stands::Again, out).map(|()| true)
            }
            Some(Met::Unknown { .. }) => self.failed(need, out).map(|()| true),
            Some(Met::Declared(_)) | None => {
                let mut values = Vec::new_in(self.alloc);
                let mut needs_native = false;
                match resolve.publication_with_native(&symbol, &mut values, &mut needs_native)? {
                    Resolved::Waiting => Ok(false),
                    Resolved::Unknown => {
                        self.resolved += 1;
                        self.settle_unknown(symbol)?;
                        self.failed(need, out).map(|()| true)
                    }
                    Resolved::Record { key, record, declares, data, named, sent } => {
                        self.emit_resolved_record(
                            symbol,
                            key,
                            record,
                            declares,
                            data,
                            named,
                            sent,
                            values,
                            needs_native,
                            true,
                            out,
                        )?;
                        let list_record = resolve.last_start_list_record().unwrap_or(record);
                        if list_record != record && !resolve.last_start_list_values().is_empty() {
                            self.positioned.insert(
                                list_record.0,
                                Vec::from_slice_in(resolve.last_start_list_values(), self.alloc),
                            );
                        }
                        let row = Row { symbol, key, record: list_record };
                        if let Some(named) = resolve.last_start_list_named() {
                            self.first_answer(row, named).map(|()| true)
                        } else {
                            self.record_first_answer_named(row).map(|()| true)
                        }
                    }
                }
            }
        }
    }

    /// Proactively publishes `sym` ([`SpeculatedSym`]) onto `out` without a prior `Up::Need` from
    /// the child (for PGO warm-up cache hits and completed speculative Tier-0 compiles).
    /// Non-blocking: returns `Ok(false)` if already `Met::Published`/`Met::Unknown` or still
    /// `Waiting` in `resolve`; otherwise emits wire frames and marks `Met::Published`, stashing
    /// the group in `self.speculated` WITHOUT polluting `self.first` (`start_list`) unless the
    /// child later proves execution via `Up::Need` or `TierUpUp::Heat` ([`Self::mark_executed`]).
    pub(crate) fn publish_unsolicited<R: Resolve + ?Sized, A: Allocator>(
        &mut self,
        sym: SpeculatedSym,
        resolve: &mut R,
        out: &mut std::vec::Vec<u8, A>,
    ) -> Result<bool, ParentError> {
        let symbol = sym.0;
        match self.met.get(&symbol.0).copied() {
            Some(Met::Published { .. } | Met::Unknown { .. }) => Ok(false),
            Some(Met::Declared(_)) | None => {
                let mut values = Vec::new_in(self.alloc);
                let mut needs_native = false;
                match resolve.try_unsolicited_with_native(&symbol, &mut values, &mut needs_native)? {
                    Resolved::Waiting | Resolved::Unknown => Ok(false),
                    Resolved::Record { key, record, declares, data, named, sent } => {
                        self.emit_resolved_record(
                            symbol,
                            key,
                            record,
                            declares,
                            data,
                            named,
                            sent,
                            values,
                            needs_native,
                            false,
                            out,
                        )?;
                        let list_record = resolve.last_start_list_record().unwrap_or(record);
                        if list_record != record && !resolve.last_start_list_values().is_empty() {
                            self.positioned.insert(
                                list_record.0,
                                Vec::from_slice_in(resolve.last_start_list_values(), self.alloc),
                            );
                        }
                        let list_named = resolve.last_start_list_named().unwrap_or(self.group_named.as_slice());
                        if !self.batch.is_empty() {
                            let batch_idx = self.spec_batches.len();
                            let batch_data = Vec::from_slice_in(self.batch.as_slice(), self.alloc);
                            let batch_named = Vec::from_slice_in(list_named, self.alloc);
                            for &datum in batch_data.iter() {
                                self.spec_datum_batch.insert(datum.symbol.0, batch_idx);
                            }
                            self.spec_batches.push(SpecBatch { data: batch_data, named: batch_named });
                        }
                        let spec_named = Vec::from_slice_in(list_named, self.alloc);
                        self.speculated.insert(
                            symbol.0,
                            SpecGroup { row: Row { symbol, key, record: list_record }, named: spec_named },
                        );
                        Ok(true)
                    }
                }
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "one shared writer for Needs::answer and Needs::publish_unsolicited")]
    fn emit_resolved_record<A: Allocator>(
        &mut self,
        symbol: Symbol,
        key: CodeKey,
        record: RecordId,
        declares: &[Symbol],
        data: &[Datum],
        named: &[Symbol],
        sent: Sent<'_>,
        values: AVec<'a, u8>,
        needs_native: bool,
        count_resolved: bool,
        out: &mut std::vec::Vec<u8, A>,
    ) -> Result<(), ParentError> {
        // Lazy native library first: must load before any foreign `Data`/`Publish`.
        if needs_native {
            self.flush_pending_native(out)?;
        }
        // The bytes first: nothing may name a record before its bytes.
        self.send(sent, out)?;
        if count_resolved {
            self.resolved += 1;
        }
        if !values.is_empty() {
            self.positioned.insert(record.0, values);
        }
        let slot = self.slot_of(symbol)?;
        for each in declares {
            self.slot_of(*each)?;
        }
        self.enter(symbol, Met::Published { slot, record, key: Some(key) })?;
        // Published first, so the batch is what this `Publish` stood on; then copy `named` into
        // `self.group_named` so the mutable borrow on `resolve` ends before `last_start_list_record`.
        self.publish(slot, record, Stands::Answered { named, data }, out)?;
        self.group_named.clear();
        self.group_named.extend_from_slice(named);
        Ok(())
    }

    fn record_first_answer_named(&mut self, row: Row) -> Result<(), ParentError> {
        let named_buf = core::mem::replace(&mut self.group_named, Vec::new_in(self.alloc));
        let res = self.first_answer(row, named_buf.as_slice());
        self.group_named = named_buf;
        res
    }

    fn failed<A: Allocator>(&mut self, need: Needed, out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        let id = self.id();
        Down::Failed { need, why: Failure::Unresolved }.encode(id, out)?;
        Ok(())
    }
}

/// Locates the `header_idx`-th natural/irreducible loop-header `Block` (`b > 0`) in RPO order,
/// matching `blaze_emit::opt::misel`'s `LoopHeader` table ordering 1:1 via `blaze_lir::cfg::CfgAnalysis`.
fn find_osr_header_block(
    view: blaze_lir::View<'_>,
    header_idx: usize,
    alloc: Alloc<'_>,
) -> Option<blaze_lir::Block> {
    let cfg = blaze_lir::cfg::CfgAnalysis::build(&view, alloc);
    let loops = cfg.loops(alloc);
    let mut seen = 0usize;
    for &b in cfg.rpo.iter() {
        if b == 0 {
            continue;
        }
        if loops.is_header(b) || loops.is_irreducible(b) {
            if seen == header_idx {
                return Some(blaze_lir::Block(b));
            }
            seen += 1;
        }
    }
    None
}

/// Compiles a mid-loop OSR entry variant for `header` (`0..fast_view.loops()`) of a running fast
/// function using the ONE canonical LIR transform [`blaze_lir::loop_entry::entry_variant`] (Rule 30),
/// and emits a sealed `Opt` `CodeRecord` for `machine`.
///
/// Extracts the sorted `LiveKey` rows directly from `fast_record`'s `loops`/`live` table, decodes
/// `blzlir_bytes` (`BLZLIR02`), prepares libm/target lowering, builds the loop-entry variant via
/// `entry_variant`, verifies it, and emits via `emit_code_record_for_machine`. Returns
/// `Some((record_id, code_bytes))`, or `None` if the header/live-map/LIR cannot form a valid OSR
/// variant (never guessing or falling back).
pub(crate) fn compile_osr_variant_in<'a>(
    fast_record: &[u8],
    blzlir_bytes: &[u8],
    header: u32,
    machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
    alloc: Alloc<'a>,
) -> Option<([u8; 32], AVec<'a, u8>)> {
    use blaze_ladder::code_records::{Callee, ForeignStatic, InstanceNames, emit_code_record_for_machine};
    use blaze_ladder::front2::builtins_shim::Routines;
    use blaze_ladder::run::make_one::BuiltCallee;
    use blaze_ladder::run::make_one::export_lto::prepare_built_lir_in_place;
    use blaze_lir::loop_entry::{LiveKey, entry_variant};

    let fast_view = blaze_tier::record::read(fast_record).ok()?;
    let hdr_idx = usize::try_from(header).ok()?;
    if hdr_idx >= fast_view.loops() {
        return None;
    }
    let loop_hdr = fast_view.loop_header(hdr_idx);
    let live_range = fast_view.live_of(loop_hdr);
    let mut live_keys: AVec<'a, LiveKey> = Vec::with_capacity_in(live_range.len(), alloc);
    for row in live_range {
        live_keys.push(LiveKey(fast_view.live(row).value));
    }

    let mut built = crate::code_pool::decode_built_lir_in(blzlir_bytes, alloc)?;
    prepare_built_lir_in_place(&mut built, machine, alloc).ok()?;
    let verified_base = blaze_lir::verify::verify_in(built.func.view(), alloc).ok()?;
    let hdr_block = find_osr_header_block(verified_base.view(), hdr_idx, alloc)?;

    // Build the OSR entry variant through the ONE canonical home (`blaze_lir::loop_entry::entry_variant`).
    let variant_func = entry_variant(verified_base.view(), hdr_block, live_keys.as_slice(), alloc).ok()?;
    let verified_variant = blaze_lir::verify::verify_in(variant_func.view(), alloc).ok()?;

    let mut funcs: AVec<'a, Callee<'_>> = Vec::with_capacity_in(built.funcs.len(), alloc);
    for callee in built.funcs.iter() {
        match *callee {
            BuiltCallee::Symbol(sym) => funcs.push(Callee::Symbol(sym)),
            BuiltCallee::C { start, len } => {
                let st = usize::try_from(start).ok()?;
                let end = st.checked_add(usize::try_from(len).ok()?)?;
                let cname = core::str::from_utf8(built.c_text.get(st..end)?).ok()?;
                funcs.push(Callee::C(cname));
            }
        }
    }
    let mut c_statics: AVec<'a, ForeignStatic<'_>> = Vec::with_capacity_in(built.c_statics.len(), alloc);
    for cs in built.c_statics.iter() {
        let st = usize::try_from(cs.start).ok()?;
        let end = st.checked_add(usize::try_from(cs.len).ok()?)?;
        let cname = core::str::from_utf8(built.c_text.get(st..end)?).ok()?;
        c_statics.push(ForeignStatic { item: cs.item, name: cname, weak: cs.weak });
    }
    let names = InstanceNames {
        funcs: funcs.as_slice(),
        statics: built.statics.as_slice(),
        c_statics: c_statics.as_slice(),
        vtables: built.vtables.as_slice(),
        tls: built.tls.as_slice(),
    };
    let (code, extra_declared) = emit_code_record_for_machine(
        verified_variant,
        &names,
        Routines::NONE,
        &[],
        machine,
        alloc,
    )
    .ok()?;
    if !extra_declared.is_empty() {
        return None;
    }
    let _view = blaze_tier::record::read(code.as_slice()).ok()?;
    let record_id = blaze_blake3::hash(code.as_slice());
    Some((record_id, code))
}

/// The slot bookkeeping, and the lazy parent over a model program (run_parent_tests.rs).
#[cfg(test)]
#[path = "run_parent_tests.rs"]
mod tests;

/// A warm run replayed from today's list: every first call answered with no resolve, statics
/// included, and the control without the static-naming groups (run_replay_tests.rs).
#[cfg(test)]
#[path = "run_replay_tests.rs"]
mod replay_tests;

/// The records sent inline (run_bytes.rs) against the files control, on the wire: the bytes
/// before every frame naming them, each once, and a replay finding them through the store.
#[cfg(test)]
#[path = "run_bytes_tests.rs"]
mod bytes_tests;

/// Asserts: a positioned record's `Positioned` carries the values one source lookup gave, at
/// every need of it; its group (its data, its name, its values, its row) is in the list written
/// under today's certificate (start_list.rs version 5), and a replay under that certificate
/// sends `Positioned` with the list's values and looks nothing up. CONTROL: under another
/// certificate the list's values are not used (`Held::Other` hands out symbols alone), and the
/// record resolves again with today's positions. A missing source is refused by row.
#[cfg(test)]
#[test]
fn positioned_groups_are_listed_with_their_values_and_replayed_under_todays_certificate() {
    use blaze_code::record::{PositionField, PositionPart, PositionRow};
    use blaze_ladder::seam::PositionGap;
    use blaze_tier::record::{Emitted, RecordView, encode, read as read_record, seal};

    const FUNCTION: Symbol = Symbol([1; 32]);
    const STATIC: Symbol = Symbol([2; 32]);
    const OTHER: Symbol = Symbol([3; 32]);
    const DATUM: Datum = Datum { symbol: STATIC, record: RecordId([4; 32]) };
    let frame = bstd::mem::Frame::with_reserve(1 << 17, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut record = Emitted::new_in(alloc);
    record.relro.resize(8, 0);
    let line = PositionRow { part: PositionPart::Relro, at: 0, item: 91, site: 17, field: PositionField::Line };
    record.position_slots.push(line);
    record.position_slots.push(PositionRow { at: 4, field: PositionField::Col, ..line });
    let mut bytes = Vec::new_in(alloc);
    encode(&seal(record).expect("two four-byte slots"), &mut bytes);
    let view = read_record(&bytes).expect("sealed record");

    struct FromSource<'r> {
        view: RecordView<'r>,
        at: Result<(u32, u32), PositionGap>,
        reads: usize,
    }
    impl Resolve for FromSource<'_> {
        fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
            Ok(Resolved::Record {
                record: if *symbol == FUNCTION { RecordId(blaze_blake3::hash(self.view.bytes())) } else { RecordId(symbol.0) },
                key: CodeKey(blaze_ids::ContentId(symbol.0)),
                declares: &[],
                data: if *symbol == FUNCTION { &[DATUM] } else { &[] },
                named: if *symbol == FUNCTION { &[STATIC] } else { &[] },
                sent: Sent::NONE,
            })
        }
        fn publication(&mut self, symbol: &Symbol, values: &mut AVec<'_, u8>) -> Result<Resolved<'_>, ParentError> {
            if *symbol == FUNCTION {
                position_values(&self.view, symbol.0, values, |item, site| {
                    assert_eq!((item, site), (ItemKey(91), 17));
                    self.reads += 1;
                    self.at
                })?;
            }
            self.resolve(symbol)
        }
    }

    // Each `Positioned` in `out`: its record, slot and values.
    let positioned_in = |out: &[u8]| {
        let mut found = std::vec::Vec::new();
        let mut rest = out;
        while let Some((item, len)) = split(rest).expect("whole frame") {
            if let (_, Down::Positioned { record, slot, values, .. }) = Down::decode(item).expect("valid publication") {
                found.push((record, slot, std::vec::Vec::from(values)));
            }
            rest = &rest[len..];
        }
        found
    };
    let positioned_record = RecordId(blaze_blake3::hash(&bytes));
    let other_row = Row { symbol: OTHER, key: CodeKey(blaze_ids::ContentId(OTHER.0)), record: RecordId(OTHER.0) };
    let function_row = Row { symbol: FUNCTION, key: CodeKey(blaze_ids::ContentId(FUNCTION.0)), record: positioned_record };
    use start_list::Line;
    let mut written: std::vec::Vec<Line> = std::vec::Vec::new();
    for source_line in [11u32, 14] {
        let mut front = FromSource { view, at: Ok((source_line, 7)), reads: 0 };
        let mut needs = Needs::new(alloc);
        let mut out = std::vec::Vec::new();
        for need in [Needed::Symbol(FUNCTION), Needed::Slot(Slot(0)), Needed::Symbol(OTHER)] {
            needs.answer(need, &mut front, &mut out).expect("served");
        }
        assert_eq!(front.reads, 1, "one lookup gives both fields and every repeat need");
        let values = [source_line.to_le_bytes(), 7u32.to_le_bytes()].concat();
        let chunks: std::vec::Vec<Line> = start_list::Values::rows(&values).map(Line::Values).collect();
        assert_eq!(chunks.len(), 1, "eight bytes of values are one values row");
        let mut want = std::vec![Line::Datum(DATUM), Line::Named(STATIC)];
        want.extend_from_slice(&chunks);
        want.extend_from_slice(&[Line::Code(function_row), Line::Code(other_row)]);
        assert_eq!(needs.first().lines().collect::<std::vec::Vec<_>>(), want, "the positioned record's group, its values with it, is in the list");
        let sent = positioned_in(&out);
        assert_eq!(sent.len(), 2);
        assert!(sent.iter().all(|(record, slot, sent)| (*record, *slot, sent.as_slice()) == (positioned_record, Slot(0), values.as_slice())), "{sent:?}");
        if source_line == 11 {
            written = needs.first().lines().collect();
        }
    }

    // The list run 1 wrote, through its bytes, under its certificate.
    const TODAY: start_list::Certificate = start_list::Certificate::for_tests([0xa1; 32]);
    const MOVED: start_list::Certificate = start_list::Certificate::for_tests([0xb2; 32]);
    let head = StartHead { line: blaze_ladder::run::special::EntryLine { form: blaze_ladder::run::special::EntryForm::Unit, symbol: CodeSymbol([9; 32]) }, personality: None };
    let mut list = Vec::new_in(alloc);
    start_list::encode_lines(&TODAY, head, written.as_slice(), &mut list).expect("a small list");
    let view_of = start_list::read(&list, alloc).expect("the list reads back");

    // Under today's certificate: placed as written, `Positioned` with the list's values (line
    // 11), and nothing looked up: the source answers nothing.
    let start_list::Held::Today(rows) = view_of.under(&TODAY) else { panic!("the list under its own certificate is not today's") };
    let lines: std::vec::Vec<Line> = rows.lines().collect();
    assert_eq!(lines, written, "the bytes round-trip the positioned group");
    let groups: std::vec::Vec<TodayGroup<'_>> = rows.groups().collect();
    let mut front = FromSource { view, at: Err(PositionGap::Unanswered), reads: 0 };
    let mut needs = Needs::new(alloc);
    let mut out = std::vec::Vec::new();
    needs.place_ahead(&groups, &mut out).expect("today's list placed");
    needs.answer(Needed::Slot(Slot(0)), &mut front, &mut out).expect("a repeat need of the placed record");
    assert_eq!(front.reads, 0, "a replay under today's certificate looked a position up");
    let listed = [11u32.to_le_bytes(), 7u32.to_le_bytes()].concat();
    let sent = positioned_in(&out);
    assert_eq!(sent.len(), 2, "the placed publish and the repeat need");
    assert!(sent.iter().all(|(record, slot, sent)| (*record, *slot, sent.as_slice()) == (positioned_record, Slot(0), listed.as_slice())), "{sent:?}");
    assert_eq!(needs.first().lines().collect::<std::vec::Vec<_>>(), written, "the replay writes the same list again");
    let tally = needs.start_tally(Built::No, ListHeld::Today);
    assert_eq!((tally.placed, tally.positioned, tally.resolved), (2, 1, 0));

    // CONTROL: under another certificate the list's values are not used (they may have moved):
    // symbols alone, and the record resolves again with today's positions (line 14).
    let start_list::Held::Other(symbols) = view_of.under(&MOVED) else { panic!("the list under another certificate was today's") };
    assert_eq!(symbols.iter().collect::<std::vec::Vec<_>>(), [FUNCTION, OTHER], "another certificate's list hands out its code symbols alone");
    let mut front = FromSource { view, at: Ok((14, 7)), reads: 0 };
    let mut needs = Needs::new(alloc);
    let mut out = std::vec::Vec::new();
    needs.answer(Needed::Symbol(FUNCTION), &mut front, &mut out).expect("resolved");
    assert_eq!(front.reads, 1, "under another certificate the position is looked up today");
    let today = [14u32.to_le_bytes(), 7u32.to_le_bytes()].concat();
    assert_eq!(positioned_in(&out).iter().map(|(_, _, values)| values.clone()).collect::<std::vec::Vec<_>>(), [today], "the old list's line 11 was sent");

    // Remove the source entirely. The parent refuses the exact row before any frame is sent.
    let mut front = FromSource { view, at: Err(PositionGap::Unanswered), reads: 0 };
    let mut needs = Needs::new(alloc);
    let mut out = std::vec::Vec::new();
    // Matched by variant, so the error is ended here (any other variant panics, shown).
    let error = bstd::test::expect_err(needs.answer(Needed::Symbol(FUNCTION), &mut front, &mut out));
    let ParentError::Position { symbol, row, why: PositionGap::Unanswered } = error else { panic!("no resolver: not the position refusal: {error:?}") };
    assert!(symbol == FUNCTION.0 && row == line);
    assert!(out.is_empty() && needs.first().is_empty());
    std::println!("positions: (11, 7) then (14, 7); today's list replays (11, 7) with no lookup; another certificate's resolves (14, 7); missing source refused");
}

#[cfg(test)]
#[test]
fn unified_catalog_fast_path_lowers_bzir01_and_counts_hits_vs_legacy_fallback() {
    use blaze_body::{
        BinOp, BlockKind, BodyBuilder, Callee, ConstDecl, ConstKind, LocalDecl, LocalKind, Operand, RefEntry, Span,
        StmtKind, UnifiedInput, Unwind, Value, ref_kind, unified_flags,
    };
    use blaze_ids::ContentId;
    use blaze_ids::producer::{CodeBuilder, Producers};
    use blaze_ladder::code_records::EntryView;
    use blaze_ladder::front2::head_record::{
        DefOrigin, ExtendedHeadInput, FnRowFacts, FnRowKind, HeadViewKind, encode_extended_head,
    };
    use blaze_ladder::symbols::encode_instance;
    use blaze_ladder::unified::UnifiedCatalogBuilder;
    use blaze_typeck::{List, Mutbl, PNode, PTy, PTys, UintTy};

    const TABLE: [PNode; 2] = [PNode::Bool, PNode::Uint(UintTy::U32)];
    const NO_LISTS: [PTy; 0] = [];
    const U32_TY: PTy = PTy(1);
    const K_ADD: ItemKey = ItemKey(0x2222_0000_0000_0000_0000_0000_0000_0001);
    const K_CALLER: ItemKey = ItemKey(0x2222_0000_0000_0000_0000_0000_0000_0002);
    const K_MISSING: ItemKey = ItemKey(0x2222_0000_0000_0000_0000_0000_0000_0099);

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let shared = heap.shared();

    let make_head = |key: ItemKey| {
        let mut lib = [0u8; 32];
        lib[..16].copy_from_slice(&key.0.to_be_bytes());
        let input = ExtendedHeadInput {
            key,
            kind: HeadViewKind::Fn,
            origin: DefOrigin::Item(blaze_id::ItemKey(ContentId(lib))),
            fn_facts: Some(FnRowFacts::new_rust(FnRowKind::Free)),
            export_symbol: None,
            link_symbol: None,
            object_trait: None,
            adt: None,
            raw_bzhd: &[],
        };
        encode_extended_head(&input, alloc).unwrap_or_else(|e| panic!("encode BZHV head: {e}"))
    };

    // Build `fn add_one(x: u32) -> u32 { x + 1 }` as `BZIR01`.
    let tys = PTys::flat(&TABLE, &NO_LISTS);
    let mut b = BodyBuilder::new_with_types_in(tys, alloc);
    let ret = b.new_local(LocalDecl { ty: U32_TY, kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let arg = b.new_local(LocalDecl { ty: U32_TY, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
    let entry_bb = b.new_block(BlockKind::Normal);
    b.start(entry_bb);
    let one = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 1 }, ty: U32_TY });
    let p_ret = b.local_place(ret);
    let p_arg = b.local_place(arg);
    b.assign(
        p_ret,
        Value::Binary {
            op: BinOp::Add,
            lhs: Operand::Copy(p_arg),
            rhs: Operand::Const(one),
        },
        Span::default(),
    );
    b.terminate(StmtKind::Return, Span::default());
    let add_body = b.finish().unwrap_or_else(|e| panic!("finish add_one: {e:?}"));
    let add_bzir = blaze_body::unified::encode(
        &UnifiedInput {
            owner: K_ADD,
            flags: unified_flags::DROP_ELABORATED,
            tys,
            record_schemas: &[],
            record_names: &[],
            root_body: add_body.view(),
            sub_bodies: &[],
            refs: &[],
            ref_strings: &[],
            closures: &[],
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        },
        alloc,
    )
    .unwrap_or_else(|e| panic!("encode add_one BZIR01: {e:?}"));

    // Planted control: body referencing `K_MISSING` whose head is absent from catalog.
    let mut cb = BodyBuilder::new_with_types_in(tys, alloc);
    let cret = cb.new_local(LocalDecl { ty: U32_TY, kind: LocalKind::Return, mutbl: Mutbl::Mut });
    let c0 = cb.new_block(BlockKind::Normal);
    let c1 = cb.new_block(BlockKind::Normal);
    cb.start(c0);
    let c41 = cb.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 41 }, ty: U32_TY });
    let callee = cb.callee(Callee::FnItem { key: K_MISSING, args: List::EMPTY });
    let ops = cb.operands(&[Operand::Const(c41)]);
    let p_cret = cb.local_place(cret);
    cb.terminate(StmtKind::Call { callee, args: ops, dest: Some(p_cret), target: Some(c1), unwind: Unwind::Continue }, Span::default());
    cb.start(c1);
    cb.terminate(StmtKind::Return, Span::default());
    let caller_body = cb.finish().unwrap_or_else(|e| panic!("finish caller: {e:?}"));
    let ref_name = b"missing";
    let refs = [RefEntry::new(K_MISSING, 0, u32::try_from(ref_name.len()).unwrap_or(0), ref_kind::FN, 0, 1)];
    let caller_bzir = blaze_body::unified::encode(
        &UnifiedInput {
            owner: K_CALLER,
            flags: unified_flags::DROP_ELABORATED,
            tys,
            record_schemas: &[],
            record_names: &[],
            root_body: caller_body.view(),
            sub_bodies: &[],
            refs: &refs,
            ref_strings: ref_name,
            closures: &[],
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        },
        alloc,
    )
    .unwrap_or_else(|e| panic!("encode caller BZIR01: {e:?}"));

    let h_add = make_head(K_ADD);
    let h_caller = make_head(K_CALLER);
    let mut cat_builder = UnifiedCatalogBuilder::new_in(alloc);
    assert!(cat_builder.add_body_bytes(add_bzir.as_slice()).is_ok());
    assert!(cat_builder.add_body_bytes(caller_bzir.as_slice()).is_ok());
    assert!(cat_builder.add_head_bytes(h_add.as_slice()).is_ok());
    assert!(cat_builder.add_head_bytes(h_caller.as_slice()).is_ok());
    let catalog = cat_builder.build().unwrap_or_else(|e| panic!("build catalog: {e}"));

    let producer = Producers::for_tests(b"unified-fast-path").get::<CodeBuilder>();
    let builder = builder_for(
        "2021",
        OverflowChecks::Off,
        blaze_ladder::run::Panic::Abort,
        producer,
        Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs },
    )
    .unwrap_or_else(|e| panic!("builder_for: {e}"));
    assert_eq!(builder.tier, TierName::Fast, "cold JIT builder must record TierName::Fast");

    let mut add_name = Vec::new_in(alloc);
    encode_instance(K_ADD, List::EMPTY, PTys::EMPTY, alloc, &mut add_name)
        .unwrap_or_else(|e| panic!("encode add name: {e:?}"));
    let mut caller_name = Vec::new_in(alloc);
    encode_instance(K_CALLER, List::EMPTY, PTys::EMPTY, alloc, &mut caller_name)
        .unwrap_or_else(|e| panic!("encode caller name: {e:?}"));

    let mut fn_frame = bstd::mem::Frame::with_reserve(UNIFIED_MONO_FRAME_RESERVE, bstd::mem::Tag::Other)
        .unwrap_or_else(|e| panic!("fn_frame: {e:?}"));
    let mut stats = UnifiedFastPathStats::default();

    // 1. CodeRecord fast path: hits twice deterministically and produces valid `bzcent01` form-10 entries.
    let mut entry1 = Vec::new_in(alloc);
    let mut entry2 = Vec::new_in(alloc);
    assert!(try_lower_unified_code_entry(&catalog, &builder, &mut fn_frame, K_ADD, add_name.as_slice(), &mut entry1, &mut stats));
    assert!(try_lower_unified_code_entry(&catalog, &builder, &mut fn_frame, K_ADD, add_name.as_slice(), &mut entry2, &mut stats));
    assert_eq!(entry1.as_slice(), entry2.as_slice(), "unified CodeRecord fast path must be deterministic");
    assert!(EntryView::read(entry1.as_slice()).is_ok(), "unified code entry must verify as bzcent01 form 10");

    // 2. Planted control: missing `RefEntry` head cleanly falls back to legacy without panicking.
    let mut fallback_entry = Vec::new_in(alloc);
    assert!(!try_lower_unified_code_entry(&catalog, &builder, &mut fn_frame, K_CALLER, caller_name.as_slice(), &mut fallback_entry, &mut stats));
    assert!(fallback_entry.is_empty());

    // 3. BuiltLir fast path: lowers directly to verified LIR and counts hits vs. missing-ref fallback.
    let built = try_lower_unified_built_lir(&catalog, builder.settings, &mut fn_frame, K_ADD, add_name.as_slice(), shared, &mut stats);
    let Some(built) = built else { panic!("expected unified BuiltLir hit for K_ADD") };
    assert!(blaze_lir::verify(built.func.view()).is_ok(), "unified BuiltLir must pass LIR verify");
    assert!(
        try_lower_unified_built_lir(&catalog, builder.settings, &mut fn_frame, K_CALLER, caller_name.as_slice(), shared, &mut stats).is_none(),
        "missing RefEntry head must fall back to legacy BuiltLir"
    );
    assert_eq!(stats, UnifiedFastPathStats { unified_hits: 3, legacy_fallback: 2 });
}
