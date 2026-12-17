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
//!   entry FOUND in the home's one store (code_store.rs [`blaze_cli_store_ops::code_store::HomeCodeStore`]) or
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
//!   the matching personality message before any `Publish`: [`Needs::name_personality`]), today's start list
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

use blaze_code::record::{Space, Symbol as CodeSymbol};
use blaze_emit::Isa;
use blaze_hash::{BuildKeyHasher, ByHash, Set, SetOpts};
use blaze_hex::Hex;
use blaze_ids::producer::{CodeBuilder, ProducerId};
use blaze_ladder::body_ids::{self, BodyIds, DeclaredList, Form, How, Make, RowKind, Scratch, Unkeyed, Walk, WalkError};
use blaze_ladder::code_records::{Builder, CodeKey, CodeRecordError, CodeStore, EntryError, NotEmitting, Settings, StoreError, TierName, content_key};
use blaze_ladder::front2::program::WorldImage;
use blaze_launch::wire::data::Datum;
use blaze_ladder::run::make_one::{ByKind, LoweringCounts, MOST_WALKED, MakeSizes, MakeWatch, NamesRecords};
use blaze_ladder::run::special::{self, GuestPersonality, Roots, RootsError, SpecialMade, StartHead, make_special, special_of};
use blaze_ladder::run::{OverflowChecks, RunError};
use blaze_launch::wire::run::{BYTES_PART_MOST, Declared, Down, Failure, Needed, Symbol, Up};
use blaze_launch::wire::{List, RecordId, WireError, split};
use blaze_launch::{Slot, Tier};
use blaze_ladder::Covariant;
use blaze_own::{Alloc, Vec};
use blaze_own::cap::Vec as CapVec;
use blaze_screen::{Answered, Stage, Step, Unwatched, Watch};
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::fs::{Content, Dir, Durable, FsError, ReadWrite};
use bstd::path::{Path, PathError};
use bstd::procs::Exit;

use crate::code_pool::{LIR_SCRATCH_FRAME_RESERVE, LirKeyCtx};
use crate::guarded::Scratch as CapScratch;
use crate::run_bytes::{Baseline, DecodedEntry, Kept, Sent, SentWhy, VtableCache};
use blaze_tier::record::{VerifiedRecordBytes, read_preverified};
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

/// Maximum direct callees speculatively prefetched per cold deeper-hop expansion, and floor for
/// [`cold_spec_limit`].
pub(crate) const COLD_PREFETCH_FANOUT: usize = 16;

/// Maximum item source-text size (in bytes) eligible for cold depth-1 speculative prefetch
/// (direct callees of a demanded or proven-executed function). Covers real application entry and
/// dispatch functions (e.g. `HiArgs::from_low_args`, `search`) while still deferring huge
/// generated tables until actually demanded unless ranked by positive `BPG1` PGO weight.
pub(crate) const COLD_SPEC_MAX_TEXT_BYTES: usize = 32_768;

/// Maximum item source-text size (in bytes) eligible for cold depth-2+ speculative prefetch
/// (callees of a cold speculative function). Matches [`COLD_SPEC_MAX_TEXT_BYTES`] so cold
/// multi-hop prefetch keeps 8-16 workers saturated while still skipping huge generated tables.
pub(crate) const COLD_DEPTH2_MAX_TEXT_BYTES: usize = 32_768;

/// Maximum cold (unweighted) speculative lookahead depth from any `Demand` or proven-executed
/// root (Rule 18): depth 0..4 expands cold callees under bounded concurrency
/// ([`cold_spec_limit`], [`COLD_PREFETCH_FANOUT`], [`COLD_DEPTH2_MAX_TEXT_BYTES`]), and
/// depth >= 4 expands ONLY hot PGO-weighted callees (`weight >= PGO_OPT_PROMOTE_THRESHOLD`) —
/// zero unbounded BFS snowball.
pub(crate) const COLD_SPEC_MAX_DEPTH: u8 = 4;

/// Maximum cached `HomeCodeStore` wrapper rows expanded per [`Lazy::prefetch_direct_callees`]
/// call (Rule 18) so cached `std`/`core` combinators are published unsolicited and stepped
/// through to uncover uncached callees behind them without unbounded traversal.
pub(crate) const MAX_CACHED_PASSTHROUGH_STEPS: usize = 32;

/// Derives the bounded cold in-flight speculative cap from `spec_limit`
/// (`JitConfig::max_speculative_queued`, which scales at `8 * compile_workers` in `[64, 512]`):
/// yields `spec_limit / 2` headroom so cold lazy-JIT saturates all worker cores while preserving
/// strict backpressure, bounded to `[min(COLD_PREFETCH_FANOUT, spec_limit), spec_limit]`.
#[inline]
pub(crate) const fn cold_spec_limit(spec_limit: usize) -> usize {
    let scaled = spec_limit / 2;
    let floor = if scaled > COLD_PREFETCH_FANOUT { scaled } else { COLD_PREFETCH_FANOUT };
    if floor < spec_limit { floor } else { spec_limit }
}

/// Only a real first call or proven execution earns more speculative makes.
pub(crate) const fn speculative_budget(initial: usize, executed: usize) -> usize {
    initial.saturating_add(executed.saturating_mul(2))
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
    FaultRecordReported,
    /// A speculative pre-warm of `start_list` symbols failed; the child will request any needed
    /// symbol on demand and surface the real error if called.
    SpeculativePrewarm,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::NamingForReport => "naming-for-report: the names records failed while only naming an item in a report, which shows its key instead; the maker's own open stops the run with the same failure",
            Ignore::FaultRecordReported => "fault-record-reported: the crash report includes the read failure while preserving the child's fault",
            Ignore::SpeculativePrewarm => "speculative-prewarm: speculative start-list pre-warm failed; the child still resolves any called symbol on demand and surfaces its real refusal there",
        }
    }
}


/// Why `blaze run` could not start the program in a process of its own, or stopped serving it.
/// Each names the thing.
#[derive(Debug)]
pub enum ParentError {
    /// Failed to read a cached optimized record or its dependency manifest.
    OptStore(blaze_cas::plain::LentError),
    /// The image's bound slots and the admitted start list must agree exactly.
    BootGroups { what: &'static str },
    BootStatic(blaze_launch_rt::bzex::BzexError),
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
    /// The run's verified cache could not be loaded or saved.
    VerifiedCache(crate::test_cache::CacheError),
    /// The names records the maker and the roots read were not opened (the command's words).
    Names { shown: Box<str> },
    /// The fn `function` may not run (`why`, run_ids.rs `NotRunnable`: a workspace body's
    /// verdict today, a workspace fn the body ids hold no row for and what they hold beside it,
    /// or a fn of no crate of the list): the call is the gate, so the program stops here, and
    /// the parent never checks or builds it another way.
    NotChecked { function: ItemKey, path: Option<Box<str>>, symbol: [u8; 32], why: NotRunnable },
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
    /// `detail`: the first logged `Records` source error (e.g. `ItemsRecordError::Stale` when a
    /// pinned `blaze jit-exec` binary runs after checkout files changed on disk), when any.
    Position { symbol: [u8; 32], row: blaze_code::record::PositionRow, why: blaze_ladder::seam::PositionGap, detail: Option<Box<str>> },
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
    /// Keep the diagnostic even when the code record needed to decode the trap is unreadable.
    pub(crate) fn into_fault_detail(self, frame: &bstd::mem::Frame) -> blaze_own::String<&bstd::mem::Frame> {
        let detail = blaze_own::text::format(frame, format_args!("{self}"));
        bstd::error::ignored(self, Ignore::FaultRecordReported);
        detail
    }

    /// Whose this fault is while one test's instance is made (blaze-ladder scope.rs's rule):
    /// a step of the walk, a crossed refusal and a special record are the scope of what they
    /// hold; a fn that may not run and a record that lands with no personality routine are
    /// the instance's; every other (the wire and the protocol of the run, its roots, the names
    /// records it opened, the store, the relay's own invariants, and the program's builder
    /// before any instance, `Build`) is the suite's. The test driver consults this
    /// classification before attributing an error to a single instance.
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
            | ParentError::OptStore(_)
            | ParentError::BootGroups { .. }
            | ParentError::BootStatic(_)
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
            ParentError::VerifiedCache(why) => write!(f, "{rule}: verified cache failure: {why}"),
            ParentError::Names { shown } => write!(f, "{rule}: the names records: {shown}"),
            ParentError::NotChecked { function, path, symbol, why } => {
                match path {
                    Some(path) => write!(f, "{rule}: the program called fn `{path}` ({:#x}, symbol {})", function.0, Hex(symbol))?,
                    None => write!(f, "{rule}: the program called fn {:#x} (symbol {})", function.0, Hex(symbol))?,
                }
                f.write_str(", which may not run: ")?;
                match why {
                    NotRunnable::Checked(verdict) => write!(f, "a workspace body whose check today is {verdict:?}")?,
                    NotRunnable::NoRow(held) => write!(f, "missing workspace body row ({held})")?,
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
            ParentError::Position { symbol, row, why, detail } => {
                write!(f, "{rule}: symbol {}, {:?} offset {} needs the {:?} of item {:#x} at byte {}: {why}", Hex(symbol), row.part, row.at, row.field, row.item, row.site)?;
                if let Some(detail) = detail {
                    write!(f, " ({detail}; if running a pinned `blaze build` JIT binary after editing the checkout, rebuild it)")?;
                }
                Ok(())
            }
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
            ParentError::OptStore(why) => write!(f, "{rule}: optimized record lookup failed: {why}"),
            ParentError::BootGroups { what } => write!(f, "{rule}: boot image disagrees with the start list: {what}"),
            ParentError::BootStatic(why) => write!(f, "{rule}: boot image static: {why}"),
            ParentError::NoCodeTarget => write!(f, "{rule}: slot-based JIT execution is unsupported on this host"),
            ParentError::Path(why) => write!(f, "{rule}: a record's path: {why}"),
            ParentError::Fs(why) => write!(f, "{rule}: a code record's file: {why}"),
            ParentError::Home(why) => write!(f, "{rule}: the records folder `{RECORDS}`: {why}"),
            ParentError::NoHome => write!(f, "{rule}: neither `BLAZE_HOME` nor `HOME` is set, and the records folder `{RECORDS}` is beneath it"),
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

/// Slot-based JIT requires a launcher image for the host. A standalone PE's
/// loader-managed TLS cannot be placed in a dynamically allocated code slot.
pub(crate) fn isa() -> Result<Isa, ParentError> {
    let Some(host) = crate::graph::TargetTriple::host() else {
        return Err(ParentError::NoCodeTarget);
    };
    if crate::native_image::platform_for(host).is_none() {
        return Err(ParentError::NoCodeTarget);
    }
    match host.emit_isa() {
        Some(isa) => Ok(isa),
        None => Err(ParentError::NoCodeTarget),
    }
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

/// Only the runtime on this host can create a guest TLS descriptor. A
/// Windows PE loader descriptor must never be treated as a JIT descriptor.
pub(crate) fn run_tls_descriptor() -> [u8; 32] {
    if cfg!(all(windows, target_arch = "aarch64")) {
        blaze_code::tls::windows_hosted_descriptor().0
    } else {
        blaze_ladder::symbols::tls_desc_symbol().0
    }
}

/// The launcher run mode's environment: the command's own (`env`, each pair in the world's
/// order), then the names the launcher reads, each set once (a pair of the command's own under
/// one of those names is left out: the parent's word is the run's). `grants` is
/// `BLAZE_LAUNCH_GRANTS`'s value (blaze-launch grants.rs `format`), set for a HOSTED entry
/// alone, even when empty; `None` for any other form, so the variable is not set.
pub(crate) fn launch_env<'e>(
    env: impl Iterator<Item = (&'e str, &'e str)>,
    store: &'e str,
    entry: &'e str,
    grants: Option<&'e str>,
    out: &mut blaze_run::guarded::GuardedVec<'_, (&'e str, &'e str)>,
) {
    // BLAZE_LAUNCH_NATIVE, BLAZE_LAUNCH_IMAGE, BLAZE_LAUNCH_IMAGE_DIGEST and BLAZE_LAUNCH_TELEMETRY
    // are the parent's word alone: one of the command's own is never passed on.
    const OURS: [&str; 16] = [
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
        "BLAZE_LAUNCH_BINS_EXTENT_DIR",
        "BLAZE_LAUNCH_BIN_MAP",
        "BLAZE_LAUNCH_WORKSPACE",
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
        // Windows reports all 32 bits. Preserve the low-byte convention, but
        // never turn a failed child or an exception into CLI success.
        Exit::Exited(status) if cfg!(windows) && status != 0 && status & 0xff == 0 => 1,
        Exit::Exited(status) => bstd::int::Cast::<i32, u8>::truncate(status),
        // The shell's form for an end by signal: 128 + its number.
        Exit::Signaled(signal) => 128u8.saturating_add(bstd::int::Cast::<i32, u8>::truncate(signal) & 0x7f),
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
    fn publication(&mut self, symbol: &Symbol, values: &mut Covariant<'_, CapVec<u8>>) -> Result<Resolved<'_>, ParentError>;
    /// The slot-bookkeeping model's records have no positions.
    #[cfg(test)]
    fn publication(&mut self, symbol: &Symbol, _values: &mut Covariant<'_, CapVec<u8>>) -> Result<Resolved<'_>, ParentError> {
        self.resolve(symbol)
    }
    /// Resolves a publication and sets `*needs_native = true` when the record or any accompanying
    /// datum requires the suite's lazily-armed native library before placement.
    fn publication_with_native(
        &mut self,
        symbol: &Symbol,
        values: &mut Covariant<'_, CapVec<u8>>,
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
        values: &mut Covariant<'_, CapVec<u8>>,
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
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError>;

    fn for_verified_publication(
        &mut self, symbol: [u8; 32], record: VerifiedRecordBytes<'_>, no_personality: bool, values: &mut Covariant<'_, CapVec<u8>>,
    ) -> Result<bool, ParentError> {
        self.for_publication(symbol, record.bytes(), no_personality, values)
    }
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
    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
        blaze_ladder::code_records::statics::each_static_named(entry, |symbol| with alloc = out.get().1 { out.push(Symbol(symbol.0)) })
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
    /// Records a worker-verified CAS cache hit (`CompileSuccess::VerifiedHit`) into `BZTV`.
    #[expect(clippy::too_many_arguments, reason = "records a worker-verified entry into VerifiedCache")]
    fn record_verified(
        &self,
        _maker: &mut Self::Maker,
        _ids: &Self::Ids,
        _key: CodeKey,
        _under: CodeKey,
        _tabled: ItemKey,
        _name: &[u8],
        _entry: &[u8],
    ) {}
    /// Borrows `(VerifiedCache, SharedLazyFront)` from `maker` so `Codes::Pooled` can run
    /// `DeferredVerifyMaker` on the coordinator thread and offload uncached read-list verification
    /// onto parallel Tier-0 workers via [`crate::code_pool::WorkerVerify::Deferred`] (Rule 16).
    fn deferred_verify_parts<'m>(
        &self,
        _maker: &'m mut Self::Maker,
    ) -> Option<(&'m mut crate::test_cache::VerifiedCache, &'m blaze_ladder::front2::program::lazy::SharedLazyFront)> {
        None
    }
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
    /// Checks CAS for an opt-compiled `CodeRecord` for `(symbol, base_key)` on first `Need`
    /// before publishing the baseline. Lend the verified store record directly.
    /// Fronts without a pin can verify a copy in the caller's scratch instead.
    fn opt_record_for<'b>(
        &mut self,
        _symbol: Symbol,
        _base_key: CodeKey,
        _baseline: &dyn Fn(&[u8; 32]) -> Option<[u8; 32]>,
        _out: &'b mut Covariant<'_, CapVec<u8>>,
    ) -> Result<Option<VerifiedRecordBytes<'b>>, ParentError>
    where
        Self: 'b,
    {
        Ok(None)
    }
    /// A cache hit named a target that cannot be bound at publication.
    fn opt_rejected_target(&self) {}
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
    /// Cumulative `(make_ns, verify_ns, quotient_hits)` recorded by the serial maker.
    fn maker_stats(&self, _maker: &Self::Maker) -> (u64, u64, u64) {
        (0, 0, 0)
    }
    /// Takes the last compiled function's [`MakeSizes`] from `maker` for `CompileTopStats`.
    fn take_last_make(&self, _maker: &mut Self::Maker) -> Option<MakeSizes> {
        None
    }
    /// Persists a `BLZLIR03` side-car payload (e.g. produced by a background prefetch worker) into
    /// CAS under the exact key for `(symbol, tabled, under)` so tier-up hits in O(1).
    fn persist_captured_lir(&self, _ids: &Self::Ids, _symbol: CodeSymbol, _tabled: ItemKey, _under: CodeKey, _lir: &[u8]) {}
}

/// `Send + Sync` inputs needed by background JIT prefetch workers in `own_process.rs` to compile
/// upcoming direct callees in parallel while the child executes, sharing one
/// [`blaze_ladder::front2::program::lazy::SharedLazyFrontHandle`] with the main thread's maker.
#[derive(Clone)]
pub(crate) struct PrefetchContext<'h> {
    pub(crate) world: Option<WorldImage<'h>>,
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

/// A code record that lands, refused when the run names no personality routine
/// ([`ParentError::NoPersonality`]): `personality` is the run's head's; `function`, the record's
/// fn (`None`: a special record). The same decoded record supplies the position values.
fn prepare_publication<F: Front>(
    front: &mut F, personality: Option<GuestPersonality>, function: Option<ItemKey>, symbol: [u8; 32],
    record: &[u8], proof: Option<VerifiedRecordBytes<'_>>, values: &mut Covariant<'_, CapVec<u8>>,
) -> Result<(), ParentError> {
    let needs_personality = match proof {
        Some(checked) if core::ptr::eq(checked.bytes(), record) => front.for_verified_publication(symbol, checked, personality.is_none(), values)?,
        Some(_) => return Err(ParentError::Decode { symbol, why: blaze_tier::record::FormError::Digest }),
        None => front.for_publication(symbol, record, personality.is_none(), values)?,
    };
    if !needs_personality {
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
    pub(crate) world: Option<WorldImage<'h>>,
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
    /// Canonical poly code from the command's immutable store snapshot.
    backing_poly_code: Option<blaze_ladder::front2::program::lazy::BackingPolyCodeHandle>,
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
        backing_poly_code: Option<blaze_ladder::front2::program::lazy::BackingPolyCodeHandle>,
        impl_shelf: Option<&'h dyn blaze_ladder::front2::buckets::ShelfSource>,
    ) -> CommandFront<'h, 'c, 'r> {
        CommandFront {
            world: None,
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
            backing_poly_code,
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

/// Checks and records persisted BZTV verification, deferring local preparation until
/// a cache miss or a request for the canonical AIR maker.
pub(crate) struct VerifiedRunMaker<'h> {
    inner: RunMaker<'h>,
    ids: ReadableRunIds<'h>,
    lir_frame: Option<bstd::mem::Frame>,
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

    pub(crate) fn prefetch_context(&self) -> Option<PrefetchContext<'h>> {
        self.prefetch.clone()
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

    pub(crate) fn deferred_verify_parts(
        &mut self,
    ) -> Option<(&mut crate::test_cache::VerifiedCache, &blaze_ladder::front2::program::lazy::SharedLazyFront)> {
        let verified = self.verified.as_mut()?;
        let shared = self.prefetch.as_ref()?.shared_front.as_ref();
        Some((verified, shared))
    }

    /// Lowers `(tabled, name)` on demand into a verified, libm-prepared `BLZLIR03` payload
    /// (with full reached `declared` rows, byte-identical to `export_lto::encode_built_lir`)
    /// inside this maker's resettable bump frame, appending the encoded bytes into `out`.
    pub(crate) fn build_blzlir<A: Allocator>(
        &mut self,
        grant: &Runnable,
        tabled: ItemKey,
        name: &[u8],
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        out: &mut Vec<u8, A>,
    ) -> bool {
        self.flush_pending_local();
        let fn_frame = match self.lir_frame.as_mut() {
            Some(frame) => frame,
            None => {
                let Ok(frame) = bstd::mem::Frame::with_reserve(LIR_SCRATCH_FRAME_RESERVE, bstd::mem::Tag::Other) else {
                    return false;
                };
                self.lir_frame.insert(frame)
            }
        };
        self.inner.capture_blzlir_in(grant, tabled, name, machine, fn_frame, out)
    }
}

impl Make for VerifiedRunMaker<'_> {
    type Error = RunError;
    type Grant = crate::code_pool::PoolGrant<Runnable>;

    fn take_poly_artifact(&mut self) -> Option<blaze_ladder::code_records::PolyCanonicalArtifact> {
        self.inner.take_poly_artifact()
    }

    fn set_checked_body_digest(&mut self, digest: Option<blaze_ids::ContentId>) {
        self.inner.set_checked_body_digest(digest);
    }

    fn make(&mut self, grant: &Self::Grant, tabled: ItemKey, name: &[u8], entry: &mut body_ids::EntryBuffer<'_>) -> Result<(), Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        self.flush_pending_local();
        let res = self.inner.make(grant, tabled, name, entry);
        if let (Some(t0), Some(c)) = (began, self.clock) {
            let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
            self.make_ns = self.make_ns.saturating_add(ns);
        }
        res
    }

    fn make_static(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut body_ids::EntryBuffer<'_>) -> Result<(), Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        self.flush_pending_local();
        let res = self.inner.make_static(grant, item, entry);
        if let (Some(t0), Some(c)) = (began, self.clock) {
            let ns = u64::try_from(blaze_core::wait::Clock::now(&c).saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX);
            self.make_ns = self.make_ns.saturating_add(ns);
        }
        res
    }

    fn make_thread_local(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut body_ids::EntryBuffer<'_>) -> Result<(), Self::Error> {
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
        self.verify_pinned(key, under, tabled, name, entry, None)
    }

    fn verify_pinned(
        &mut self, key: CodeKey, under: CodeKey, tabled: ItemKey, name: &[u8], entry: &[u8],
        proof: Option<VerifiedRecordBytes<'_>>,
    ) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        let began = self.clock.map(|c| blaze_core::wait::Clock::now(&c));
        let res = if self.verified.as_ref().map_or(false, |v| v.contains(key, under)) {
            self.pending_enclosers = crate::test_drive::suite_cache::LocalEnclosers::default();
            Ok(Some(blaze_ladder::code_records::reads::Verdict::Holds))
        } else {
            self.flush_pending_local();
            let verdict = self.inner.verify_pinned(key, under, tabled, name, entry, proof)?;
            if matches!(verdict, Some(blaze_ladder::code_records::reads::Verdict::Holds)) {
                if let Some(verified) = self.verified.as_mut() {
                    verified.record_verified(key, under, tabled, name, entry, &self.ids, proof);
                }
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
                .with_backing_poly_code(self.backing_poly_code.clone())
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
                        .with_backing_heads(self.backing_heads.clone())
                        .with_backing_poly_code(self.backing_poly_code.clone()),
                    shared,
                )
            })
            .clone();
        let builder_ref: &'h Builder = &*names.frame.alloc(self.builder);
        // `run_roots` start by the rule (`MakerStart::ByRule`): what `Maker::new` did, sealed
        // through `CodePool::serial_maker_of_roots_with_world` (Rules 30, 73, 74). Cold Tier-0 compiles skip
        // eager `EmitMode::Full` `BLZLIR03` deep-cloning; Tier-1 opt lowers LIR on demand only
        // for promoted hot functions.
        let inner = crate::code_pool::CodePool::serial_maker_of_roots_with_world(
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
            self.world,
        );
        let prefetch = PrefetchContext {
            world: self.world,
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
            lir_frame: None,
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

    fn record_verified(
        &self,
        maker: &mut VerifiedRunMaker<'h>,
        ids: &ReadableRunIds<'h>,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) {
        if let Some(verified) = maker.verified.as_mut() {
            verified.record_verified(key, under, tabled, name, entry, ids, None);
        }
    }

    fn deferred_verify_parts<'m>(
        &self,
        maker: &'m mut VerifiedRunMaker<'h>,
    ) -> Option<(&'m mut crate::test_cache::VerifiedCache, &'m blaze_ladder::front2::program::lazy::SharedLazyFront)> {
        maker.deferred_verify_parts()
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

    fn clock(&self) -> Option<blaze_core::wait::Monotonic> {
        Some(self.make_watch.clock)
    }

    fn top_compile_alloc(&self) -> Option<blaze_own::SharedAlloc<'static>> {
        Some(self.heap.shared())
    }

    fn maker_stats(&self, maker: &VerifiedRunMaker<'h>) -> (u64, u64, u64) {
        (maker.make_ns(), maker.verify_ns(), maker.inner.as_maker().poly_stats().quotient_hits)
    }

    fn take_last_make(&self, maker: &mut VerifiedRunMaker<'h>) -> Option<MakeSizes> {
        maker.take_last_make()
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
        if let ItemPrefix::One(idx) = items_rec.find_item_prefix(&prefix) {
            if let Ok(Some(row)) = items_rec.item_at(idx) {
                if let Some(span) = row.text {
                    return usize::try_from(span.len).ok();
                }
            }
        }
        if let Ok(Some(member_key)) = records.member_beginning(krate, item) {
            if let Ok(Some((owner, _))) = items_rec.member_owner(member_key) {
                if let Ok(Some(members)) = items_rec.members(owner) {
                    for member in members.iter() {
                        if let Ok(m) = member {
                            if m.key == member_key {
                                if let Some(span) = m.text {
                                    return usize::try_from(span.len).ok();
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    }
}

impl Publication for CommandFront<'_, '_, '_> {
    fn for_verified_publication(
        &mut self, symbol: [u8; 32], record: VerifiedRecordBytes<'_>, no_personality: bool, values: &mut Covariant<'_, CapVec<u8>>,
    ) -> Result<bool, ParentError> {
        let alloc = values.get().1;
        with alloc = alloc { verified_publication(symbol, record, no_personality, values, || self.names()) }
    }

    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        let alloc = values.get().1;
        with alloc = alloc { record_publication(symbol, record, no_personality, values, || self.names()) }
    }
}

pub(crate) fn record_publication<'h>(
    symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut CapVec<u8>,
    names: impl FnOnce() -> Result<NamesRecords<'h>, ParentError>,
) -> Result<bool, ParentError> using alloc: Alloc<'_> {
    let view = blaze_tier::record::read(record).map_err(|why| ParentError::Decode { symbol, why })?;
    publish_view(symbol, view, no_personality, values, names)
}

pub(crate) fn verified_publication<'h>(
    symbol: [u8; 32], record: VerifiedRecordBytes<'_>, no_personality: bool, values: &mut CapVec<u8>,
    names: impl FnOnce() -> Result<NamesRecords<'h>, ParentError>,
) -> Result<bool, ParentError> using alloc: Alloc<'_> {
    let view = read_preverified(record).map_err(|why| ParentError::Decode { symbol, why })?;
    publish_view(symbol, view, no_personality, values, names)
}

fn publish_view<'h>(
    symbol: [u8; 32], view: blaze_tier::record::RecordView<'_>, no_personality: bool, values: &mut CapVec<u8>,
    names: impl FnOnce() -> Result<NamesRecords<'h>, ParentError>,
) -> Result<bool, ParentError> using alloc: Alloc<'_> {
    if no_personality && view.unwind().map_err(|why| ParentError::Unwind { symbol, why })?.lands() {
        return Ok(true);
    }
    if view.position_slots() != 0 {
        // A store hit can be the first need of the run. Resolving the coordinates from
        // today's names records needs neither a body check nor a maker.
        let records = names()?.records;
        position_values(&view, symbol, values, |item, site| records.source_position(item, site, alloc))
            .map_err(|err| attach_position_source_error(err, records))?;
    }
    Ok(false)
}

fn attach_position_source_error(
    err: ParentError,
    records: &blaze_ladder::front2::source::Records<'_>,
) -> ParentError {
    match err {
        ParentError::Position { symbol, row, why, detail: None } => {
            let detail = records.errors().first().map(|first| std::format!("{first}").into_boxed_str());
            ParentError::Position { symbol, row, why, detail }
        }
        other => other,
    }
}

fn position_values(
    view: &blaze_tier::record::RecordView<'_>,
    symbol: [u8; 32],
    values: &mut CapVec<u8>,
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
) -> Result<(), ParentError> using alloc: Alloc<'_> {
    let mut previous = None;
    for index in 0..view.position_slots() {
        let row = view.position_slot(index);
        let site = (ItemKey(row.item), row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            Some(_) | None => {
                let answer = source(site.0, site.1).map_err(|why| ParentError::Position { symbol, row, why, detail: None })?;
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
    /// Preserve the baseline of an optimized first answer for the next admission pass.
    /// Files must keep it even though this run publishes only the replacement. Inline
    /// delivery already has the baseline in CAS and only needs its id.
    fn canonical_record(&mut self, record: &[u8]) -> Result<RecordId, ParentError> {
        self.file(record)
    }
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
    /// Validate the baseline before accepting dependencies on it, without sending its bytes.
    /// Files only test existence in `ahead`. Inline delivery overrides this to avoid queueing.
    fn probe_code<'s, F: Front>(&mut self, row: Row, front: &F, store: &'s dyn CodeStore) -> Result<Option<Baseline<'s>>, ParentError> {
        Ok(self.ahead(row.symbol, &row.record, Some(row.key), front, store)?.then_some(Baseline::Filed))
    }
    /// Resolve a datum with a batch-local index of sibling vtables for inline delivery.
    fn admit_datum<F: Front>(&mut self, datum: Datum, front: &F, store: &dyn CodeStore, _vtables: &mut VtableCache<'_>) -> Result<bool, ParentError> {
        self.ahead(datum.symbol, &datum.record, None, front, store)
    }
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
    /// Speculative jobs begun from a saved callee cursor after credit returned.
    pub wave_resumed_jobs: usize,
    pub quotient_hits: u64,
    pub make_ns: u64,
    pub verify_ns: u64,
    pub need_serve_ns: u64,
    /// Placed rows whose verified content key was absent from CAS (e.g. evicted by disk-cap GC)
    /// and recovered cleanly via recomputation instead of wedging the store.
    pub placed_evicted: u64,
}

impl fmt::Display for Tally {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} compiled · {} cached ({} reached{}{})",
            blaze_report::ui::fmt_count(u64::try_from(self.made).unwrap_or(u64::MAX)),
            blaze_report::ui::fmt_count(u64::try_from(self.found).unwrap_or(u64::MAX)),
            blaze_report::ui::fmt_count(u64::try_from(self.reached).unwrap_or(u64::MAX)),
            if self.unkeyed > 0 { std::format!(", {} unkeyed", self.unkeyed) } else { std::string::String::new() },
            if self.placed_evicted > 0 { std::format!(", {} evicted-placed recovered", self.placed_evicted) } else { std::string::String::new() },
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
    pub boot_image: crate::boot_image::BootImageOutcome,
    pub boot_miss: Option<crate::boot_image::BootImageMissReason>,
    pub boot_omitted: u32,
    pub boot_first_omission: Option<crate::boot_image::BootImageMissReason>,
    pub boot_publish: crate::boot_image::BootImagePublishOutcome,
    pub opt_preloaded: u32,
    pub opt_cas_replayed: u32,
    pub opt_compiled: u32,
    pub opt_rejected_target: u32,
    pub opt_rejected_dependency: u32,
    pub opt_malformed: u32,
    pub opt_hits: u32,
    pub opt_promoted: u32,
    /// Sub-phase wall times inside `program_run` (Rule 16): pre-spawn boot/front setup,
    /// child JIT loop, and post-exit `start_list`/`BZEX01`/`BPG1`/root persistence.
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
/// when overlaying unchanged workspace functions into a `BZEX01` boot image on `Held::Other`.
pub(crate) struct OwnedGroup<'a> {
    pub data: Covariant<'a, CapVec<Datum>>,
    pub named: Covariant<'a, CapVec<Symbol>>,
    pub values: Covariant<'a, CapVec<u8>>,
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
    placed: Covariant<'a, CapVec<([u8; 32], Runnable, CodeKey)>>,
    /// The last record's declared symbols, handed out in [`Resolved::Record`].
    declares: Covariant<'a, CapVec<Symbol>>,
    /// The rows stepped walking forward from the roots to reach a callee no placed row led to
    /// (answer (c)): not handed to the program yet, so each is served when the program asks.
    ahead: Covariant<'a, CapVec<Ahead<'a>>>,
    /// The statics told (or being told in the answer at hand), by symbol: each is sent
    /// once a run, with the first record that reaches it.
    told: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// The last record's statics not told before, handed out in [`Resolved::Record`].
    data: Covariant<'a, CapVec<Datum>>,
    /// The static rows of the answer at hand still to serve (a work list: a static's value may
    /// name another).
    statics: Covariant<'a, CapVec<usize>>,
    /// The statics the answer at hand's record and data name, handed out in
    /// [`Resolved::Record`].
    named: Covariant<'a, CapVec<Symbol>>,
    tally: Tally,
    /// Whether, and for what, the front end was built ([`ensure`]'s first build).
    built: Built,
    /// Where the code is made ([`Lazy::make_by`]; `Serial` from [`Lazy::new`]).
    codes: Codes,
    /// Under `Pooled`: all rows currently in `How::Making` (both demanded and speculative)
    /// across concurrent Tier-0 worker threads, enabling true multi-demand parallelism.
    in_flight: Covariant<'a, CapVec<InFlight>>,
    /// Monotonic sequence number assigned to each [`InFlight`] entry so `row == None` lookups
    /// only wait on in-flight work that could actually declare the demanded symbol.
    next_flight_seq: u64,
    /// Bounded per-symbol wait state for `row == None` lookups while `in_flight` is non-empty.
    unknown_probes: Covariant<'a, CapVec<UnknownProbe>>,
    /// Symbols already settled as `PooledLookup::Unknown` after draining their in-flight window,
    /// so the follow-on `Needs::answer` -> `Lazy::resolve` settles `Resolved::Unknown` promptly
    /// even if unrelated speculative jobs remain in `in_flight`.
    settled_unknown: Covariant<'a, CapVec<[u8; 32]>>,
    /// Legacy single-ask cursor for `Lazy::publication` / `asked()` / `made()` (`test_drive.rs`).
    last_asked: Option<[u8; 32]>,
    /// Speculative pre-warm / prefetch errors held per symbol until/unless the child actually
    /// requests that symbol via `Up::Need` (never failing a run for an uncalled branch).
    held_errors: Covariant<'a, CapVec<([u8; 32], ParentError)>>,
    /// Under `Pooled`: the rows the forward walk stepped for the need at hand, kept across
    /// its waits so the bound [`MOST_WALKED`] is the need's, not each try's.
    walked: usize,
    /// Under `Pooled`: the ready pass's work list (a row's statics, then theirs), reused.
    readying: Covariant<'a, CapVec<usize>>,
    /// Scratch for fronts without an immutable pin for optimized code.
    opt_buf: Covariant<'a, CapVec<u8>>,
    /// Canonical `-O0` `RecordId` for `start_list` when the last `publication` served an opt
    /// `CodeRecord` directly from CAS.
    last_start_record: Option<RecordId>,
    /// Canonical `-O0` source-position values matching `last_start_record` when `publication`
    /// served a positioned opt `CodeRecord` directly from CAS.
    last_start_values: Covariant<'a, CapVec<u8>>,
    last_start_named: Covariant<'a, CapVec<Symbol>>,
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

/// Owned, `Send` work descriptor for compiling or verifying one walk row on a parallel Tier-0
/// worker thread. Carries an explicit [`crate::code_pool::WorkerVerify`] directive (never `Option`)
/// so coordinator-thread verification bottlenecks cannot silently recur (Rule 16, Rule 54).
pub(crate) struct PooledJob {
    pub symbol: [u8; 32],
    pub order: body_ids::Order,
    pub name: Vec<u8, blaze_own::SharedAlloc<'static>>,
    pub proof: Runnable,
    pub enclosers: crate::test_drive::suite_cache::LocalEnclosers,
    pub verify: crate::code_pool::WorkerVerify,
}

/// Only a known non-instance can permanently decline lowering. A missing
/// walk row or a proactive cache miss may become runnable later.
pub(crate) enum TierUpPlan<T> {
    Ready(T),
    NonInstance,
    Unavailable,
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

fn clear_unknown_state(
    symbol: [u8; 32],
    unknown_probes: &mut Covariant<'_, CapVec<UnknownProbe>>,
    settled_unknown: &mut Covariant<'_, CapVec<[u8; 32]>>,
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
    unknown_probes: &mut Covariant<'_, CapVec<UnknownProbe>>,
) -> Option<[u8; 32]> {
    if in_flight.is_empty() {
        if let Some(pos) = unknown_probes.iter().position(|p| p.symbol == symbol) {
            unknown_probes.remove_swap(pos);
        }
        return None;
    }
    let current_max_seq = || in_flight.iter().map(|f| f.seq).max().unwrap_or(0);
    let pos = if let Some(pos) = unknown_probes.iter().position(|p| p.symbol == symbol) {
        let probe = &mut unknown_probes[pos];
        if walk_len > probe.walk_len {
            probe.walk_len = walk_len;
            probe.max_seq = current_max_seq();
        }
        pos
    } else {
        with alloc = unknown_probes.get().1 {
            unknown_probes.push(UnknownProbe {
                symbol,
                max_seq: current_max_seq(),
                walk_len,
                waits: 0,
            });
        }
        unknown_probes.len() - 1
    };
    let probe = &mut unknown_probes[pos];
    let cand = in_flight
        .iter()
        .filter(|f| f.seq <= probe.max_seq && (f.kind == FlightKind::Demand || probe.waits < MAX_UNKNOWN_IN_FLIGHT_WAITS))
        .min_by_key(|f| (f.kind != FlightKind::Demand, f.seq));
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
    verify: crate::code_pool::WorkerVerify,
    shared: blaze_own::SharedAlloc<'static>,
) -> PooledJob {
    let row = pending.row();
    let tabled = walk.tabled(row);
    let enclosers = crate::test_drive::suite_cache::local_enclosers_of(walk, row, tabled);
    let raw_name = walk.name(row);
    let mut name = Vec::with_capacity_in(raw_name.len(), shared);
    name.extend_from_slice(raw_name);
    PooledJob { symbol, order: pending.order(), name, proof, enclosers, verify }
}

/// Runs `walk.begin` on the coordinator thread under `Codes::Pooled`, offloading unverified CAS
/// candidate verification onto parallel workers via `DeferredVerifyMaker` whenever `front` exposes
/// `(VerifiedCache, SharedLazyFront)` (Rule 16, Rule 54).
#[expect(clippy::too_many_arguments, reason = "shared coordinator Walk::begin helper for demand and speculative pooled dispatch")]
fn begin_walk_for_pool<'w, 'a, F: Front>(
    front: &F,
    walk: &'w mut Walk<'a>,
    row: usize,
    ids: &F::Ids,
    store: &mut dyn CodeStore,
    builder: &Builder,
    maker: &mut F::Maker,
    scratch: &mut body_ids::Scratch<'a>,
    shared: blaze_own::SharedAlloc<'static>,
) -> Result<(body_ids::Begun<'w>, crate::code_pool::WorkerVerify), body_ids::WalkError<RunError>> {
    if let Some((verified, shared_front)) = front.deferred_verify_parts(maker) {
        let mut verify_maker = crate::build::walk_cache::DeferredVerifyMaker {
            verified,
            shared: shared_front,
            alloc: shared,
            deferred: None,
        };
        let begun = walk.begin(
            row,
            ids,
            store,
            builder,
            &builder.producer,
            &mut verify_maker,
            front.form(),
            MOST_WALKED,
            scratch,
        )?;
        let verify = match verify_maker.deferred.take() {
            Some(cand) => crate::code_pool::WorkerVerify::Deferred(cand),
            None => crate::code_pool::WorkerVerify::CacheMiss,
        };
        Ok((begun, verify))
    } else {
        let begun = walk.begin(
            row,
            ids,
            store,
            builder,
            &builder.producer,
            maker,
            front.form(),
            MOST_WALKED,
            scratch,
        )?;
        Ok((begun, crate::code_pool::WorkerVerify::CacheMiss))
    }
}

/// A paused wave keeps its original PGO ordering and deeper-hop fanout.
/// Walk rows are stable, but their current state is checked on each visit.
pub(crate) struct WaveTail<'a> {
    callees: CapScratch<'a, (usize, [u8; 32], ItemKey, u64)>,
    cursor: usize,
    cold_begun: usize,
}

enum PrefetchPolicy<'a, 'run> {
    Profile(Option<&'a dyn PgoWeights>),
    Wave {
        weights: &'a dyn PgoWeights,
        front: Option<&'a blaze_ladder::front2::program::lazy::SharedLazyFrontHandle>,
        parent: [u8; 32],
        frontier: &'a mut crate::code_pool::ReachableWave<'run>,
    },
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
    use super::{CodeKey, Front, Gate, ParentError, WalkRow};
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
        pub(super) fn gated<F: Front>(front: &mut F, walk: &Walk<'_>, ids: &F::Ids, row: usize) -> Result<Cleared, ParentError> {
            let function = walk.tabled(row);
            let proof = ids.runnable(function).map_err(|why| ParentError::NotChecked {
                function,
                path: front.path_of(function),
                symbol: walk.symbol(row).0,
                why,
            })?;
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
    Made { row: WalkRow, made: Made, entry: Covariant<'a, CapVec<u8>> },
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
    MadeAhead(Made, Covariant<'a, CapVec<u8>>),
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
            placed: Covariant::new(CapVec::new(), alloc),
            declares: Covariant::new(CapVec::new(), alloc),
            ahead: Covariant::new(CapVec::new(), alloc),
            told: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            data: Covariant::new(CapVec::new(), alloc),
            statics: Covariant::new(CapVec::new(), alloc),
            named: Covariant::new(CapVec::new(), alloc),
            tally: Tally::default(),
            built: Built::No,
            codes: Codes::Serial,
            in_flight: Covariant::new(CapVec::new(), alloc),
            next_flight_seq: 0,
            unknown_probes: Covariant::new(CapVec::new(), alloc),
            settled_unknown: Covariant::new(CapVec::new(), alloc),
            last_asked: None,
            held_errors: Covariant::new(CapVec::new(), alloc),
            walked: 0,
            readying: Covariant::new(CapVec::new(), alloc),
            opt_buf: Covariant::new(CapVec::new(), alloc),
            last_start_record: None,
            last_start_values: Covariant::new(CapVec::new(), alloc),
            last_start_named: Covariant::new(CapVec::new(), alloc),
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

    /// Records one completed worker job's timing, quotient hits and per-function sizes.
    pub(crate) fn note_worker_make(&mut self, make_ns: u64, quotient_hits: u64, sizes: Option<&MakeSizes>) {
        self.tally.make_ns = self.tally.make_ns.saturating_add(make_ns);
        self.tally.quotient_hits += quotient_hits;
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

    // The total includes demand. Below the cap we can admit another job
    // without scanning the entire wave for every edge.
    fn speculation_full(&self, cap: usize) -> bool {
        self.in_flight.len() >= cap && self.in_flight.iter().filter(|f| f.kind == FlightKind::Speculative).count() >= cap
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
        speculative_budget(spec_limit, executed)
    }

    fn can_prefetch(&self, spec_limit: usize, in_flight_cap: usize) -> bool {
        self.codes == Codes::Pooled
            && spec_limit != 0
            && in_flight_cap != 0
            && self.speculative_begun < self.max_total_speculative(spec_limit)
            && !self.speculation_full(in_flight_cap)
    }

    /// Check before consuming a ready parent. Completed jobs release flight
    /// slots, but only execution or demand earns more cumulative budget.
    pub(crate) fn can_prefetch_wave(&self, limit: usize) -> bool {
        self.can_prefetch(limit, limit)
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
            tally,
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
        // from their verified `CodeKey` with zero `verify_instance` until `code` is reached;
        // if a placed entry was evicted from CAS, self-heal by recomputing it cleanly.
        let mut at = 0usize;
        while row.is_none() && at < started.walk.len() {
            if started.walk.how(at) == How::Waiting {
                if let Some(cleared) = Cleared::placed(&started.walk, placed.as_slice(), at) {
                    let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                        at += 1;
                        continue;
                    };
                    step_placed_or_recompute(started, placed, front, &mut **store, &builder, tally, r, placed_key)?;
                    row = started.walk.row_of(&code);
                }
            }
            at += 1;
        }

        // 2. Special record (C entry shim, TLS getter/ender): idempotent & fast; handled by `Needs::answer`.
        if row.is_none() && started.start.special(&code, &builder, &mut **store, *alloc)?.is_some() {
            clear_unknown_state(symbol.0, unknown_probes, settled_unknown);
            return Ok(PooledLookup::Ready);
        }

        // 3. Expand cached edges when the start-list cap broke the chain. A miss leaves
        // the row waiting. Only the requested row and its data dependencies may start work.
        // Step placed rows again here if a cache hit has just made them reachable.
        at = 0;
        while row.is_none() && at < started.walk.len() {
            if started.walk.how(at) == How::Waiting {
                let sym = started.walk.symbol(at).0;
                let placed_key = Cleared::placed(&started.walk, placed.as_slice(), at)
                    .and_then(|cleared| cleared.into_placed_parts().2);
                if let Some(key) = placed_key {
                    step_placed_or_recompute(started, placed, front, &mut **store, &builder, tally, at, key)?;
                } else {
                    let tabled = started.walk.tabled(at);
                    let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, at, tabled);
                    let heavy = heavy(front, &mut started.heavy, &started.start)?;
                    let _cleared = Cleared::gated(front, &started.walk, &heavy.ids, at)?;
                    front.set_local_enclosers(&mut heavy.maker, enclosers);
                    let begun = started.walk.begin(
                        at, &heavy.ids, &mut **store, &builder, &builder.producer,
                        &mut heavy.maker, front.form(), MOST_WALKED, &mut started.scratch,
                    ).map_err(|why| ParentError::Walk { symbol: sym, why })?;
                    match begun {
                        body_ids::Begun::Stepped(one) => {
                            // This pass only admits cache hits. A new record would require
                            // publication by the maker before it could be served.
                            let key = match one.stepped {
                                body_ids::Stepped::Found(key) => key,
                                body_ids::Stepped::Made(_) | body_ids::Stepped::Unkeyed(_) => {
                                    return Err(ParentError::NotReady { symbol: sym });
                                }
                            };
                            with alloc = ahead.get().1 { ahead.push(Ahead::Found { row: WalkRow(at), key }) };
                        }
                        body_ids::Begun::Make(pending) => {
                            started.walk.abandon::<RunError>(pending)
                                .map_err(|why| ParentError::Walk { symbol: sym, why })?;
                        }
                    }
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
                with alloc = settled_unknown.get().1 { settled_unknown.push(symbol.0) };
            }
            return Ok(PooledLookup::Unknown);
        };
        clear_unknown_state(symbol.0, unknown_probes, settled_unknown);
        if matches!(started.walk.kind(row), RowKind::Static | RowKind::ThreadLocal) {
            return Ok(PooledLookup::Unknown);
        }

        // 4. Multi-demand ready pass: ensure `row` and every transitive un-`told` static/TLS are `Done`.
        readying.clear();
        with alloc = readying.get().1 { readying.push(row) };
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
                let callee = bstd::int::idx(callee);
                if matches!(started.walk.kind(callee), RowKind::Static | RowKind::ThreadLocal)
                    && !told.contains(&started.walk.symbol(callee).0)
                    && !readying.contains(&callee)
                {
                    with alloc = readying.get().1 { readying.push(callee) };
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
        out_callees: &mut Covariant<'_, CapVec<(PooledJob, u64)>>,
        out_cached_ready: &mut Covariant<'_, CapVec<[u8; 32]>>,
    ) {
        if let Some(row) = self.last_served_row.take() {
            self.prefetch_direct_callees(row, 0, PrefetchPolicy::Profile(pgo_weights), spec_limit, shared, out_callees, out_cached_ready);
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
        out_callees: &mut Covariant<'_, CapVec<(PooledJob, u64)>>,
        out_cached_ready: &mut Covariant<'_, CapVec<[u8; 32]>>,
    ) {
        let Some(row) = self.started.as_ref().and_then(|s| s.walk.row_of(&CodeSymbol(symbol))) else {
            return;
        };
        self.prefetch_direct_callees(row, 0, PrefetchPolicy::Profile(pgo_weights), spec_limit, shared, out_callees, out_cached_ready);
    }

    /// Advance exactly one wave edge. The coordinator schedules cached children
    /// at their own depth, just like completed worker jobs.
    #[expect(clippy::too_many_arguments, reason = "wave edge, profile, budget, shared front and two publication sinks")]
    pub(crate) fn prefetch_wave(
        &mut self,
        parent: [u8; 32],
        depth: u8,
        weights: &dyn PgoWeights,
        limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        front: Option<&blaze_ladder::front2::program::lazy::SharedLazyFrontHandle>,
        frontier: &mut crate::code_pool::ReachableWave<'a>,
        jobs: &mut Covariant<'_, CapVec<(PooledJob, u64)>>,
        cached: &mut Covariant<'_, CapVec<[u8; 32]>>,
    ) {
        let Some(row) = self.started.as_ref().and_then(|s| s.walk.row_of(&CodeSymbol(parent))) else {
            return;
        };
        if !(1..=COLD_SPEC_MAX_DEPTH).contains(&depth) {
            return;
        }
        self.prefetch_direct_callees(row, depth - 1, PrefetchPolicy::Wave { weights, front, parent, frontier }, limit, shared, jobs, cached);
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
        if !self.can_prefetch(spec_limit, in_flight_cap) {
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
                with alloc = self.held_errors.get().1 { self.held_errors.push((symbol, err)) };
                return SpeculativeBegin::Skipped;
            }
        };
        let (WalkRow(row), proof) = cleared.into_parts();
        let tabled = started.walk.tabled(row);
        let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
        let heavy = match heavy(&mut self.front, &mut started.heavy, &started.start) {
            Ok(heavy) => heavy,
            Err(err) => {
                with alloc = self.held_errors.get().1 { self.held_errors.push((symbol, err)) };
                return SpeculativeBegin::Skipped;
            }
        };
        self.front.set_local_enclosers(&mut heavy.maker, enclosers);
        match begin_walk_for_pool(
            &self.front,
            &mut started.walk,
            row,
            &heavy.ids,
            &mut *self.store,
            &self.builder,
            &mut heavy.maker,
            &mut started.scratch,
            shared,
        ) {
            Ok((body_ids::Begun::Stepped(one), _)) => {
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
                with alloc = self.ahead.get().1 { self.ahead.push(ahead_of_step(row, stepped, &started.scratch, self.alloc)) };
                SpeculativeBegin::CachedReady
            }
            Ok((body_ids::Begun::Make(pending), verify)) => {
                let job = make_pooled_job(&started.walk, &pending, proof, symbol, verify, shared);
                self.next_flight_seq = self.next_flight_seq.saturating_add(1);
                let seq = self.next_flight_seq;
                with alloc = self.in_flight.get().1 {
                    self.in_flight.push(InFlight {
                        pending,
                        proof,
                        symbol,
                        kind: FlightKind::Speculative,
                        spec_depth,
                        seq,
                    });
                }
                self.speculative_begun = self.speculative_begun.saturating_add(1);
                SpeculativeBegin::Begun(job)
            }
            Err(why) => {
                with alloc = self.held_errors.get().1 { self.held_errors.push((symbol, ParentError::Walk { symbol, why })) };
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
    /// Profile mode can pass through cached wrappers, applying source-size and depth gates
    /// to unweighted edges. Wave mode filters each edge before touching the store and leaves
    /// all recursion to the coordinator. Both bound deeper unweighted fanout per parent.
    #[expect(clippy::too_many_arguments, reason = "bounded cold/PGO callee prefetch takes row, depth, weights, limit, shared alloc, and two sinks")]
    fn prefetch_direct_callees(
        &mut self,
        row: usize,
        parent_depth: u8,
        mut policy: PrefetchPolicy<'_, 'a>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_callees: &mut Covariant<'_, CapVec<(PooledJob, u64)>>,
        out_cached_ready: &mut Covariant<'_, CapVec<[u8; 32]>>,
    ) {
        let pgo_weights = match &policy {
            PrefetchPolicy::Profile(weights) => *weights,
            PrefetchPolicy::Wave { weights, .. } => Some(*weights),
        };
        let wave = matches!(policy, PrefetchPolicy::Wave { .. });
        let cold_run = !wave && pgo_weights.map_or(true, PgoWeights::is_empty);
        let only_hot_weighted = !wave && (parent_depth >= COLD_SPEC_MAX_DEPTH || (parent_depth > 0 && !cold_run));
        if only_hot_weighted && cold_run {
            return;
        }
        let cold_limit = cold_spec_limit(spec_limit);
        let active_cap = if cold_run { cold_limit } else { spec_limit };
        if !self.can_prefetch(spec_limit, active_cap) {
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
            if out_callees.len() >= spec_limit || !self.can_prefetch(spec_limit, active_cap) {
                break;
            }
            let cur_row = expand_queue[eq_idx];
            eq_idx += 1;
            let tail = match &mut policy {
                PrefetchPolicy::Wave { parent, frontier, .. } => frontier.take_tail(*parent, parent_depth),
                PrefetchPolicy::Profile(_) => None,
            };
            let resumed = tail.is_some();
            let mut cursor = 0;
            callees.clear();
            if let Some(tail) = tail {
                callees = tail.callees;
                cursor = tail.cursor;
                cold_begun = tail.cold_begun;
            } else if let Some(started) = self.started.as_ref() {
                for &callee in started.walk.declared(cur_row) {
                    let Ok(idx) = usize::try_from(callee) else { continue };
                    if started.walk.kind(idx) == RowKind::Instance && (wave || started.walk.how(idx) == How::Waiting) {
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
                callees.sort_by(|a, b| b.3.cmp(&a.3));
            }
            for edge in cursor..callees.len() {
                let (callee, sym, tabled, weight) = callees[edge];
                let unweighted = weight < hot_threshold;
                if unweighted && (!wave || parent_depth > 0) && cold_begun >= cold_fanout {
                    break;
                }
                let cap = if unweighted && !wave { cold_limit } else { spec_limit };
                if out_callees.len() >= spec_limit || !self.can_prefetch(spec_limit, cap) {
                    if let PrefetchPolicy::Wave { parent, frontier, .. } = &mut policy {
                        frontier.pause(*parent, parent_depth, WaveTail { callees, cursor: edge, cold_begun });
                        return;
                    }
                    break;
                }
                match &mut policy {
                    PrefetchPolicy::Wave { front, parent, frontier, .. } => {
                        if !frontier.direct(*parent, sym) {
                            continue;
                        }
                        if crate::code_pool::Locality::cold(tabled, *front, || self.name_of(sym)) {
                            continue;
                        }
                        if self.started.as_ref().map_or(false, |s| s.walk.how(callee) != How::Waiting) {
                            frontier.shorten(sym, next_depth);
                            continue;
                        }
                    }
                    PrefetchPolicy::Profile(_) => {
                        if unweighted && self.front.item_text_bytes(tabled).map_or(false, |len| len > cold_max_bytes) {
                            continue;
                        }
                    }
                }
                match self.try_begin_speculative(callee, next_depth, spec_limit, cap, shared) {
                    SpeculativeBegin::Begun(job) => {
                        self.tally.wave_resumed_jobs += usize::from(resumed);
                        cold_begun += usize::from(unweighted);
                        with alloc = out_callees.get().1 { out_callees.push((job, weight)) };
                    }
                    SpeculativeBegin::CachedReady => {
                        with alloc = out_cached_ready.get().1 { out_cached_ready.push(sym) };
                        if wave {
                            cold_begun += usize::from(unweighted);
                        } else if cached_steps < MAX_CACHED_PASSTHROUGH_STEPS {
                            cached_steps += 1;
                            with alloc = self.alloc { expand_queue.push(callee); }
                        }
                    }
                    SpeculativeBegin::Skipped => {}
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
        out_jobs: &mut Covariant<'_, CapVec<(PooledJob, u64)>>,
        out_cached_ready: &mut Covariant<'_, CapVec<([u8; 32], u64)>>,
    ) -> usize {
        if !self.can_prefetch(spec_limit, spec_limit) {
            return 0;
        }
        if prior_symbols.is_none() && pgo_weights.map_or(true, PgoWeights::is_empty) {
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
        while steps < MAX_WARMUP_FRONTIER_STEPS {
            let Some(started) = self.started.as_mut() else { break };
            if placed_at >= started.walk.len() {
                break;
            }
            if started.walk.how(placed_at) == How::Waiting {
                if let Some(cleared) = Cleared::placed(&started.walk, self.placed.as_slice(), placed_at) {
                    let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                        placed_at += 1;
                        continue;
                    };
                    steps += 1;
                    let rsym = started.walk.symbol(r).0;
                    match started.walk.step_placed::<RunError>(
                        r,
                        placed_key,
                        &*self.store,
                        self.front.form(),
                        MOST_WALKED,
                        &mut started.scratch,
                    ) {
                        Ok(body_ids::PlacedStep::Stepped(_)) => {}
                        Ok(body_ids::PlacedStep::Evicted { .. }) => {
                            remove_placed(&mut self.placed, rsym);
                            self.tally.placed_evicted = self.tally.placed_evicted.saturating_add(1);
                        }
                        Err(why) => {
                            bstd::error::ignored(why, Ignore::SpeculativePrewarm);
                        }
                    }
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
                    if let Some(weight) = eligible_weight(sym) {
                        if seen_rows.insert(row, ()).is_none() {
                            with alloc = alloc {
                                frontier.push((row, sym, weight));
                            }
                        }
                    }
                }
            }
        }

        // 3. Bounded best-first BFS expansion (`steps < MAX_WARMUP_FRONTIER_STEPS`, Rule 18).
        let initial_out_jobs = out_jobs.len();
        while !frontier.is_empty()
            && steps < MAX_WARMUP_FRONTIER_STEPS
            && !self.speculation_full(spec_limit)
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
                    with alloc = out_cached_ready.get().1 { out_cached_ready.push((sym, weight)) };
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
                                let rsym = started.walk.symbol(r).0;
                                match started.walk.step_placed::<RunError>(
                                    r,
                                    placed_key,
                                    &*self.store,
                                    self.front.form(),
                                    MOST_WALKED,
                                    &mut started.scratch,
                                ) {
                                    Ok(body_ids::PlacedStep::Stepped(_)) => {
                                        with alloc = alloc {
                                            expand_queue.push(r);
                                        }
                                    }
                                    Ok(body_ids::PlacedStep::Evicted { .. }) => {
                                        remove_placed(&mut self.placed, rsym);
                                        self.tally.placed_evicted = self.tally.placed_evicted.saturating_add(1);
                                    }
                                    Err(why) => {
                                        bstd::error::ignored(why, Ignore::SpeculativePrewarm);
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
                    with alloc = out_jobs.get().1 { out_jobs.push((job, weight)) };
                }
                SpeculativeBegin::Skipped => {}
            }
        }
        out_jobs.len().saturating_sub(initial_out_jobs)
    }

    /// Finishes an in-flight pooled row (`symbol`) whose code `entry` was built by a Tier-0 worker.
    /// Stores the result in `self.ahead` (and puts it into `self.store` under its key), persists
    /// an optional side-car `BLZLIR03` payload into CAS, appends newly discovered uncached direct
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
        poly_artifact: Option<&blaze_ladder::code_records::PolyCanonicalArtifact>,
        pgo_weights: Option<&dyn PgoWeights>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_callees: &mut Covariant<'_, CapVec<(PooledJob, u64)>>,
        out_cached_ready: &mut Covariant<'_, CapVec<[u8; 32]>>,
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
        let one = match started.walk.finish_with_poly::<RunError>(
            pending,
            entry,
            poly_artifact,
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
                        with alloc = self.held_errors.get().1 { self.held_errors.push((symbol, err)) };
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
                let kept = with alloc = self.alloc { Covariant::new(CapVec::from_slice(entry), self.alloc) };
                Ahead::Made { row: WalkRow(row), made, entry: kept }
            }
        };
        with alloc = self.ahead.get().1 { self.ahead.push(kept) };
        let parent_depth = if kind == FlightKind::Demand { 0 } else { spec_depth };
        self.prefetch_direct_callees(
            row,
            parent_depth,
            PrefetchPolicy::Profile(pgo_weights),
            spec_limit,
            shared,
            out_callees,
            out_cached_ready,
        );
        Ok(true)
    }

    /// Completes an in-flight pooled row whose deferred CAS verification returned
    /// [`crate::code_pool::CompileSuccess::VerifiedHit`] on a parallel worker: records
    /// `(key, under)` in `BZTV`, advances `Walk` via [`crate::build::walk_cache::VerifiedHitNoopStore`]
    /// with zero redundant CAS write or re-walk, stages `Ahead::Found`, and prefetches callees.
    #[expect(clippy::too_many_arguments, reason = "completes one worker-verified hit with PGO map, limit, shared alloc, and two callee sinks")]
    pub(crate) fn finish_pooled_verified_hit(
        &mut self,
        symbol: [u8; 32],
        key: CodeKey,
        under: CodeKey,
        pgo_weights: Option<&dyn PgoWeights>,
        spec_limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        out_callees: &mut Covariant<'_, CapVec<(PooledJob, u64)>>,
        out_cached_ready: &mut Covariant<'_, CapVec<[u8; 32]>>,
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
        let entry_bytes = match self.store.get(under) {
            Ok(Some(bytes)) => bytes,
            Ok(None) => {
                started
                    .walk
                    .abandon::<RunError>(pending)
                    .map_err(|why| ParentError::Walk { symbol, why })?;
                return Err(ParentError::Store {
                    symbol,
                    why: blaze_ladder::code_records::StoreError::Failed {
                        key: under,
                        what: "worker-verified code entry missing from store",
                    },
                });
            }
            Err(why) => {
                started
                    .walk
                    .abandon::<RunError>(pending)
                    .map_err(|err| ParentError::Walk { symbol, why: err })?;
                return Err(ParentError::Store { symbol, why });
            }
        };
        self.front.record_verified(
            &mut heavy.maker,
            &heavy.ids,
            key,
            under,
            tabled,
            started.walk.name(row),
            entry_bytes,
        );
        let mut noop_store = crate::build::walk_cache::VerifiedHitNoopStore;
        let finish_res = started.walk.finish::<RunError>(
            pending,
            entry_bytes,
            &heavy.ids,
            &mut noop_store,
            self.front.form(),
            MOST_WALKED,
            &mut started.scratch,
        );
        if let Err(why) = finish_res {
            let err = ParentError::Walk { symbol, why };
            match kind {
                FlightKind::Demand => return Err(err),
                FlightKind::Speculative => {
                    with alloc = self.held_errors.get().1 { self.held_errors.push((symbol, err)) };
                    return Ok(true);
                }
            }
        }
        if kind == FlightKind::Demand {
            say_how(&self.cx.span(FIRST_CALL_SPAN), &self.front, Stepped::Found(under));
        }
        with alloc = self.ahead.get().1 { self.ahead.push(Ahead::Found { row: WalkRow(row), key: under }) };
        let parent_depth = if kind == FlightKind::Demand { 0 } else { spec_depth };
        self.prefetch_direct_callees(
            row,
            parent_depth,
            PrefetchPolicy::Profile(pgo_weights),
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
                with alloc = self.held_errors.get().1 { self.held_errors.push((symbol, refusal)) };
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
    pub(crate) fn made(
        &mut self,
        entry: &[u8],
        poly_artifact: Option<&blaze_ladder::code_records::PolyCanonicalArtifact>,
    ) -> Result<(), ParentError> {
        let sym = self.last_asked.take().ok_or_else(|| ParentError::NothingAsked)?;
        let pos = self.in_flight.iter().position(|f| f.symbol == sym).ok_or_else(|| ParentError::NothingAsked)?;
        let InFlight { pending, symbol, .. } = self.in_flight.remove_swap(pos);
        let started = self.started.as_mut().ok_or_else(|| ParentError::NothingAsked)?;
        let heavy = started.heavy.as_mut().ok_or_else(|| ParentError::NothingAsked)?;
        let row = pending.row();
        let one = started
            .walk
            .finish_with_poly::<RunError>(
                pending, entry, poly_artifact, &heavy.ids, &mut *self.store, self.front.form(), MOST_WALKED, &mut started.scratch,
            )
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
                let kept = with alloc = self.alloc { Covariant::new(CapVec::from_slice(entry), self.alloc) };
                Ahead::Made { row: WalkRow(row), made, entry: kept }
            }
        };
        with alloc = self.ahead.get().1 { self.ahead.push(kept) };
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

    /// A reached function has enough instance information to answer its first call.
    pub(crate) fn has_function_row(&self, symbol: CodeSymbol) -> bool {
        self.started.as_ref().map_or(false, |started| started.walk.row_of(&symbol).is_some())
    }

    /// Whether the body ids and the maker have been made.
    pub(crate) fn is_heavy(&self) -> bool {
        self.started.as_ref().map_or(false, |started| started.heavy.is_some())
    }

    pub(crate) fn tally(&self) -> Tally {
        let mut t = self.tally;
        if let Some(heavy) = self.started.as_ref().and_then(|s| s.heavy.as_ref()) {
            let (make_ns, verify_ns, quotient_hits) = self.front.maker_stats(&heavy.maker);
            t.quotient_hits += quotient_hits;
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
    ///   into the `BZEX01` boot image slab;
    /// - CAS misses (`Begun::Make(pending)`) are edited/new functions whose `pending` row is
    ///   abandoned immediately so they stay stubbed in `BZEX01` and compile lazily on demand.
    ///
    /// Every stepped row is also queued in `self.ahead` so if `BZEX01` construction is skipped,
    /// `Lazy::publication` serves those rows without double-stepping.
    pub(crate) fn collect_unchanged_workspace_groups<'g>(
        &mut self,
        symbols: &[Symbol],
        already_placed: &[([u8; 32], Runnable, CodeKey)],
        available_statics_in: &[[u8; 32]],
        alloc: Alloc<'g>,
    ) -> Result<Covariant<'g, CapVec<(OwnedGroup<'g>, Runnable)>>, ParentError> {
        let mut out: Covariant<'g, CapVec<(OwnedGroup<'g>, Runnable)>> = Covariant::new(CapVec::new(), alloc);
        if symbols.is_empty() {
            return Ok(out);
        }
        let Lazy { front, folder, store, builder, alloc: lazy_alloc, started, ahead, tally, held_errors, .. } = self;
        let started = ensure(started, front, *lazy_alloc)?;
        let personality = started.start.head().personality;
        let builder = *builder;

        let mut placed_set: Set<[u8; 32], BuildKeyHasher, Alloc<'g>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(already_placed.len()) });
        let mut placed_sorted: Covariant<'g, CapVec<([u8; 32], Runnable, CodeKey)>> = with alloc = alloc { Covariant::new(CapVec::with_capacity(already_placed.len()), alloc) };
        for &(sym, proof, key) in already_placed {
            placed_set.insert(sym);
            with alloc = placed_sorted.get().1 { placed_sorted.push((sym, proof, key)) };
        }
        placed_sorted.sort_unstable_by_key(|p| p.0);

        let mut avail_statics: Set<[u8; 32], BuildKeyHasher, Alloc<'g>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(available_statics_in.len().saturating_add(16)) });
        avail_statics.insert(run_tls_descriptor());
        for &st in available_statics_in {
            avail_statics.insert(st);
        }

        // 1. Step any already-placed closed rows reachable from the roots directly from their
        // verified `CodeKey` (Rule 74 `verify-once`, zero `verify_instance`) so their callees
        // (including unchanged workspace functions in `symbols`) become visible in `started.walk`.
        {
            let mut at = 0usize;
            while at < started.walk.len() {
                let placed = (started.walk.how(at) == How::Waiting)
                    .then(|| Cleared::placed(&started.walk, placed_sorted.as_slice(), at)).flatten();
                if let Some(cleared) = placed {
                    let (WalkRow(row), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                        at += 1;
                        continue;
                    };
                    match started.walk.step_placed::<RunError>(
                        row,
                        placed_key,
                        &**store,
                        front.form(),
                        MOST_WALKED,
                        &mut started.scratch,
                    ) {
                        Ok(body_ids::PlacedStep::Stepped(_)) => {}
                        Ok(body_ids::PlacedStep::Evicted { .. }) => {
                            tally.placed_evicted = tally.placed_evicted.saturating_add(1);
                        }
                        Err(why) => return Err(ParentError::Walk { symbol: started.walk.symbol(row).0, why }),
                    }
                }
                at += 1;
            }
        }

        // 2. Bounded multi-pass scan over `symbols`: unchanged workspace callers stepped in pass k
        // reveal unchanged workspace callees in pass k + 1. Edited functions miss CAS and stay stubbed.
        const OVERLAY_PASSES_MOST: usize = 8;
        let mut attempted: Set<[u8; 32], BuildKeyHasher, Alloc<'g>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: Some(symbols.len()) });
        for _ in 0..OVERLAY_PASSES_MOST {
            let mut progressed = false;
            for &sym in symbols {
                if placed_set.contains(&sym.0) || attempted.contains(&sym.0) {
                    continue;
                }
                let Some(row) = started.walk.row_of(&CodeSymbol(sym.0)) else {
                    continue;
                };
                if started.walk.how(row) != How::Waiting || started.walk.kind(row) != RowKind::Instance {
                    continue;
                }
                attempted.insert(sym.0);
                let heavy_ref = heavy(front, &mut started.heavy, &started.start)?;
                let cleared = match Cleared::gated(front, &started.walk, &heavy_ref.ids, row) {
                    Ok(cleared) => cleared,
                    Err(why) => {
                        // Never fail speculatively before the child calls `sym`.
                        with alloc = held_errors.get().1 { held_errors.push((sym.0, why)) };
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
                            with alloc = ahead.get().1 { ahead.push(Ahead::Found { row: WalkRow(row), key: under }) };
                            under
                        }
                        body_ids::Stepped::Made(key) => {
                            front.record_made(&mut heavy_ref.maker, &heavy_ref.ids, CodeSymbol(sym.0), tabled, started.walk.name(row), started.scratch.made(), key, &builder);
                            with alloc = ahead.get().1 { ahead.push(ahead_of_step(row, Stepped::Made(Made::Put(key)), &started.scratch, *lazy_alloc)) };
                            continue;
                        }
                        body_ids::Stepped::Unkeyed(u) => {
                            with alloc = ahead.get().1 { ahead.push(ahead_of_step(row, Stepped::Made(Made::Unkeyed(u)), &started.scratch, *lazy_alloc)) };
                            continue;
                        }
                    },
                    Ok(body_ids::Begun::Make(pending)) => {
                        started.walk.abandon::<RunError>(pending).map_err(|why| ParentError::Walk { symbol: sym.0, why })?;
                        continue;
                    }
                    Err(why @ (WalkError::Store(_) | WalkError::Entry { .. })) => {
                        return Err(ParentError::Walk { symbol: sym.0, why });
                    }
                    Err(why) => {
                        with alloc = held_errors.get().1 { held_errors.push((sym.0, ParentError::Walk { symbol: sym.0, why })) };
                        continue;
                    }
                };
                progressed = true;

                // Finish reading the pin before installing any vtable pointers.
                let entry = store.get(under).map_err(|why| ParentError::Store { symbol: sym.0, why })?
                    .ok_or_else(|| ParentError::NotStored { symbol: sym.0 })?;
                let unread = |why| ParentError::Entry { symbol: sym.0, why };
                let decoded = DecodedEntry::read(front, &**store, under, entry).map_err(unread)?;
                let record = decoded.record(front).map_err(unread)?;
                let rec_id = RecordId(blaze_blake3::hash(record));
                let mut values: Covariant<'g, CapVec<u8>> = Covariant::new(CapVec::new(), alloc);
                if let Err(why) = prepare_publication(front, personality, Some(tabled), sym.0, record, decoded.proof(), &mut values) {
                    with alloc = held_errors.get().1 { held_errors.push((sym.0, why)) };
                    continue;
                }
                let mut named: Covariant<'g, CapVec<Symbol>> = Covariant::new(CapVec::new(), alloc);
                decoded.statics_named(front, &mut named).map_err(unread)?;
                let mut data: Covariant<'g, CapVec<Datum>> = Covariant::new(CapVec::new(), alloc);
                let mut new_statics = Covariant::new(blaze_hash::cap::Set::with_hasher(BuildKeyHasher::default()), alloc);
                decoded.each_vtable(front, sym.0, &mut |vtable, vbytes| {
                    if !avail_statics.contains(&vtable.0) {
                        let vrec = RecordId(blaze_blake3::hash(vbytes));
                        with alloc = data.get().1 { data.push(Datum { symbol: vtable, record: vrec }) };
                        with alloc = new_statics.get().1 { new_statics.insert(vtable.0); }
                    }
                    Ok(())
                })?;
                for datum in data.iter() {
                    folder.kept(datum.record, Kept::Vtable { under }, &mut **store)?;
                }
                // Resolve any newly reached static/thread-local dependencies from CAS (never making).
                let mut static_work: Covariant<'g, CapVec<usize>> = Covariant::new(CapVec::new(), alloc);
                for &d in started.walk.declared(row) {
                    let Ok(idx) = usize::try_from(d) else { continue };
                    if matches!(started.walk.kind(idx), RowKind::Static | RowKind::ThreadLocal)
                        && !avail_statics.contains(&started.walk.symbol(idx).0)
                    {
                        with alloc = static_work.get().1 { static_work.push(idx) };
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
                    let scleared = match Cleared::gated(front, &started.walk, &heavy_ref.ids, sat) {
                        Ok(scleared) => scleared,
                        Err(why) => {
                            with alloc = held_errors.get().1 { held_errors.push((sym.0, why)) };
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
                                with alloc = ahead.get().1 { ahead.push(Ahead::Found { row: WalkRow(srow), key: sunder }) };
                                sunder
                            }
                            body_ids::Stepped::Made(key) => {
                                with alloc = ahead.get().1 { ahead.push(ahead_of_step(srow, Stepped::Made(Made::Put(key)), &started.scratch, *lazy_alloc)) };
                                statics_ok = false;
                                break;
                            }
                            body_ids::Stepped::Unkeyed(u) => {
                                with alloc = ahead.get().1 { ahead.push(ahead_of_step(srow, Stepped::Made(Made::Unkeyed(u)), &started.scratch, *lazy_alloc)) };
                                statics_ok = false;
                                break;
                            }
                        },
                        Ok(body_ids::Begun::Make(pending)) => {
                            started.walk.abandon::<RunError>(pending).map_err(|why| ParentError::Walk { symbol: ssym, why })?;
                            statics_ok = false;
                            break;
                        }
                        Err(why @ (WalkError::Store(_) | WalkError::Entry { .. })) => {
                            return Err(ParentError::Walk { symbol: ssym, why });
                        }
                        Err(why) => {
                            with alloc = held_errors.get().1 { held_errors.push((sym.0, ParentError::Walk { symbol: ssym, why })) };
                            statics_ok = false;
                            break;
                        }
                    };
                    let sentry = store.get(sunder).map_err(|why| ParentError::Store { symbol: ssym, why })?
                        .ok_or_else(|| ParentError::NotStored { symbol: ssym })?;
                    let unread = |why| ParentError::Entry { symbol: ssym, why };
                    let sdatum = front.record_of(sentry).map_err(unread)?;
                    let srec = RecordId(blaze_blake3::hash(sdatum));
                    with alloc = data.get().1 { data.push(Datum { symbol: Symbol(ssym), record: srec }) };
                    with alloc = new_statics.get().1 { new_statics.insert(ssym); }
                    front.statics_named(sentry, &mut named).map_err(unread)?;
                    let first_vtable = data.len();
                    front.each_vtable(ssym, sentry, &mut |vtable, vbytes| {
                        if !avail_statics.contains(&vtable.0) && !new_statics.contains(&vtable.0) {
                            let vrec = RecordId(blaze_blake3::hash(vbytes));
                            with alloc = data.get().1 { data.push(Datum { symbol: vtable, record: vrec }) };
                            with alloc = new_statics.get().1 { new_statics.insert(vtable.0); }
                        }
                        Ok(())
                    })?;
                    folder.kept(srec, Kept::Static { under: sunder }, &mut **store)?;
                    for datum in data.iter().skip(first_vtable) {
                        folder.kept(datum.record, Kept::Vtable { under: sunder }, &mut **store)?;
                    }
                    for &d in started.walk.declared(srow) {
                        let Ok(idx) = usize::try_from(d) else { continue };
                        if matches!(started.walk.kind(idx), RowKind::Static | RowKind::ThreadLocal) {
                            with alloc = static_work.get().1 { static_work.push(idx) };
                        }
                    }
                }
                if !statics_ok {
                    continue;
                }
                named.sort_unstable();
                crate::guarded::dedup_sorted(&mut named);
                let all_named_available = named
                    .iter()
                    .all(|n| avail_statics.contains(&n.0) || new_statics.contains(&n.0));
                if !all_named_available {
                    continue;
                }
                for st in new_statics.iter() {
                    avail_statics.insert(*st);
                }
                with alloc = out.get().1 {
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
            }
            if !progressed {
                break;
            }
        }
        Ok(out)
    }

    /// Marks overlaid unchanged-workspace groups as already loaded into the child via `BZEX01`,
    /// keeping `self.folder`, `self.placed`, `self.told`, `self.ahead`, and `self.tally` in sync.
    pub(crate) fn note_boot_image_overlay_loaded(&mut self, groups: &[(OwnedGroup<'_>, Runnable)]) {
        let mut rows = 0usize;
        for (group, proof) in groups {
            let code = group.code;
            self.folder.note_preloaded(code.record, Some(code.key));
            with alloc = self.placed.get().1 { self.placed.push((code.symbol.0, *proof, code.key)) };
            rows += 1;
            for datum in group.data.iter() {
                self.told.insert(datum.symbol.0);
                rows += 1;
            }
        }
        self.placed.sort_unstable_by_key(|p| p.0);
        crate::engine_listing_record::dedup_sorted_by_key(&mut self.placed, |p| p.0);
        if let Some(started) = self.started.as_ref() {
            let placed = &self.placed;
            let told = &self.told;
            let mut kept = 0;
            for read in 0..self.ahead.len() {
                let sym = started.walk.symbol(self.ahead[read].row().0).0;
                if placed.binary_search_by_key(&sym, |p| p.0).is_err() && !told.contains(&sym) {
                    if kept != read {
                        self.ahead.swap(kept, read);
                    }
                    kept += 1;
                }
            }
            self.ahead.truncate(kept);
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

    /// Live patches and ordinary demand answers share one delivery history per child.
    pub(crate) fn folder_mut(&mut self) -> &mut D {
        &mut self.folder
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
    /// from the exact record previously admitted for this target.
    pub(crate) fn resolve_opt_positions(
        &mut self,
        symbol: [u8; 32],
        record: VerifiedRecordBytes<'_>,
        values: &mut Covariant<'_, CapVec<u8>>,
    ) -> Result<(), ParentError> {
        self.front.for_verified_publication(symbol, record, false, values)?;
        Ok(())
    }

    /// Derives the CAS key of a `BLZLIR03` payload when
    /// `self.started` and `heavy` already exist and `sym` already has a row in the walk.
    /// NEVER calls `ensure`, `heavy`, `step`, or `build_blzlir` (strictly sub-millisecond).
    pub(crate) fn cached_blzlir_key(
        &self,
        sym: [u8; 32],
        base_key: [u8; 32],
        producer: blaze_ladder::run::make_one::export_lto::LtoProducerId,
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
    ) -> Option<blaze_cas::Key> {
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
        let lir_key = LirKeyCtx::from_body(producer, machine, code, body)
            .key_for(CodeKey(blaze_ids::ContentId(base_key)));
        Some(blaze_cas::Key(blaze_ids::ContentId(lir_key)))
    }

    /// Prepares an owned, `Send` [`BlzlirJob`] descriptor for background `TierUpJob::LowerAndOptimize`
    /// when `BLZLIR03` is not yet in CAS (never blocking the parent loop on LIR lowering).
    /// Steps placed rows from CAS to discover `sym` without starting a baseline compile.
    pub(crate) fn begin_blzlir_job(
        &mut self,
        sym: [u8; 32],
        base_key: [u8; 32],
        producer: blaze_ladder::run::make_one::export_lto::LtoProducerId,
        machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
        shared: blaze_own::SharedAlloc<'static>,
    ) -> Result<TierUpPlan<BlzlirJob>, ParentError> {
        let code = CodeSymbol(sym);
        let started = ensure(&mut self.started, &mut self.front, self.alloc)?;
        if started.walk.row_of(&code).is_none() && self.placed.binary_search_by_key(&sym, |p| p.0).is_ok() {
            let mut at = 0usize;
            while started.walk.row_of(&code).is_none() && at < started.walk.len() {
                if started.walk.how(at) == How::Waiting {
                    if let Some(cleared) = Cleared::placed(&started.walk, self.placed.as_slice(), at) {
                        let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                            at += 1;
                            continue;
                        };
                        let rsym = started.walk.symbol(r).0;
                        match started.walk.step_placed::<RunError>(
                            r,
                            placed_key,
                            &*self.store,
                            self.front.form(),
                            MOST_WALKED,
                            &mut started.scratch,
                        ) {
                            Ok(body_ids::PlacedStep::Stepped(_)) => {}
                            Ok(body_ids::PlacedStep::Evicted { .. }) => {
                                remove_placed(&mut self.placed, rsym);
                                self.tally.placed_evicted = self.tally.placed_evicted.saturating_add(1);
                            }
                            Err(why) => return Err(ParentError::Walk { symbol: rsym, why }),
                        }
                    }
                }
                at += 1;
            }
        }
        let Some(row) = started.walk.row_of(&code) else {
            return Ok(TierUpPlan::Unavailable);
        };
        if started.walk.kind(row) != RowKind::Instance {
            return Ok(TierUpPlan::NonInstance);
        }
        let tabled = started.walk.tabled(row);
        let heavy_ref = heavy(&mut self.front, &mut started.heavy, &started.start)?;
        let cleared = match Cleared::placed(&started.walk, self.placed.as_slice(), row) {
            Some(cleared) => cleared,
            None => Cleared::gated(&mut self.front, &started.walk, &heavy_ref.ids, row)?,
        };
        let (_, proof) = cleared.into_parts();
        let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
        let lir_cas_key = heavy_ref.ids.body_check(tabled).and_then(|body| {
            (!body.reads.is_empty()).then(|| {
                LirKeyCtx::from_body(producer, machine, code, body)
                    .key_for(CodeKey(blaze_ids::ContentId(base_key)))
            })
        });
        let raw_name = started.walk.name(row);
        let mut name = Vec::with_capacity_in(raw_name.len(), shared);
        name.extend_from_slice(raw_name);
        Ok(TierUpPlan::Ready(BlzlirJob { symbol: sym, base_key, tabled, name, proof, enclosers, lir_cas_key }))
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

    /// Appends the CAS key of every currently-placed code row (`self.placed`) into `out` so
    /// `keep_program` and `keep_warm_boot_image_with_placed` keep them reachable under GC.
    pub(crate) fn collect_placed_code_keys<A: Allocator>(&self, out: &mut std::vec::Vec<blaze_cas::Key, A>) {
        for &(_, _, key) in self.placed.iter() {
            out.push(blaze_cas::Key(key.0));
        }
    }

    /// `groups` placed ahead from today's start list: each code row's symbol among the placed
    /// with the list's proof (the walk steps such a row only to reach a callee), each datum's
    /// among the statics told (a later record reaching it sends it again never), each row
    /// reached and found.
    fn placed(&mut self, groups: &[TodayGroup<'_>]) {
        let mut rows = 0usize;
        for group in groups {
            with alloc = self.placed.get().1 { self.placed.push((group.code().symbol.0, Runnable::listed(group), group.code().key)) };
            rows += 1;
            for datum in group.view().data() {
                self.told.insert(datum.symbol.0);
                rows += 1;
            }
        }
        self.placed.sort_unstable_by_key(|placed| placed.0);
        crate::engine_listing_record::dedup_sorted_by_key(&mut self.placed, |p| p.0);
        self.tally.reached += rows;
        self.tally.found += rows;
        self.front.watch().see(Step::Placed { rows: u32::try_from(rows).unwrap_or(u32::MAX) });
    }
}

/// The walk names a crash's places while it is alive (own_process.rs builds the report before
/// the walk is dropped).
impl<F: Front, D: Folder> crate::run_fault::Places<std::boxed::Box<str>> for Lazy<'_, '_, F, D> {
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

/// Removes `sym` from the sorted `placed` table while preserving sort order.
fn remove_placed(placed: &mut CapVec<([u8; 32], Runnable, CodeKey)>, sym: [u8; 32]) {
    if let Ok(pos) = placed.binary_search_by_key(&sym, |p| p.0) {
        let _ = placed.remove_shift(pos);
    }
}

/// Steps a placed row from its verified `placed_key` (Rule 74 `verify-once`, zero
/// `verify_instance`). If the entry is absent from CAS (e.g. evicted by disk-cap GC), evicts
/// the stale entry from `placed`, bumps `tally.placed_evicted`, and recomputes the row cleanly
/// via [`Walk::one`] so its declared callees are expanded and the missing CAS entry self-heals.
#[expect(clippy::too_many_arguments, reason = "placed-row self-healing step needs the walk, store, front end, builder, and tally")]
fn step_placed_or_recompute<'a, F: Front>(
    started: &mut Started<'a, F::Start, F::Ids, F::Maker>,
    placed: &mut Covariant<'a, CapVec<([u8; 32], Runnable, CodeKey)>>,
    front: &mut F,
    store: &mut dyn CodeStore,
    builder: &Builder,
    tally: &mut Tally,
    row: usize,
    placed_key: CodeKey,
) -> Result<(), ParentError> {
    let sym = started.walk.symbol(row).0;
    match started
        .walk
        .step_placed::<RunError>(row, placed_key, store, front.form(), MOST_WALKED, &mut started.scratch)
        .map_err(|why| ParentError::Walk { symbol: sym, why })?
    {
        body_ids::PlacedStep::Stepped(_) => Ok(()),
        body_ids::PlacedStep::Evicted { .. } => {
            remove_placed(placed, sym);
            tally.placed_evicted = tally.placed_evicted.saturating_add(1);
            let tabled = started.walk.tabled(row);
            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&started.walk, row, tabled);
            let heavy_ref = heavy(front, &mut started.heavy, &started.start)?;
            let cleared = Cleared::gated(front, &started.walk, &heavy_ref.ids, row)?;
            let (WalkRow(r), proof) = cleared.into_parts();
            front.set_local_enclosers(&mut heavy_ref.maker, enclosers);
            let stepped = crate::code_pool::CodePool::walk_one(
                &mut started.walk,
                r,
                &heavy_ref.ids,
                store,
                builder,
                &builder.producer,
                &mut heavy_ref.maker,
                &proof,
                front.form(),
                MOST_WALKED,
                &mut started.scratch,
            )
            .map_err(|why| ParentError::Walk { symbol: sym, why })?
            .stepped;
            match stepped {
                body_ids::Stepped::Found(_) => {}
                body_ids::Stepped::Made(key) => {
                    tally.made = tally.made.saturating_add(1);
                    front.record_made(
                        &mut heavy_ref.maker,
                        &heavy_ref.ids,
                        CodeSymbol(sym),
                        tabled,
                        started.walk.name(r),
                        started.scratch.made(),
                        key,
                        builder,
                    );
                }
                body_ids::Stepped::Unkeyed(_) => {
                    tally.made = tally.made.saturating_add(1);
                    tally.unkeyed = tally.unkeyed.saturating_add(1);
                }
            }
            Ok(())
        }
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
    Cleared::gated(front, &started.walk, &heavy.ids, row)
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
    ahead: &mut Covariant<'a, CapVec<Ahead<'a>>>,
    in_flight: &mut Covariant<'a, CapVec<InFlight>>,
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
    match begin_walk_for_pool(
        front,
        &mut started.walk,
        row,
        &heavy.ids,
        store,
        builder,
        &mut heavy.maker,
        &mut started.scratch,
        shared,
    )
    .map_err(|why| ParentError::Walk { symbol, why })?
    {
        (body_ids::Begun::Stepped(one), _) => {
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
                with alloc = ahead.get().1 { ahead.push(ahead_of_step(row, stepped, &started.scratch, alloc)) };
            }
            Ok(None)
        }
        (body_ids::Begun::Make(pending), verify) => {
            let job = make_pooled_job(&started.walk, &pending, proof, symbol, verify, shared);
            *next_flight_seq = next_flight_seq.saturating_add(1);
            with alloc = in_flight.get().1 {
                in_flight.push(InFlight {
                    pending,
                    proof,
                    symbol,
                    kind,
                    spec_depth: 0,
                    seq: *next_flight_seq,
                });
            }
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
    pooled: Option<(&mut Covariant<'a, CapVec<InFlight>>, &mut Option<[u8; 32]>, &mut u64)>,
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
                    with alloc = in_flight.get().1 {
                        in_flight.push(InFlight {
                            pending,
                            proof,
                            symbol,
                            kind: FlightKind::Demand,
                            spec_depth: 0,
                            seq: *next_flight_seq,
                        });
                    }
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
            let entry = with alloc = alloc { Covariant::new(CapVec::from_slice(scratch.made()), alloc) };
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
    ahead: &mut Covariant<'a, CapVec<Ahead<'a>>>,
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
    in_flight: &mut Covariant<'a, CapVec<InFlight>>,
    last_asked: &mut Option<[u8; 32]>,
    next_flight_seq: &mut u64,
    ahead: &mut Covariant<'a, CapVec<Ahead<'a>>>,
    top_compile: &mut Option<crate::compile_stats::CompileTopStats>,
    told: &Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    readying: &mut Covariant<'_, CapVec<usize>>,
    row: usize,
    alloc: Alloc<'a>,
) -> Result<bool, ParentError> {
    readying.clear();
    with alloc = readying.get().1 { readying.push(row) };
    let mut next = 0;
    while next < readying.len() {
        let at = readying[next];
        next += 1;
        match started.walk.how(at) {
            How::Making => return Ok(false),
            How::Waiting => {
                let cleared = clear(front, started, at)?;
                match step(cx, front, started, store, builder, Codes::Pooled, Some((in_flight, last_asked, next_flight_seq)), top_compile, cleared)? {
                    Took::Stepped(stepped) => with alloc = ahead.get().1 { ahead.push(ahead_of_step(at, stepped, &started.scratch, alloc)) },
                    Took::Begun => return Ok(false),
                }
            }
            How::Done(_) => {}
        }
        // Done now (stepped here, kept ahead, or served before): its declared rows are read.
        for &callee in started.walk.declared(at) {
            let callee = bstd::int::idx(callee);
            if matches!(started.walk.kind(callee), RowKind::Static | RowKind::ThreadLocal)
                && !told.contains(&started.walk.symbol(callee).0)
                && !readying.contains(&callee)
            {
                with alloc = readying.get().1 { readying.push(callee) };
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
fn callees(walk: &Walk<'_>, row: usize, declares: &mut Covariant<'_, CapVec<Symbol>>, told: &mut Set<[u8; 32], BuildKeyHasher, Alloc<'_>>, statics: &mut Covariant<'_, CapVec<usize>>) {
    for &callee in walk.declared(row) {
        let callee = bstd::int::idx(callee);
        let symbol = walk.symbol(callee).0;
        match walk.kind(callee) {
            RowKind::Instance => with alloc = declares.get().1 { declares.push(Symbol(symbol)) },
            // A thread-local's row is its template's datum, sent as a static's is.
            RowKind::Static | RowKind::ThreadLocal => {
                if told.insert(symbol) {
                    with alloc = statics.get().1 { statics.push(callee) };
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

/// Inlining can import function targets from a callee whose baseline was never walked.
/// Every function target must already be resolvable before the optimized bytes can be sent.
pub(crate) fn opt_functions_known(
    view: &blaze_tier::record::RecordView<'_>,
    mut known: impl FnMut(CodeSymbol) -> bool,
) -> bool {
    (0..view.targets()).all(|i| {
        let target = view.target(i);
        target.space != Space::Func || known(target.symbol)
    })
}

/// A cached optimized record may use data already available to the child and functions the
/// parent can resolve. Return the exact data targets checked by the wire writer.
pub(crate) fn opt_publication_verified<'b>(
    proof: VerifiedRecordBytes<'b>,
    function_known: impl FnMut(CodeSymbol) -> bool,
    mut placed: impl FnMut(Symbol) -> bool,
    mut named: impl FnMut(Symbol),
) -> Result<Option<blaze_tier::record::RecordView<'b>>, blaze_tier::record::FormError> {
    let view = read_preverified(proof)?;
    if !opt_functions_known(&view, function_known) {
        return Ok(None);
    }
    let descriptor = run_tls_descriptor();
    let mut ready = true;
    blaze_ladder::code_records::statics::each_code_static_named(&view, |target| {
        let symbol = Symbol(target.0);
        ready = ready && (symbol.0 == descriptor || placed(symbol));
        named(symbol);
    });
    Ok(ready.then_some(view))
}

impl<F: Front, D: Folder> Resolve for Lazy<'_, '_, F, D> {
    #[cfg(test)]
    fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
        let mut values = Covariant::new(CapVec::new(), self.alloc);
        let answer = self.publication(symbol, &mut values)?;
        assert!(values.is_empty(), "the position-free model expected a plain publication");
        Ok(answer)
    }

    fn publication(&mut self, symbol: &Symbol, values: &mut Covariant<'_, CapVec<u8>>) -> Result<Resolved<'_>, ParentError> {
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
        // The pooled lookup already exhausted cached reachability for this need. In
        // particular, don't enter the single-ask forward walk to compile unrelated rows.
        if let Some(pos) = settled_unknown.iter().position(|s| *s == symbol.0) {
            settled_unknown.remove_swap(pos);
            return Ok(Resolved::Unknown);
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
            if started.walk.how(at) == How::Waiting {
                if let Some(cleared) = Cleared::placed(&started.walk, placed.as_slice(), at) {
                    let (WalkRow(r), _proof, Some(placed_key)) = cleared.into_placed_parts() else {
                        at += 1;
                        continue;
                    };
                    step_placed_or_recompute(started, placed, front, &mut **store, &builder, tally, r, placed_key)?;
                    row = started.walk.row_of(&code);
                }
            }
            at += 1;
        }
        // No instance the walk has reached: a special record of the run (the shim, the getter,
        // the ender), asked first, as it is never a row.
        if row.is_none() {
            if let Some(made) = started.start.special(&code, &builder, &mut **store, *alloc)? {
                cx.span(FIRST_CALL_SPAN).event(HOW_SPECIAL);
                let entry = store.get(made.key).map_err(|why| ParentError::Store { symbol: symbol.0, why })?.ok_or_else(|| ParentError::NotStored { symbol: symbol.0 })?;
                let unread = |why| ParentError::Entry { symbol: symbol.0, why };
                let decoded = DecodedEntry::read(front, &**store, made.key, entry).map_err(unread)?;
                let record = decoded.record(front).map_err(unread)?;
                prepare_publication(&mut *front, started.start.head().personality, None, symbol.0, record, decoded.proof(), values)?;
                let id = folder.file(record)?;
                started.list.clear();
                decoded.declared(front, &mut started.list).map_err(unread)?;
                if !started.list.statics().is_empty() || !started.list.thread_locals().is_empty() {
                    return Err(ParentError::SpecialStatic { symbol: symbol.0 });
                }
                decoded.statics_named(front, named).map_err(unread)?;
                named.sort_unstable();
                crate::guarded::dedup_sorted(named);
                for i in 0..started.list.len() {
                    let callee = started.walk.root::<RunError>(started.list.row(i), MOST_WALKED).map_err(|why| ParentError::Walk { symbol: symbol.0, why })?;
                    with alloc = declares.get().1 { declares.push(Symbol(started.walk.symbol(callee).0)) };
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
                    Took::Stepped(stepped) => {
                        let kept = ahead_of_step(at, stepped, &started.scratch, *alloc);
                        with alloc = ahead.get().1 { ahead.push(kept) };
                    }
                    // Its code comes later ([`Lazy::made`] keeps it ahead); the walk goes on then.
                    Took::Begun => return Ok(Resolved::Waiting),
                }
                row = started.walk.row_of(&code);
            }
            at += 1;
        }
        *walked = 0;
        let Some(row) = row else {
            // Otherwise wait only within the bounded in-flight window (`pick_unknown_in_flight`).
            if codes == Codes::Pooled {
                if let Some(waiting_on) =
                    pick_unknown_in_flight(symbol.0, started.walk.len(), in_flight.as_slice(), unknown_probes) {
                    *last_asked = Some(waiting_on);
                    return Ok(Resolved::Waiting);
                }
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
        let baseline_key = |target: &[u8; 32]| {
            match placed.binary_search_by_key(target, |p| p.0) {
                Ok(i) => Some(placed[i].2.0.0),
                Err(_) => started.walk.row_of(&CodeSymbol(*target)).and_then(|i| started.walk.key(i)).map(|key| key.0.0),
            }
        };
        let opt_candidate = front.opt_record_for(*symbol, key, &baseline_key, opt_buf)?;
        let unread = |why| ParentError::Entry { symbol: symbol.0, why };
        let decoded = DecodedEntry::read(front, &**store, key, entry).map_err(unread)?;
        decoded.statics_named(front, named).map_err(unread)?;
        callees(&started.walk, row, declares, told, statics);
        decoded.each_vtable(front, symbol.0, &mut |vtable, datum| {
            if told.insert(vtable.0) {
                with alloc = data.get().1 { data.push(Datum { symbol: vtable, record: folder.file(datum)? }) };
                if opt_candidate.is_some() {
                    let view = blaze_code::datum::DatumView::read(datum)
                        .map_err(|why| ParentError::Entry { symbol: symbol.0, why: EntryError::VtableDatum(why) })?;
                    blaze_ladder::code_records::statics::each_datum_static_named(&view, |target| with alloc = last_start_named.get().1 { last_start_named.push(Symbol(target.0)) });
                }
            }
            Ok(())
        })?;
        // The datum walk reuses scratch. A keyed entry can be read by key after it; only an
        // unkeyed entry made into scratch must be saved.
        let served = match served {
            Served::MadeNow(Made::Put(key)) if !statics.is_empty() => Served::Found(key),
            Served::MadeNow(made) if !statics.is_empty() => Served::MadeAhead(made, Covariant::new(with alloc = *alloc { CapVec::from_slice(entry) }, *alloc)),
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
            with alloc = data.get().1 { data.push(Datum { symbol: Symbol(static_), record: filed }) };
            front.statics_named(entry, named).map_err(|why| ParentError::Entry { symbol: static_, why })?;
            callees(&started.walk, at, declares, told, statics);
            let svtables = data.len();
            front.each_vtable(static_, entry, &mut |vtable, vdatum| {
                if told.insert(vtable.0) {
                    with alloc = data.get().1 { data.push(Datum { symbol: vtable, record: folder.file(vdatum)? }) };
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
        let decoded = DecodedEntry::read(front, &**store, key, entry).map_err(unread)?;
        let baseline = decoded.record(front).map_err(unread)?;
        // The entire baseline data batch is now filed. An optimized record can use any of it
        // or previously sent data. Keep exact names for the wire, and baseline names for replay.
        let personality = started.start.head().personality;
        let candidate = if let Some(proof) = opt_candidate {
            opt_publication_verified(
                proof,
                |target| started.walk.row_of(&target).is_some() || placed.binary_search_by_key(&target.0, |p| p.0).is_ok(),
                |target| told.contains(&target.0),
                |target| with alloc = last_start_named.get().1 { last_start_named.push(target) },
            ).map_err(|why| ParentError::Decode { symbol: symbol.0, why })?
        } else {
            None
        };
        let opt_proof = match candidate {
            Some(view) => {
                let usable = personality.is_some() || !view.unwind().map_err(|why| ParentError::Unwind { symbol: symbol.0, why })?.lands();
                usable.then(|| view.verified_bytes())
            }
            None => None,
        };
        let opt_hit = opt_proof.is_some();
        if opt_candidate.is_some() && !opt_hit {
            front.opt_rejected_target();
        }
        let record_to_send = if let Some(proof) = opt_proof {
            with alloc = last_start_named.get().1 { last_start_named.extend_from_slice(&named[datum_names..]) };
            core::mem::swap(named, last_start_named);
            last_start_named.sort_unstable();
            crate::guarded::dedup_sorted(last_start_named);
            proof.bytes()
        } else {
            baseline
        };
        let proof = opt_proof.or_else(|| decoded.proof());
        prepare_publication(&mut *front, personality, Some(started.walk.tabled(row)), symbol.0, record_to_send, proof, values)?;
        let id = if opt_hit {
            let o0_id = folder.canonical_record(baseline)?;
            *last_start_record = Some(o0_id);
            let opt_id = folder.file(record_to_send)?;
            if opt_id != o0_id {
                match decoded.proof() {
                    Some(proof) => front.for_verified_publication(symbol.0, proof, false, last_start_values)?,
                    None => front.for_publication(symbol.0, baseline, false, last_start_values)?,
                };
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
        crate::guarded::dedup_sorted(named);
        *last_served_row = Some(row);
        Ok(Resolved::Record { key, record: id, declares: declares.as_slice(), data: data.as_slice(), named: named.as_slice(), sent: folder.take() })
    }

    fn try_unsolicited_with_native(
        &mut self,
        symbol: &Symbol,
        values: &mut Covariant<'_, CapVec<u8>>,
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
            with alloc = readying.get().1 { readying.push(row) };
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
                                    let kept = ahead_of_step(r, stepped, &started.scratch, *alloc);
                                    with alloc = ahead.get().1 { ahead.push(kept) };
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
                    let callee = bstd::int::idx(callee);
                    if matches!(started.walk.kind(callee), RowKind::Static | RowKind::ThreadLocal)
                        && !told.contains(&started.walk.symbol(callee).0)
                        && !readying.contains(&callee)
                    {
                        with alloc = readying.get().1 { readying.push(callee) };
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
    place_groups(today.groups(), head, lazy, needs, kept, out)?;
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
        place_groups(symbols.closed_groups(closed), head, lazy, needs, kept, out)?;
    }
    Ok(head)
}

struct OptOverride<'a> {
    record: RecordId,
    values: Covariant<'a, CapVec<u8>>,
    named: Covariant<'a, CapVec<Symbol>>,
}

fn place_groups<'b, F: Front, D: Folder, A: Allocator>(
    groups: impl Iterator<Item = TodayGroup<'b>>,
    head: StartHead,
    lazy: &mut Lazy<'_, '_, F, D>,
    needs: &mut Needs<'_>,
    kept: &mut CapVec<TodayGroup<'b>>,
    out: &mut std::vec::Vec<u8, A>,
) -> Result<(), ParentError> {
    let descriptor = run_tls_descriptor();
    let alloc = lazy.alloc;
    let mut admitted: ByHash<[u8; 32], CodeKey, Alloc<'_>> = ByHash::new_in(alloc);
    let mut data_at: ByHash<[u8; 32], usize, Alloc<'_>> = ByHash::new_in(alloc);
    let first = kept.len();
    let mut baselines = Covariant::new(CapVec::new(), alloc);
    let mut vtables = VtableCache::new(alloc);
    // Admit whole baseline groups in start-list order. A datum can stand for this group
    // and its successors only. A rejected group contributes neither bytes nor names.
    let Lazy { folder, front, store, opt_buf, .. } = &mut *lazy;
    for group in groups {
        let code = group.code();
        let view = group.view();
        folder.begin();
        if !crate::boot_image::standing(
            |s| needs.sent.contains(s) || data_at.contains_key(s),
            view.data(),
            view.named(),
            alloc,
        ) {
            continue;
        }
        let Some(baseline) = folder.probe_code(code, &*front, &**store)? else {
            continue;
        };
        let mut whole = true;
        for datum in view.data() {
            if !folder.admit_datum(datum, &*front, &**store, &mut vtables)? {
                whole = false;
                break;
            }
        }
        if !whole {
            folder.begin();
            continue;
        }
        needs.send(folder.take(), out)?;
        for datum in view.data() {
            data_at.entry(datum.symbol.0).or_insert(baselines.len());
        }
        if admitted.insert(code.symbol.0, code.key).is_some() || needs.is_settled(&code.symbol) {
            return Err(ParentError::ResolvedTwice { symbol: code.symbol.0 });
        }
        with alloc = baselines.get().1 { baselines.push(baseline) };
        with alloc = alloc {
            kept.push(group);
        }
    }

    // Unlike statics, function slots are all declared before the first publication.
    // Forward calls and cycles therefore see exactly the same keys as later tier-up.
    let batch = &kept.as_slice()[first..];
    let mut record_overrides = with alloc = alloc { CapScratch::with_capacity(batch.len()) };
    for (index, (group, prepared)) in batch.iter().zip(baselines.iter()).enumerate() {
        let view = group.view();
        let code = group.code();
        let baseline = |symbol: &[u8; 32]| {
            admitted.get(symbol).copied().or_else(|| needs.symbol_slot_key(symbol).map(|(_, key)| key)).map(|key| key.0.0)
        };
        folder.begin();
        opt_buf.clear();
        let mut opt_override = None;
        if let Some(proof) = front.opt_record_for(code.symbol, code.key, &baseline, opt_buf)? {
            let mut named = Covariant::new(CapVec::new(), alloc);
            let candidate = opt_publication_verified(
                proof,
                |target| admitted.contains_key(&target.0) || needs.published_record(&target.0).is_some(),
                |target| needs.has_static(target) || data_at.get(&target.0).map_or(false, |&at| at <= index),
                |target| with alloc = named.get().1 { named.push(target) },
            ).map_err(|why| ParentError::Decode { symbol: code.symbol.0, why })?;
            let usable = match candidate {
                Some(view) if head.personality.is_none()
                    && view.unwind().map_err(|why| ParentError::Unwind { symbol: code.symbol.0, why })?.lands() => None,
                other => other,
            };
            if let Some(opt_view) = usable {
                // A canonical datum can require the descriptor even if the replacement
                // code does not name it. Keep that setup on the wire.
                if view.named().any(|target| target.0 == descriptor) {
                    with alloc = named.get().1 { named.push(Symbol(descriptor)) };
                }
                let mut values = Covariant::new(CapVec::new(), alloc);
                if opt_view.position_slots() != 0 {
                    front.for_verified_publication(code.symbol.0, opt_view.verified_bytes(), false, &mut values)?;
                }
                if opt_view.position_slots().checked_mul(4) == Some(values.len()) {
                    let record = folder.file(proof.bytes())?;
                    opt_override = Some(OptOverride { record, values, named });
                }
            }
            if opt_override.is_none() {
                front.opt_rejected_target();
            }
        }
        if let (None, Baseline::Inline { key, bytes }) = (&opt_override, prepared) {
            folder.note_preloaded(code.record, Some(*key));
            let record = folder.file_keyed(Some(*key), bytes)?;
            if record != code.record {
                return Err(ParentError::Store {
                    symbol: code.symbol.0,
                    why: StoreError::Failed { key: *key, what: "filed record differs from admitted baseline" },
                });
            }
        }
        needs.send(folder.take(), out)?;
        with alloc = alloc {
            record_overrides.push(opt_override);
        }
    }
    needs.place_ahead_with_records(batch, record_overrides.as_slice(), out)?;
    for (group, selected) in batch.iter().zip(record_overrides.iter()) {
        if selected.is_some() {
            front.opt_selected(group.code().symbol);
        }
    }
    drop(baselines);
    lazy.placed(batch);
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
    owner: [u8; 32],
    data: Covariant<'a, CapVec<Datum>>,
    named: Covariant<'a, CapVec<Symbol>>,
}

/// Deferred unsolicited publication. Execution promotes it during the walk.
/// At exit, an optimized caller can also require its baseline proof without
/// making the callee an execution observation.
struct SpecGroup<'a> {
    row: Row,
    named: Covariant<'a, CapVec<Symbol>>,
}

pub(crate) const DEMAND_LIMIT: usize = 20_000;

/// Instance symbols hash the item and ground arguments, not its current body.
/// Only the live walk can supply a row, proof and CodeKey. Index each appended
/// row once, including descendants exposed by later worker completions.
pub(crate) struct DemandReplay<'a> {
    ranks: ByHash<[u8; 32], usize, Alloc<'a>>,
    scanned: usize,
    ready: blaze_own::Heap4<(usize, usize), Alloc<'a>>,
}

impl<'a> DemandReplay<'a> {
    pub(crate) fn new(symbols: &[[u8; 32]], alloc: Alloc<'a>) -> Self {
        let mut ranks = ByHash::new_in(alloc);
        for (rank, &symbol) in symbols.iter().take(DEMAND_LIMIT).enumerate() {
            ranks.entry(symbol).or_insert(rank);
        }
        Self { ranks, scanned: 0, ready: blaze_own::Heap4::new_in(alloc) }
    }

    pub(crate) fn pending<F: Front, D: Folder>(&self, lazy: &Lazy<'_, '_, F, D>) -> bool {
        !self.ready.is_empty() || (!self.ranks.is_empty()
            && lazy.started.as_ref().map_or(false, |s| self.scanned < s.walk.len()))
    }

    pub(crate) fn next<F: Front, D: Folder>(
        &mut self,
        lazy: &mut Lazy<'_, '_, F, D>,
        needs: &Needs<'_>,
        limit: usize,
        shared: blaze_own::SharedAlloc<'static>,
        cached: &mut Covariant<'_, CapVec<[u8; 32]>>,
    ) -> Option<PooledJob> {
        if !lazy.can_prefetch_wave(limit) {
            return None;
        }
        let walk = &lazy.started.as_ref()?.walk;
        while self.scanned < walk.len() && !self.ranks.is_empty() {
            let row = self.scanned;
            self.scanned += 1;
            let symbol = walk.symbol(row).0;
            if let Some(rank) = self.ranks.remove(&symbol) {
                if !needs.is_settled(&Symbol(symbol)) {
                    self.ready.push((rank, row));
                }
            }
        }
        while let Some((_, row)) = self.ready.pop() {
            let symbol = lazy.started.as_ref()?.walk.symbol(row).0;
            if needs.is_settled(&Symbol(symbol)) {
                continue;
            }
            match lazy.try_begin_speculative(row, 1, limit, limit, shared) {
                SpeculativeBegin::Begun(job) => return Some(job),
                SpeculativeBegin::CachedReady => {
                    with alloc = cached.get().1 { cached.push(symbol) };
                    return None;
                }
                SpeculativeBegin::Skipped => {}
            }
        }
        None
    }
}

/// The parent's slot bookkeeping (the module's doc): every symbol met, the slots numbered, the
/// pairs not yet told, and the first-answer order the next start list is.
pub(crate) struct Needs<'a> {
    pub(crate) replay: Option<DemandReplay<'a>>,
    demand_order: Covariant<'a, CapVec<[u8; 32]>>,
    demand_seen: ByHash<[u8; 32], (), Alloc<'a>>,
    /// Each symbol met, by its bytes; at most [`MOST_SLOTS`] (rule 18, checked at each insert).
    met: ByHash<[u8; 32], Met, Alloc<'a>>,
    /// Each declared slot's symbol, by slot: slots are dense, in the order they were numbered.
    slots: Covariant<'a, CapVec<Symbol>>,
    /// Pairs numbered and not yet told: one `Declare` before the next `Publish`.
    pairs: Covariant<'a, CapVec<Declared>>,
    /// The first answers with a record, in order, up to the start list's cap (the window).
    first: start_list::Rows<'a>,
    /// The statics on the child (each in a `Data` sent), by symbol.
    sent: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// Statics already emitted into `self.first` (`start_list`), so executed functions that share
    /// a static previously sent for an unexecuted speculative publish still emit a self-contained
    /// `start_list`.
    first_sent: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// Wire datum batches sent for speculative publishes, indexed by wire order.
    spec_batches: Covariant<'a, CapVec<SpecBatch<'a>>>,
    /// Maps each static symbol sent in a speculative batch to its `spec_batches` index.
    spec_datum_batch: ByHash<[u8; 32], usize, Alloc<'a>>,
    /// Unsolicited speculative publishes not yet proven executed by the child.
    speculated: ByHash<[u8; 32], SpecGroup<'a>, Alloc<'a>>,
    /// The records published, by id: every static each names was on the child before
    /// it, so publishing one again needs nothing more.
    cleared: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// The current run's values for records carrying source positions, kept until its last
    /// need so a repeat publication sends the same values. These groups cannot be replayed.
    positioned: ByHash<[u8; 32], Covariant<'a, CapVec<u8>>, Alloc<'a>>,
    /// The data of the `Data` at hand (those not sent before), reused.
    batch: Covariant<'a, CapVec<Datum>>,
    /// The next message's id.
    next_id: u64,
    /// A `Publish` (or `Positioned`) was written: no program-defined C name may be declared
    /// after it ([`Needs::declare_c_defined`]).
    published: bool,
    /// The start list's window closed: a first answer's group did not fit under its cap, so no
    /// later answer (which may stand on that group's statics) is kept.
    closed: bool,
    /// A placed group's data and names, gathered from its rows ([`Needs::place_ahead`]), reused.
    group_data: Covariant<'a, CapVec<Datum>>,
    group_named: Covariant<'a, CapVec<Symbol>>,
    /// The placed groups' slots, in the list's order ([`Needs::place_ahead`]), reused.
    group_slots: Covariant<'a, CapVec<Slot>>,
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
    pub(crate) fn observe_demand(&mut self, symbol: Symbol) {
        if self.demand_order.len() < DEMAND_LIMIT && self.demand_seen.insert(symbol.0, ()).is_none() {
            with alloc = self.alloc { self.demand_order.push(symbol.0); }
        }
    }

    /// Traps arrive before workers finish. Filter failed probes at exit and
    /// fill any remaining space with inherited startup rows in list order.
    /// A large closed prefix must never crowd out this run's actual demands.
    pub(crate) fn confirmed_demand(&self) -> CapScratch<'a, [u8; 32]> {
        let executed = self.demand_order.iter().filter(|s| self.is_executed(s)).copied();
        let inherited = self.first.groups().take(self.placed).map(|g| g.code.symbol.0)
            .filter(|s| !self.demand_seen.contains_key(s));
        with alloc = self.alloc {
            let mut order = CapScratch::new();
            order.extend_from_iter(executed.chain(inherited).take(DEMAND_LIMIT));
            order
        }
    }

    pub(crate) fn new(alloc: Alloc<'a>) -> Needs<'a> {
        Needs {
            replay: None,
            demand_order: Covariant::new(CapVec::new(), alloc),
            demand_seen: ByHash::new_in(alloc),
            met: ByHash::new_in(alloc),
            slots: Covariant::new(CapVec::new(), alloc),
            pairs: Covariant::new(CapVec::new(), alloc),
            first: start_list::Rows::new_in(alloc),
            sent: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            first_sent: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            spec_batches: Covariant::new(CapVec::new(), alloc),
            spec_datum_batch: ByHash::new_in(alloc),
            speculated: ByHash::new_in(alloc),
            cleared: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            positioned: ByHash::new_in(alloc),
            batch: Covariant::new(CapVec::new(), alloc),
            next_id: 0,
            published: false,
            closed: false,
            group_data: Covariant::new(CapVec::new(), alloc),
            group_named: Covariant::new(CapVec::new(), alloc),
            group_slots: Covariant::new(CapVec::new(), alloc),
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
                        with alloc = self.batch.get().1 { self.batch.push(*datum) };
                    }
                }
                if !self.batch.is_empty() {
                    let id = self.id();
                    Down::Data { data: List::of(self.batch.as_slice()) }.encode(id, out)?;
                }
                // The child makes its descriptor once, before the first record
                // naming it. The hosted Windows getter needs no ender and ignores
                // that wire field. Each thread-local's template went in `data`.
                let descriptor = run_tls_descriptor();
                if named.iter().any(|it| it.0 == descriptor) && self.sent.insert(descriptor) {
                    let id = self.id();
                    let ender = Symbol(blaze_ladder::tls_index::tls_ender_symbol().0);
                    Down::ThreadLocals { descriptor: Symbol(descriptor), ender }.encode(id, out)?;
                }
                for static_ in named {
                    if !self.sent.contains(&static_.0) {
                        let instance = self.slots.as_slice().get(bstd::int::idx(slot.0)).map(|s| s.0);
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

    /// A static, thread-local template or descriptor already delivered to the child.
    pub(crate) fn has_static(&self, symbol: Symbol) -> bool {
        self.sent.contains(&symbol.0)
    }

    /// O(1) lookup of `(Slot, CodeKey)` for a published symbol (used by Tier-1 opt tier-up and
    /// proactive PGO promotion without scanning `self.first`).
    pub(crate) fn symbol_slot_key(&self, symbol: &[u8; 32]) -> Option<(Slot, CodeKey)> {
        match self.met.get(symbol).copied() {
            Some(Met::Published { slot, key: Some(key), .. }) => Some((slot, key)),
            Some(Met::Declared(_) | Met::Unknown { .. } | Met::Published { key: None, .. }) | None => None,
        }
    }

    /// O(1) lookup of the currently published [`RecordId`] for `symbol`, if published.
    pub(crate) fn published_record(&self, symbol: &[u8; 32]) -> Option<RecordId> {
        match self.met.get(symbol).copied() {
            Some(Met::Published { record, .. }) => Some(record),
            Some(Met::Declared(_) | Met::Unknown { .. }) | None => None,
        }
    }

    /// O(1) lookup of the [`Symbol`] numbered for `slot`, if declared.
    pub(crate) fn slot_symbol(&self, slot: Slot) -> Option<Symbol> {
        self.slots.as_slice().get(bstd::int::idx(slot.0)).copied()
    }

    /// Resolves `need` (`Needed::Symbol` or `Needed::Slot`) to its [`Symbol`], refusing an
    /// undeclared slot by name.
    pub(crate) fn decode_symbol(&self, need: Needed) -> Result<Symbol, ParentError> {
        match need {
            Needed::Symbol(symbol) => Ok(symbol),
            Needed::Slot(slot) => self
                .slots
                .as_slice().get(bstd::int::idx(slot.0))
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
        if self.published_record(&sym.0.0).is_some() {
            self.observe_demand(sym.0);
        }
        let Some(group) = self.speculated.remove(&sym.0.0) else {
            return Ok(false);
        };
        self.resolved += 1;
        self.answered += 1;
        self.record_first_answer_with_deps(group.row, &[], group.named.as_slice())?;
        Ok(true)
    }

    /// Returns `true` when `symbol` was published AND proven executed (placed from prior
    /// `start_list`/`BZEX01`, demanded via `Up::Need`, or promoted via `mark_executed`), rather
    /// than remaining an uncalled unsolicited speculative publish.
    pub(crate) fn is_executed(&self, symbol: &[u8; 32]) -> bool {
        matches!(self.met.get(symbol), Some(Met::Published { .. })) && !self.speculated.contains_key(symbol)
    }

    /// An inlined body can be the first actual user of data delivered by
    /// an unsolicited publication. Retain its carrier only if still needed.
    pub(crate) fn image_datum_owner(&self, symbol: &[u8; 32]) -> Option<[u8; 32]> {
        if self.first_sent.contains(symbol) {
            return None;
        }
        self.spec_datum_batch.get(symbol).and_then(|&index| self.spec_batches.as_slice().get(index)).map(|batch| batch.owner)
    }

    /// An optimized caller can depend on an already published, uncalled
    /// baseline (including a callee erased by inlining). Carry its proof and
    /// data into the list without crediting it with execution or heat.
    pub(crate) fn image_dependency(&mut self, symbol: &[u8; 32]) -> Result<Option<Row>, ParentError> {
        if self.closed {
            return Ok(None);
        }
        let Some(group) = self.speculated.remove(symbol) else { return Ok(None) };
        let row = group.row;
        let result = self.record_first_answer_with_deps(row, &[], group.named.as_slice());
        self.speculated.insert(*symbol, group);
        result?;
        Ok((!self.closed).then_some(row))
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
            self.positioned.insert(record.0, with alloc = self.alloc { Covariant::new(CapVec::from_slice(values), self.alloc) });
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
        if let Some(first) = functions.first() {
            if self.published {
                return Err(ParentError::CDefinedLate { symbol: first.0 });
            }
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
        if !self.met.contains_key(&symbol.0) && self.met.len() >= bstd::int::idx(MOST_SLOTS) {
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
        with alloc = self.slots.get().1 { self.slots.push(symbol) };
        with alloc = self.pairs.get().1 { self.pairs.push(Declared { symbol, slot }) };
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
        self.answered += 1;
        let direct_data = core::mem::replace(&mut self.batch, Covariant::new(CapVec::new(), self.alloc));
        let res = self.record_first_answer_with_deps(row, direct_data.as_slice(), named);
        self.batch = direct_data;
        res
    }

    /// Commit one answer or image dependency and its transitive data closure.
    /// All pulled data shares one wire batch, including cyclic references.
    fn record_first_answer_with_deps(
        &mut self,
        row: Row,
        direct_data: &[Datum],
        direct_named: &[Symbol],
    ) -> Result<(), ParentError> {
        if self.closed {
            return Ok(());
        }
        let mut pull_batches: Covariant<'_, CapVec<usize>> = Covariant::new(CapVec::new(), self.alloc);
        if !self.spec_datum_batch.is_empty() {
            let mut visited = Set::new(SetOpts { hasher: blaze_hash::FixedState, alloc: self.alloc, capacity: None });
            let mut work: Covariant<'_, CapVec<Symbol>> = with alloc = self.alloc { Covariant::new(CapVec::with_capacity(direct_named.len()), self.alloc) };
            with alloc = work.get().1 { work.extend_from_slice(direct_named) };
            let mut wi = 0usize;
            while wi < work.len() {
                let sym = work[wi];
                wi += 1;
                if self.first_sent.contains(&sym.0) {
                    continue;
                }
                if let Some(&batch_idx) = self.spec_datum_batch.get(&sym.0) {
                    if visited.insert(batch_idx) {
                        with alloc = pull_batches.get().1 { pull_batches.push(batch_idx) };
                        let batch = self.spec_batches.as_slice().get(batch_idx)
                            .ok_or_else(|| ParentError::NotReady { symbol: sym.0 })?;
                        for &dep in batch.named.iter() {
                            with alloc = work.get().1 { work.push(dep) };
                        }
                    }
                }
            }
        }
        let values: &[u8] = self.positioned.get(&row.record.0).map_or(&[], |values| values.as_slice());
        if pull_batches.is_empty() {
            let mut filtered_data: Covariant<'_, CapVec<Datum>> = with alloc = self.alloc { Covariant::new(CapVec::with_capacity(direct_data.len()), self.alloc) };
            for &datum in direct_data {
                if !self.first_sent.contains(&datum.symbol.0) {
                    with alloc = filtered_data.get().1 { filtered_data.push(datum) };
                }
            }
            if !self.first.fits(start_list::Rows::group_rows(filtered_data.len(), direct_named.len(), values.len())) {
                self.closed = true;
                return Ok(());
            }
            for &datum in filtered_data.iter() {
                self.first_sent.insert(datum.symbol.0);
            }
            let descriptor = run_tls_descriptor();
            if direct_named.iter().any(|it| it.0 == descriptor) {
                self.first_sent.insert(descriptor);
            }
            return self
                .first
                .push_answer(filtered_data.as_slice(), direct_named, values, row)
                .map_err(ParentError::StartList);
        }
        let mut combined_data: Covariant<'_, CapVec<Datum>> = Covariant::new(CapVec::new(), self.alloc);
        let mut seen_in_batch: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> =
            Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc: self.alloc, capacity: None });
        let mut combined_named: Covariant<'_, CapVec<Symbol>> = with alloc = self.alloc { Covariant::new(CapVec::with_capacity(direct_named.len()), self.alloc) };
        with alloc = combined_named.get().1 { combined_named.extend_from_slice(direct_named) };
        for &batch_idx in pull_batches.iter() {
            let batch = self.spec_batches.as_slice().get(batch_idx)
                .ok_or_else(|| ParentError::NotReady { symbol: row.symbol.0 })?;
            for &datum in batch.data.iter() {
                if !self.first_sent.contains(&datum.symbol.0) && seen_in_batch.insert(datum.symbol.0) {
                    with alloc = combined_data.get().1 { combined_data.push(datum) };
                }
            }
            with alloc = combined_named.get().1 { combined_named.extend_from_slice(batch.named.as_slice()) };
        }
        for &datum in direct_data {
            if !self.first_sent.contains(&datum.symbol.0) && seen_in_batch.insert(datum.symbol.0) {
                with alloc = combined_data.get().1 { combined_data.push(datum) };
            }
        }
        // Worker completion order determines batch indices, never persisted order.
        combined_data.sort_unstable_by_key(|datum| datum.symbol);
        combined_named.sort_unstable();
        crate::guarded::dedup_sorted(&mut combined_named);
        if !self.first.fits(start_list::Rows::group_rows(combined_data.len(), combined_named.len(), values.len())) {
            self.closed = true;
            return Ok(());
        }
        for &datum in combined_data.iter() {
            self.first_sent.insert(datum.symbol.0);
        }
        let descriptor = run_tls_descriptor();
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
    /// `Declare`, then its ABI-specific message. Ordinary personalities
    /// resolve on first call. ARM64 SEH uses the immutable entry address only
    /// as a cookie for resident dispatch. Aborting runs send no message.
    pub(crate) fn name_personality<A: Allocator>(&mut self, personality: Option<GuestPersonality>, out: &mut std::vec::Vec<u8, A>) -> Result<(), ParentError> {
        let Some(personality) = personality else { return Ok(()) };
        let slot = self.slot_of(Symbol(personality.symbol().0))?;
        self.declare(out)?;
        let message = match personality {
            GuestPersonality::Routine(_) => Down::Personality { slot },
            GuestPersonality::RustArm64SehV1(_) => Down::RustArm64SehV1 { slot },
        };
        message.encode(self.id(), out)?;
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
            with alloc = self.group_slots.get().1 { self.group_slots.push(slot) };
        }
        self.declare(out)?;
        let slots = core::mem::replace(&mut self.group_slots, Covariant::new(CapVec::new(), self.alloc));
        for (i, (group, slot)) in groups.iter().zip(slots.iter().copied()).enumerate() {
            let (view, row) = (group.view(), group.code());
            let override_entry = record_overrides.get(i).and_then(Option::as_ref);
            let record = override_entry.map_or(row.record, |opt| opt.record);
            self.group_data.clear();
            with alloc = self.group_data.get().1 { self.group_data.extend_from_iter(view.data()) };
            self.group_named.clear();
            with alloc = self.group_named.get().1 { self.group_named.extend_from_iter(view.named()) };
            // A positioned group: keep canonical `-O0` values under `row.record.0` for `first_answer`,
            // and store opt's own resolved position values under `record.0` when overridden.
            if view.values().next().is_some() {
                let mut values: Covariant<'a, CapVec<u8>> = Covariant::new(CapVec::new(), self.alloc);
                for chunk in view.values() {
                    with alloc = values.get().1 { values.extend_from_slice(chunk) };
                }
                self.positioned.insert(row.record.0, values);
                if record == row.record {
                    self.placed_positioned += 1;
                }
            }
            if let Some(opt) = override_entry {
                if opt.record != row.record && !opt.values.is_empty() {
                    self.positioned.insert(opt.record.0, with alloc = self.alloc { Covariant::new(CapVec::from_slice(opt.values.as_slice()), self.alloc) });
                    self.placed_positioned += 1;
                }
            }
            // The group's two lists out of `self` while the one writer borrows it, then back.
            let data = core::mem::replace(&mut self.group_data, Covariant::new(CapVec::new(), self.alloc));
            let named = core::mem::replace(&mut self.group_named, Covariant::new(CapVec::new(), self.alloc));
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
    /// (`BZEX01`) that the child maps via `BLAZE_LAUNCH_IMAGE` and verifies against the CAS
    /// digest in its filename. All image slots `0..slot_count` are registered as already declared on the
    /// child (bound slots as `Met::Published`, stubbed slots as `Met::Declared`), all image
    /// statics (including `tls_desc_symbol` when present) are marked sent, and `groups` are
    /// recorded into `self.first` so the start list written at exit stays complete.
    pub(crate) fn load_boot_image(
        &mut self,
        view: &crate::boot_image::ImageView<'_>,
        groups: &[TodayGroup<'_>],
    ) -> Result<(), ParentError> {
        self.load_boot_rows(view, groups.iter().map(|g| {
            let rows = g.view();
            (g.code(), rows.data(), rows.named(), rows.values())
        }))
    }

    /// A combined closed-prefix and unchanged-workspace image.
    pub(crate) fn load_boot_image_groups<'g>(
        &mut self,
        view: &crate::boot_image::ImageView<'_>,
        groups: impl Iterator<Item = start_list::Group<'g>>,
    ) -> Result<(), ParentError> {
        self.load_boot_rows(view, groups.map(|g| {
            (g.code, g.data.iter().copied(), g.named.iter().copied(), core::iter::once(g.values))
        }))
    }

    /// Each bound slot must consume exactly one canonical proof. Stubs stay unkeyed and
    /// demand-resolvable. Only a slot explicitly marked optimized may replace a record.
    fn load_boot_rows<'g, D, N, V>(
        &mut self,
        view: &crate::boot_image::ImageView<'_>,
        groups: impl Iterator<Item = (Row, D, N, V)>,
    ) -> Result<(), ParentError>
    where
        D: Iterator<Item = Datum>,
        N: Iterator<Item = Symbol>,
        V: Iterator<Item = &'g [u8]>,
    {
        let bound = self.load_boot_image_head(view)?;
        let mut matched = 0;
        for (row, data, names, chunks) in groups {
            let Some(Met::Published { slot, record, key }) = self.met.get_mut(&row.symbol.0) else {
                return Err(ParentError::BootGroups { what: "group has no bound slot" });
            };
            if key.is_some() {
                return Err(ParentError::BootGroups { what: "duplicate group" });
            }
            let index = usize::try_from(slot.0).map_err(|_| ParentError::Full)?;
            if *record != row.record && view.slot(index).flags & crate::boot_image::SLOT_FLAG_OPT == 0 {
                return Err(ParentError::BootGroups { what: "baseline record changed" });
            }
            *key = Some(row.key);
            matched += 1;
            self.batch.clear();
            with alloc = self.batch.get().1 { self.batch.extend_from_iter(data) };
            self.group_named.clear();
            with alloc = self.group_named.get().1 { self.group_named.extend_from_iter(names) };
            if self.batch.iter().any(|d| !self.sent.contains(&d.symbol.0))
                || self.group_named.iter().any(|s| !self.sent.contains(&s.0))
            {
                return Err(ParentError::BootGroups { what: "group references an absent static" });
            }
            let mut values = Covariant::new(CapVec::new(), self.alloc);
            for chunk in chunks {
                with alloc = values.get().1 { values.extend_from_slice(chunk) };
            }
            if !values.is_empty() {
                self.positioned.insert(row.record.0, values);
                self.placed_positioned += 1;
            }
            let named = core::mem::replace(&mut self.group_named, Covariant::new(CapVec::new(), self.alloc));
            let res = self.first_answer(row, named.as_slice());
            self.group_named = named;
            res?;
            self.placed += 1;
            self.placed_data += self.batch.len();
        }
        if matched != bound {
            return Err(ParentError::BootGroups { what: "bound slot without a group" });
        }
        Ok(())
    }

    pub(crate) fn load_boot_image_head(&mut self, view: &crate::boot_image::ImageView<'_>) -> Result<usize, ParentError> {
        let mut bound = 0;
        let slot_count = view.slot_count();
        for i in 0..slot_count {
            let entry = view.slot(i);
            let sym = Symbol(entry.symbol);
            let slot = Slot(u32::try_from(i).map_err(|_| ParentError::Full)?);
            if slot.0 >= MOST_SLOTS {
                return Err(ParentError::Full);
            }
            with alloc = self.slots.get().1 { self.slots.push(sym) };
            let met = if entry.code_off != crate::boot_image::NONE_U32 {
                bound += 1;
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
            let st = view.inner.static_entry(i).map_err(ParentError::BootStatic)?;
            self.sent.insert(st.symbol);
        }
        Ok(bound)
    }

    /// Every whole frame at the start of `inbox` answered onto the end of `out`, asking
    /// `resolve` for each symbol not resolved yet: the bytes taken (the rest is a frame not all
    /// here yet). Each frame takes at least its 4-byte length, so the loop ends. A need the
    /// resolver answers [`Resolved::Waiting`] stops the loop at its frame, not taken: the caller
    /// serves the rest again once the code came (D194).
    pub(crate) fn serve<R: Resolve + ?Sized, A: Allocator>(&mut self, resolve: &mut R, inbox: &[u8], out: &mut std::vec::Vec<u8, A>) -> Result<usize, ParentError> {
        let mut taken = 0;
        let mut remaining = inbox;
        while let Some((item, len)) = split(remaining)? {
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
            remaining = remaining.get(len..).ok_or(WireError::Short { at: taken })?;
            taken = inbox.len() - remaining.len();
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
                let mut values = Covariant::new(CapVec::new(), self.alloc);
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
                                with alloc = self.alloc { Covariant::new(CapVec::from_slice(resolve.last_start_list_values()), self.alloc) },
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
                let mut values = Covariant::new(CapVec::new(), self.alloc);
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
                                with alloc = self.alloc { Covariant::new(CapVec::from_slice(resolve.last_start_list_values()), self.alloc) },
                            );
                        }
                        let list_named = resolve.last_start_list_named().unwrap_or(self.group_named.as_slice());
                        let mut spec_named = with alloc = self.alloc { Covariant::new(CapVec::from_slice(list_named), self.alloc) };
                        if !self.batch.is_empty() {
                            let batch_idx = self.spec_batches.len();
                            let batch_data = with alloc = self.alloc { Covariant::new(CapVec::from_slice(self.batch.as_slice()), self.alloc) };
                            // An optimized publication may carry a datum absent from
                            // the baseline's names. Retaining its owner must pull the
                            // batch even when that datum is its only dependency.
                            with alloc = spec_named.get().1 { spec_named.extend_from_iter(batch_data.iter().map(|datum| datum.symbol)) };
                            spec_named.sort_unstable();
                            crate::guarded::dedup_sorted(&mut spec_named);
                            let batch_named = with alloc = self.alloc { Covariant::new(CapVec::from_slice(spec_named.as_slice()), self.alloc) };
                            for &datum in batch_data.iter() {
                                self.spec_datum_batch.insert(datum.symbol.0, batch_idx);
                            }
                            with alloc = self.spec_batches.get().1 { self.spec_batches.push(SpecBatch { owner: symbol.0, data: batch_data, named: batch_named }) };
                        }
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
        values: Covariant<'a, CapVec<u8>>,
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
        with alloc = self.group_named.get().1 { self.group_named.extend_from_slice(named) };
        Ok(())
    }

    fn record_first_answer_named(&mut self, row: Row) -> Result<(), ParentError> {
        let named_buf = core::mem::replace(&mut self.group_named, Covariant::new(CapVec::new(), self.alloc));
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
/// `blzlir_bytes` (`BLZLIR03`), prepares libm/target lowering, builds the loop-entry variant via
/// `entry_variant`, verifies it, and emits via `emit_code_record_for_machine`. Returns
/// `Some((record_id, code_bytes))`, or `None` if the header/live-map/LIR cannot form a valid OSR
/// variant (never guessing or falling back).
pub(crate) fn compile_osr_variant_in<'a>(
    fast_record: &[u8],
    blzlir_bytes: &[u8],
    header: u32,
    machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
    alloc: Alloc<'a>,
) -> Option<([u8; 32], blaze_ladder::code_records::EncodedRecord<'a>)> {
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
    let mut live_keys: Covariant<'a, CapVec<LiveKey>> = with alloc = alloc { Covariant::new(CapVec::with_capacity(live_range.len()), alloc) };
    for row in live_range {
        with alloc = live_keys.get().1 { live_keys.push(LiveKey(fast_view.live(row).value)) };
    }

    let mut built = crate::code_pool::decode_built_lir_in(blzlir_bytes, alloc)?;
    prepare_built_lir_in_place(&mut built, machine, alloc).ok()?;
    let verified_base = blaze_lir::verify::verify_in(built.func.view(), alloc).ok()?;
    let hdr_block = find_osr_header_block(verified_base.view(), hdr_idx, alloc)?;

    // Build the OSR entry variant through the ONE canonical home (`blaze_lir::loop_entry::entry_variant`).
    let variant_func = entry_variant(verified_base.view(), hdr_block, live_keys.as_slice(), alloc).ok()?;
    let verified_variant = blaze_lir::verify::verify_in(variant_func.view(), alloc).ok()?;

    let mut funcs: Covariant<'a, CapVec<Callee<'_>>> = with alloc = alloc { Covariant::new(CapVec::with_capacity(built.funcs.len()), alloc) };
    for callee in built.funcs.iter() {
        match *callee {
            BuiltCallee::Symbol(sym) => with alloc = funcs.get().1 { funcs.push(Callee::Symbol(sym)) },
            BuiltCallee::C { start, len } => {
                let st = usize::try_from(start).ok()?;
                let end = st.checked_add(usize::try_from(len).ok()?)?;
                let cname = core::str::from_utf8(built.c_text.get(st..end)?).ok()?;
                with alloc = funcs.get().1 { funcs.push(Callee::C(cname)) };
            }
        }
    }
    let mut c_statics: Covariant<'a, CapVec<ForeignStatic<'_>>> = with alloc = alloc { Covariant::new(CapVec::with_capacity(built.c_statics.len()), alloc) };
    for cs in built.c_statics.iter() {
        let st = usize::try_from(cs.start).ok()?;
        let end = st.checked_add(usize::try_from(cs.len).ok()?)?;
        let cname = core::str::from_utf8(built.c_text.get(st..end)?).ok()?;
        with alloc = c_statics.get().1 { c_statics.push(ForeignStatic { item: cs.item, name: cname, weak: cs.weak }) };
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

#[cfg(test)]
#[test]
fn demand_frontier_caps_unique_traps_in_arrival_order() {
    let mut needs = Needs::new(blaze_own::testing::heap().alloc());
    let symbol = |id: usize| {
        let mut bytes = [0; 32];
        bytes[..8].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(id).to_le_bytes());
        Symbol(bytes)
    };
    for id in (0..=DEMAND_LIMIT).rev() {
        needs.observe_demand(symbol(id));
        needs.observe_demand(symbol(id));
    }
    assert_eq!(needs.demand_order.len(), DEMAND_LIMIT);
    assert_eq!(needs.demand_seen.len(), DEMAND_LIMIT);
    assert!(needs.demand_order.iter().enumerate().all(|(i, s)| *s == symbol(DEMAND_LIMIT - i).0));
}

#[cfg(test)]
#[test]
fn opt_publication_requires_walk_rows_for_every_function_target() {
    use blaze_code::record::{Target, Word};
    use blaze_ladder::symbols::fn_symbol_of_name;
    use blaze_tier::record::{DeclaredKind, DeclaredRow, Emitted, encoded, seal};

    let frame = bstd::mem::Frame::with_reserve(1 << 17, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    // Instance names with no type arguments contain the item and a zero argument count.
    let names = [1u128, 2].map(|item| {
        let mut name = [0u8; 20];
        name[..16].copy_from_slice(&item.to_le_bytes());
        name
    });
    let targets = names.each_ref().map(|name| fn_symbol_of_name(name));
    let mut record = Emitted::new_in(alloc);
    with alloc = alloc {
        record.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        record.relro.resize(16, 0);
        for ((name, symbol), (index, item)) in names.iter().zip(targets).zip([(0u32, 1u128), (1, 2)]) {
            record.targets.push(Target { space: Space::Func, symbol });
            record.words.push(Word { at: index * 8, target: index, addend: 0 });
            record.declared.push(DeclaredRow {
                symbol,
                kind: DeclaredKind::Instance,
                item,
                at: index * 20,
                len: 20,
            });
            record.text.extend_from_slice(name);
        }
    }
    let bytes = encoded(&seal(record).expect("both function targets have declared instance metadata"), alloc);

    let mut walk = Walk::new_in(alloc);
    walk.root::<RunError>((ItemKey(1), &names[0]), MOST_WALKED).expect("root the first target");
    let proof = blaze_tier::record::read(bytes.as_slice()).expect("sealed record").verified_bytes();
    assert!(walk.row_of(&targets[0]).is_some());
    assert!(walk.row_of(&targets[1]).is_none());
    assert!(
        opt_publication_verified(proof, |target| walk.row_of(&target).is_some(), |_| false, |_| {}).expect("sealed record").is_none(),
        "an optimized record cannot publish a function target absent from the walk"
    );

    walk.root::<RunError>((ItemKey(2), &names[1]), MOST_WALKED).expect("root the missing target");
    assert!(
        opt_publication_verified(proof, |target| walk.row_of(&target).is_some(), |_| false, |_| {}).expect("sealed record").is_some(),
        "the same sealed record can publish once both function targets have walk rows"
    );
    assert!(blaze_tier::record::read(&[]).is_err(), "malformed code cannot obtain a proof");
}

#[cfg(test)]
#[test]
fn wave_budget_needs_progress_even_when_all_compiles_are_finished() {
    use core::cell::Cell;
    use blaze_ladder::code_records::MemoryStore;
    use bstd::io::{Io, Limits, SimWorld};
    use tests::{HUB, ToyFolder, ToyFront, builder};

    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let alloc = blaze_own::testing::heap().alloc();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let front = ToyFront { calls: &calls, starts: &starts, clean: true, root: HUB };
    let mut lazy = Lazy::new(&cx, front, &mut folder, &mut store, builder(), alloc);
    lazy.make_by(Codes::Pooled);
    assert!(!lazy.can_prefetch_wave(0));
    assert!(lazy.can_prefetch_wave(1));
    lazy.speculative_begun = 1;
    assert_eq!(lazy.in_flight_len(), 0);
    assert!(!lazy.can_prefetch_wave(1));
    lazy.note_need_rpc();
    assert!(lazy.can_prefetch_wave(1));
    lazy.speculative_begun = 3;
    assert!(!lazy.can_prefetch_wave(1));
    lazy.note_executed_speculative();
    assert!(lazy.can_prefetch_wave(1));
}

#[cfg(test)]
#[test]
fn pooled_demand_walks_past_a_cas_miss_without_compiling_it() {
    use core::cell::Cell;
    use blaze_ladder::code_records::MemoryStore;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;
    use tests::{ECHO, HUB, LEAF, SHOUT, ToyFolder, ToyFront, builder, symbol_of};

    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let front = || ToyFront { calls: &calls, starts: &starts, clean: true, root: HUB };
    let leaf = symbol_of(LEAF);
    {
        let mut folder = ToyFolder::default();
        let mut lazy = Lazy::new(&cx, front(), &mut folder, &mut store, builder(), alloc);
        for item in [HUB, SHOUT, LEAF] {
            assert!(matches!(lazy.resolve(&symbol_of(item)).expect("seed the cached path"), Resolved::Record { .. }));
        }
    }

    calls.set(0);
    let mut folder = ToyFolder::default();
    let mut lazy = Lazy::new(&cx, front(), &mut folder, &mut store, builder(), alloc);
    lazy.make_by(Codes::Pooled);
    let shared = blaze_own::testing::heap().shared();
    assert!(matches!(lazy.begin_pooled_demand(&leaf, shared).expect("find the cached path"), PooledLookup::Ready));

    let unknown = Symbol([0xfe; 32]);
    assert!(matches!(lazy.begin_pooled_demand(&unknown, shared).expect("probe an unknown symbol"), PooledLookup::Unknown));
    assert!(matches!(lazy.resolve(&unknown).expect("publish the lookup result"), Resolved::Unknown));
    let walk = &lazy.started.as_ref().expect("started").walk;
    let echo = walk.row_of(&CodeSymbol(symbol_of(ECHO).0)).expect("the uncached sibling was reached");
    assert_eq!(walk.how(echo), How::Waiting);
    assert_eq!(lazy.in_flight_len(), 0);
    assert_eq!(calls.get(), 0);
}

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
    use blaze_tier::record::{Emitted, RecordView, encoded, read as read_record, seal};

    const FUNCTION: Symbol = Symbol([1; 32]);
    const STATIC: Symbol = Symbol([2; 32]);
    const OTHER: Symbol = Symbol([3; 32]);
    const DATUM: Datum = Datum { symbol: STATIC, record: RecordId([4; 32]) };
    let frame = bstd::mem::Frame::with_reserve(1 << 17, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut record = Emitted::new_in(alloc);
    let line = PositionRow { part: PositionPart::Relro, at: 0, item: 91, site: 17, field: PositionField::Line };
    with alloc = alloc {
        record.relro.resize(8, 0);
        record.position_slots.push(line);
        record.position_slots.push(PositionRow { at: 4, field: PositionField::Col, ..line });
    }
    let bytes = encoded(&seal(record).expect("two four-byte slots"), alloc);
    let view = read_record(bytes.as_slice()).expect("sealed record");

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
        fn publication(&mut self, symbol: &Symbol, values: &mut Covariant<'_, CapVec<u8>>) -> Result<Resolved<'_>, ParentError> {
            if *symbol == FUNCTION {
                with alloc = values.get().1 {
                    position_values(&self.view, symbol.0, values, |item, site| {
                        assert_eq!((item, site), (ItemKey(91), 17));
                        self.reads += 1;
                        self.at
                    })?;
                }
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
    let positioned_record = RecordId(blaze_blake3::hash(bytes.as_slice()));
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
    let mut list = with alloc = alloc { CapScratch::new() };
    with alloc = alloc { start_list::encode_lines(&TODAY, head, written.as_slice(), &mut list) }.expect("a small list");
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
    let ParentError::Position { symbol, row, why: PositionGap::Unanswered, detail: None } = error else { panic!("no resolver: not the position refusal: {error:?}") };
    assert!(symbol == FUNCTION.0 && row == line);
    assert!(out.is_empty() && needs.first().is_empty());
    std::println!("positions: (11, 7) then (14, 7); today's list replays (11, 7) with no lookup; another certificate's resolves (14, 7); missing source refused");
}

#[cfg(test)]
#[test]
fn position_error_surfaces_logged_records_detail() {
    use blaze_code::record::{PositionField, PositionPart, PositionRow};
    use blaze_ladder::seam::PositionGap;

    let row = PositionRow { part: PositionPart::Relro, at: 8, item: 0xdead_beef, site: 1203, field: PositionField::Line };
    let bare = ParentError::Position { symbol: [0xaa; 32], row, why: PositionGap::NoItem, detail: None };
    let bare_text = std::format!("{bare}");
    assert!(bare_text.contains("item 0xdeadbeef at byte 1203"), "{bare_text}");
    assert!(!bare_text.contains("rebuild it"), "{bare_text}");

    let stale = ParentError::Position {
        symbol: [0xaa; 32],
        row,
        why: PositionGap::NoItem,
        detail: Some(Box::from("stale file surface")),
    };
    let stale_text = std::format!("{stale}");
    assert!(stale_text.contains("stale file surface"), "{stale_text}");
    assert!(stale_text.contains("rebuild it"), "{stale_text}");
}
