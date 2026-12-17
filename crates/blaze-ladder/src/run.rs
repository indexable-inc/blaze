//! The straight line: source files to a status, each stage the shape of the task the request
//! machine will ask for (docs/plan/design/bottom.md section 9): lower the files, check each
//! body, build it to LIR, emit it, place every body behind its slot, call the entry.
//!
//! Every stage's refusal is a [`RunError`] naming the function it is about (rule 19); nothing
//! outside a stage's subset is skipped (rule 3).

use core::ffi::c_void;
use core::ptr::NonNull;
use std::alloc::Global;

use blaze_build::data::{DataAlloc, DataError, DataRecord, DataTarget, ImageTarget, StaticImage};
use blaze_build::tls::{self, TlsError};
use blaze_build::layout::{LayoutCx, LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
use blaze_build::vtable::{Shape, VWT_ENUM_TAG_ITEM, Vtable, VtableKey, VtableRef, VtableTarget, VwtEnumTag};
use blaze_consteval::{
    Answer, Codes, ConstError, ConstRecord, ConstWorld, FnKind as ConstFnKind, Limits, Lits, Need, NeedKind, RecordKey, Settle,
    Typed, value_of,
};
use blaze_ids::ContentId;
use blaze_typeck::{Checked, CheckedExecBody, Fetch, PTys};
use blaze_build::{Abi, Adts, BuildError, Instance, InstanceKey, Intrinsic, StaticItem, Subst};
/// The profile's overflow setting every build entry here takes (D101), for callers that do not
/// name blaze-build.
pub use blaze_build::OverflowChecks;
pub use blaze_build::Panic;
use blaze_emit::{Code, EmitError, Isa, Os, Via};
use blaze_hash::cap::{Map, Set};
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, LinearGuard};
use blaze_typeck::{
    Adt, CheckError, DiagCode, ExprId, ItemKey, LangItem, List, Mutbl, PNode, PTy, PatId, PortableTys,
    ResolveError,
};

use crate::front_words::{At, FnKind, FnLang, HOSTED_START};
use crate::crates::{CratesError, Inputs};
use crate::program_texts::ProgramTexts;
use crate::front2::program::{Front2Program, Front2Refusal};
use crate::seam::FrontEnd;
use crate::refusal::{NOT_YET, Refusal, RefusalRule, SourceFile};
use crate::place::{self, Body, Entry, PlaceError, Target, VtableImage, VtableWord};
use crate::tls_index::{self, TlsVars};
use crate::class_chain::class_chain;
use crate::guarded::{Covariant, dedup_sorted, guard};
use crate::code_records::{Callee, CodeRecordError, Declared, InstanceNames};
use crate::code_records::reads::{Verdict, verify};
use crate::symbols::{encode_instance_into, fn_symbol_of_name, vtable_symbol};

/// Unified sans-IO parallel closure scheduler, worker epoch reset policy, and shared typing.
pub mod closure;

/// D106: one missing instance made for the record walk (body_ids.rs `Walk`).
pub mod make_one;

/// D124: the run's roots (its entry, its launcher form, the root instances) and its special
/// records (the C entry shim, the thread-local getter and ender), from names records.
pub mod special;

/// Coroutine states laid out from types, then each coroutine built into its state (ASYNC.md P8).
mod lay_states;

pub(crate) fn missing_row(i: usize) -> RunError {
    RunError::Front2(Front2Refusal::NoHead { function: std::format!("function row {i}").into_boxed_str() })
}

pub(crate) fn with_name<P: FrontEnd>(program: &P, i: usize, make: impl FnOnce(Named) -> RunError) -> RunError {
    match program.function(i) {
        Some(function) => make(function.named()),
        None => missing_row(i),
    }
}

/// Rejoin a front-end row with its separately stored check. Publication already
/// projected both, so a verification row here would be a broken front-end seam.
fn published_exec<'a, P: FrontEnd>(
    program: &'a P,
    i: usize,
    done: &'a Checked<'static>,
) -> Result<CheckedExecBody<'a>, RunError> {
    let function = program.function(i).ok_or_else(|| missing_row(i))?;
    let (body, _) = function.body.ok_or(RunError::OneBody {
        key: function.key,
        why: "a checked row has no published body",
    })?;
    CheckedExecBody::from_published(&body.view(program.body_types(i)), done)
        .ok_or(RunError::OneBody {
            key: function.key,
            why: "an unprojected verification body reached code generation",
        })
}

/// A function a stage refused: its path, for the words, and where its item is, for the finding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Named {
    pub path: Box<str, Global>,
    pub at: At,
}

impl core::fmt::Display for Named {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(&self.path)
    }
}

/// Why a program did not run.
#[derive(Debug)]
pub enum RunError {
    /// The front end refused the program: each refusal as a finding (file, byte range, rule,
    /// words). `shown` is their plain rendering, one line each and [`RUNS_TODAY`] last, until
    /// the CLI's `print.rs` draws `refusals` through blaze-report; then it goes.
    Lower { refusals: std::vec::Vec<Refusal, Global>, shown: Box<str, Global> },
    /// More instances than a slot index holds.
    TooManyInstances,
    /// A record walk asked for a walk with one overflow setting and records keyed by the other
    /// ([`build_records_new`]): the code would be filed under a key that does not describe it
    /// (rule 21).
    OverflowDisagrees { walk: OverflowChecks, key: OverflowChecks },
    /// The checker stopped on a malformed body or a bound.
    Check { function: Named, error: CheckError },
    /// The checker asked for a question the lowered program's world holds back: the world's bug.
    Need { function: Named },
    /// The body has type errors: the first one's code, and how many.
    Types { function: Named, first: DiagCode, count: u32 },
    /// The build refused the function; `range` is where in its item, when the error names an
    /// expression or a pattern of its body.
    Build { function: Named, error: BuildError, range: Option<blaze_typeck::Range> },
    /// The build refused the function at item `item` it reads (a static `Adts` does not
    /// describe, a const whose value it does not hold, in an expression or a pattern, a record
    /// not made yet): `path` is the item's name where the front end gives it, so the survey's
    /// class names the item, not its key.
    ItemRefused { function: Named, error: BuildError, item: ItemKey, path: Option<Box<str>> },
    /// The build met a type naming ADT `adt`, which the seam's `Adts` has no row for; `path`
    /// is its name where the front end can give it.
    NoAdt { function: Named, adt: ItemKey, path: Option<Box<str>> },
    Emit { function: Named, error: EmitError },
    /// An instance's code record was not made, found or stored (code_records.rs).
    CodeRecord { function: Named, error: crate::code_records::CodeRecordError },
    /// An instance the walk cannot run (callee_shown.rs): `function` is the fn whose step met
    /// it (the caller, or the fn the instance is tabled as), `at` that step's instance's
    /// arguments (its `Self` first); `callee` the item, `path` its name where the front end
    /// gives it, `args` its arguments; `gap` which site met it.
    Callee { function: Named, at: Box<str>, callee: ItemKey, path: Option<Box<str>>, args: Box<str>, gap: crate::callee_shown::CalleeGap },
    /// The build of `function` met `item` (a fn it calls, an ADT a type names), which the
    /// survey left out of the program for `why` (the seam's `left_out`: the callee's own check
    /// failed, its ADT row was not made, it has no head): the cause, not the symptom ("no ABI",
    /// "no ADT row", "no callee"). `path` is its name where the front end gives it.
    LeftOut { function: Named, item: ItemKey, path: Option<Box<str>>, why: Box<str> },
    /// A constant (or a `const { .. }` block) the instance of `function` reads, at the
    /// instance's ground arguments, which the front end's evaluator refused before the walk
    /// (front2/const_at.rs): the evaluator's own reason. `path` is the constant's (or the
    /// block's owner's) name where the front end gives it.
    ConstAt { function: Named, refusal: crate::front2::const_at::ConstAtRefusal, path: Option<Box<str>> },
    /// The build of `function` asked the seam to normalize a projection and got no type: `why`
    /// names the trait, `Self`'s form and the solver's error (the seam's `last_projection`).
    Projection { function: Named, why: Box<str> },
    /// A call of a trait's fn found no impl to run. `path` is the callee's name where the front
    /// end gives it (the seam's `item_named`). `at` is the FORM of the call's `Self`
    /// (callee_shown.rs `self_shown`): "a tuple", "a closure", "an ADT `path`", .., so a gap of
    /// the language's builtin impls is told from an impl the program lacks, and that one by
    /// its type.
    Resolve { function: Named, callee: ItemKey, path: Option<Box<str>>, at: Box<str>, error: ResolveError },
    /// A call of `Fn::call`, `FnMut::call_mut` or `FnOnce::call_once` (`callee`, `path` its
    /// name) whose `Self` is a shape the LANGUAGE gives the `Fn*` impls of, with no impl item to
    /// select, and whose built-in rule on this path did not make it (fn_shim.rs
    /// `builtin_shape`): `shape` names which ("a fn item whose fn no row tables", "an async
    /// block (a coroutine)", ..); `error` is what impl selection said when asked anyway.
    NoBuiltinCall { function: Named, callee: ItemKey, path: Option<Box<str>>, shape: &'static str, error: ResolveError },
    /// A vtable the function takes the address of could not be made.
    Vtable { function: Named, principal: ItemKey, why: VtableFail },
    /// The generic-sharing analysis of `function` (run/make_one.rs `compute_poly_summary`, the
    /// fn whose summary or body was analyzed; `canonicalize_callee`, the caller) refused:
    /// never read as "this fn shares nothing" (rule 3: an error is no analysis result).
    Poly { function: Named, error: crate::front2::poly_canon::PolyError },
    Place(PlaceError),
    /// The program has no `main` at its crate root.
    NoMain,
    /// D106's one-instance maker (run/make_one.rs) could not make the instance of fn `key`:
    /// `why` names the cause (a front end that checks only the whole program, a fn with no
    /// checked body, the maker's own state).
    OneBody { key: ItemKey, why: &'static str },
    /// A repeated non-speculative `ensure` of fn `key` whose first refusal was already returned
    /// earlier on the same [`crate::run::make_one::MakerState`]: replays the rendered original
    /// refusal without calling `check_one` a second time.
    PriorEnsureFailure { key: ItemKey, first: Box<str>, scope: crate::scope::Scope },
    /// Static `static_`'s value has no run record (code_records.rs `statics`; run.md, "Statics
    /// in the run"): `error` names what of it is refused.
    StaticRecord { static_: Box<str>, error: crate::code_records::statics::StaticRecordError },
    /// A lang item the back half asks for that the front end refused to answer.
    Lang(crate::seam::LangRefusal),
    /// `main`'s signature is not one the skeleton calls.
    MainShape { main: Named, what: &'static str },
    /// The program starts at bstd's hosted entry and the caller gave no host table.
    NoHost { start: Named },
    /// The program starts at a C `main(argc, argv)` and the caller gave no argument vector
    /// ([`Given::args`]): refused, never called with a made-up one.
    NoArgs { start: Named },
    /// The command line cannot be given to the program (crate::argv: a NUL inside an argument,
    /// more arguments than `argc` counts, or no memory for the vector).
    Args(crate::argv::ArgvError),
    /// The program is a Rust-edition program (its start is `lang_start::<T>` through the C
    /// entry shim) and this is the in-process runner: it runs only in its own process under the
    /// run parent (run.md piece 6). `start` is its `main`. `blaze run` asks [`entry_start`]
    /// first and never hands such a program to the in-process runner, so this is a caller's
    /// error, not a route.
    OwnProcess { start: Named },
    /// The constant evaluator refused `const` item `constant` (or a constant it reads).
    Const { constant: Named, error: ConstError<'static> },
    /// The statics do not form an image.
    Statics { error: DataError },
    /// The thread-locals do not form a template.
    Tls { error: TlsError },
    /// The run numbered `cap` thread-locals and `thread_local` would be one more
    /// (crate::tls_index, THREADS.md D2: the descriptor reserves `cap` rows).
    TlsCap { thread_local: ItemKey, cap: u64 },
    /// The new front end refused the program, by what it cannot do yet.
    Front2(Front2Refusal),
    /// The new front end's crates: the toolchain or a pack.
    Crates(CratesError),
    /// The package's edition is none the names library knows.
    Edition { written: Box<str, Global> },
    /// The names library refused the program's crates (its error, as shown).
    Names { shown: Box<str, Global> },
    /// The package's manifest does not say what the run needs of it (its name, its edition):
    /// the command's reader's words (blaze-cli program.rs `package`).
    Manifest { why: Box<str, Global> },
    /// The program ran and called a function this build could not make (its slot held a stub,
    /// crate::stub): the program was stopped at that call. `refusal` is why that function was
    /// not built; `not_built` of the `reached` instances the program reaches have a stub.
    NotBuilt { refusal: Box<RunError>, not_built: u32, reached: u32 },
    /// D91: `function` raised a panic to unwind (it called [`UNWIND_RAISE`]) and unwinding
    /// through code blaze placed is not registered yet (run.md piece 11, part C): the program was
    /// stopped at the raise, never left to unwind past frames no unwinder can read. No panic
    /// strategy is swapped silently: a panic that is never raised costs nothing.
    UnwindRaised { function: Named },
    /// A static (`static_`, when the image tells which) points at fn instance `key`, which the
    /// walk did not reach: the image names it by key alone, so it is not built; its slot holds a
    /// stub, and only a call through the static stops the program here.
    StaticFn { static_: Option<ItemKey>, key: InstanceKey },
    /// The program trapped in its placed code (a `brk`: LIR's `unreachable`, a division by zero
    /// or overflow, a LIR `trap`) and was stopped there: the trap, the function, its callers,
    /// in one line (crate::trap). The PROGRAM's failure: `blaze run` prints the line and exits
    /// `trap::PROGRAM_TRAPPED`, not blaze's own status.
    Trapped { trap: crate::trap::Trap },
    /// The run's roots (its entry, its form, its root instances) could not be made from the
    /// names (run/special.rs `roots`), by name.
    Roots(special::RootsError),
}

/// The Itanium ABI's entry that starts an unwind (`_Unwind_RaiseException`): a call of it by a
/// placed function is a stub that stops the run ([`RunError::UnwindRaised`], D91) until each
/// placed body's unwind entry is registered (run.md piece 11, part C).
pub const UNWIND_RAISE: &str = "_Unwind_RaiseException";

/// What a run that stubs its refused instances ([`build_stubbed`], then [`ran_built`]) ended with: the program's
/// status, and how many of the instances it reaches are not built (none of them was called).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ran {
    pub status: u8,
    pub not_built: u32,
    pub reached: u32,
}

impl core::fmt::Display for RunError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RunError::Lower { shown, .. } => write!(f, "{shown}"),
            RunError::TooManyInstances => write!(f, "more than 2^32 instances"),
            RunError::OverflowDisagrees { walk, key } => {
                write!(f, "the walk's overflow checks are {walk:?} but its records are keyed {key:?} (rule 21: a key covers every input)")
            }
            RunError::Check { function, error } => write!(f, "`{function}`: the checker stopped: {error:?}"),
            RunError::Need { function } => {
                write!(f, "`{function}`: the checker needed a fact the program's world holds back")
            }
            RunError::Types { function, first, count } => {
                write!(f, "`{function}`: {count} type errors, the first {first:?}")
            }
            RunError::Build { function, error, .. } => write!(f, "`{function}`: {error}"),
            RunError::ItemRefused { function, error, path, .. } => match path {
                Some(path) => write!(f, "`{function}`: `{path}`: {error}"),
                None => write!(f, "`{function}`: {error}"),
            },
            RunError::NoAdt { function, adt, path } => match path {
                Some(path) => write!(f, "`{function}`: a type names the ADT `{path}` ({:#x}), which the build's `Adts` has no row for", adt.0),
                None => write!(f, "`{function}`: a type names ADT {:#x}, which the build's `Adts` has no row for", adt.0),
            },
            RunError::Emit { function, error } => write!(f, "`{function}`: {error}"),
            RunError::CodeRecord { function, error } => write!(f, "`{function}`: {error}"),
            RunError::Callee { function, at, callee, path, args, gap } => match path {
                Some(path) => write!(f, "`{function}` at {at} reaches `{path}` at {args} ({:#x}), {gap}", callee.0),
                None => write!(f, "`{function}` at {at} reaches item {:#x} at {args} (no path in the front end), {gap}", callee.0),
            },
            RunError::Projection { function, why } => write!(f, "`{function}`: a projection the seam did not normalize: {why}"),
            RunError::LeftOut { function, item, path, why } => match path {
                Some(path) => write!(f, "`{function}` needs `{path}` ({:#x}), which the program left out: {why}", item.0),
                None => write!(f, "`{function}` needs item {:#x}, which the program left out: {why}", item.0),
            },
            RunError::ConstAt { function, refusal, path } => match path {
                Some(path) => write!(f, "`{function}` reads `{path}`: {refusal}"),
                None => write!(f, "`{function}`: {refusal}"),
            },
            RunError::Resolve { function, callee, path, at, error } => match path {
                Some(path) => write!(f, "`{function}` calls trait fn `{path}` ({:#x}) with Self {at}: {error}", callee.0),
                None => write!(f, "`{function}` calls trait fn {:#x} with Self {at}: {error}", callee.0),
            },
            RunError::NoBuiltinCall { function, callee, path, shape, error } => {
                match path {
                    Some(path) => write!(f, "`{function}` calls trait fn `{path}` ({:#x}) with Self {shape}", callee.0)?,
                    None => write!(f, "`{function}` calls trait fn {:#x} with Self {shape}", callee.0)?,
                }
                write!(f, ": the language gives this `Fn*` impl (no impl item to select), and the built-in rule for {shape} is not built on this path (fn_shim.rs `builtin_shape`; impl selection said: {error})")
            }
            RunError::Vtable { function, principal, why } => {
                write!(f, "`{function}` takes a vtable of trait {:#x}: ", principal.0)?;
                match why {
                    VtableFail::Shape(error) => write!(f, "{error}"),
                    VtableFail::Layout(error) => write!(f, "the concrete type's layout: {error}"),
                    VtableFail::Build(error) => write!(f, "{error}"),
                    VtableFail::NoDropGlue => write!(f, "the program has no `drop_in_place` lang item for the drop word"),
                }
            }
            RunError::Poly { function, error } => write!(f, "`{function}`: the generic-sharing analysis refused: {error}"),
            RunError::Place(error) => write!(f, "{error}"),
            RunError::NoMain => write!(f, "the crate root has no `main`"),
            RunError::OneBody { key, why } => write!(f, "fn {:#x}: {why} (D106: the record walk makes one instance at a time)", key.0),
            RunError::PriorEnsureFailure { first, .. } => f.write_str(first),
            RunError::StaticRecord { static_, error } => write!(f, "the static `{static_}`: {error}"),
            RunError::Lang(l) => write!(f, "the lang item {:?}: {} (rule no-fallback: no build without it)", l.item, l.why),
            RunError::MainShape { main, what } => write!(f, "`{main}`: {what}"),
            RunError::NoHost { start } => {
                write!(f, "`{start}` is bstd's hosted entry, and this run was given no host table to start it with")
            }
            RunError::NoArgs { start } => {
                write!(f, "`{start}` is a C `main` of `argc` and `argv`, and this run was given no argument vector to call it with")
            }
            RunError::Args(error) => write!(f, "{error}"),
            RunError::OwnProcess { .. } => write!(f, "a Rust-edition program runs only in its own process (run.md piece 6)"),
            RunError::Const { constant, error } => write!(f, "`{constant}`: {error}"),
            RunError::Statics { error } => write!(f, "the program's statics: {error}"),
            RunError::Tls { error } => write!(f, "the program's thread-locals: {error}"),
            RunError::TlsCap { thread_local, cap } => write!(
                f,
                "thread-local {:#x} would be past the run's {cap} thread-local rows (rule bounded-progress: the table has a cap)",
                thread_local.0
            ),
            RunError::Front2(refusal) => write!(f, "{refusal}"),
            RunError::Crates(error) => write!(f, "the new front end's crates: {error}"),
            RunError::Edition { written } => write!(f, "the edition `{written}` is none the names library knows"),
            RunError::Names { shown } => write!(f, "the names library: {shown}"),
            RunError::Manifest { why } => write!(f, "the package's manifest: {why}"),
            RunError::NotBuilt { refusal, not_built, reached } => write!(
                f,
                "the program called a function this build of blaze cannot build yet and was stopped there: {refusal} ({not_built} of {reached} reachable functions are not built yet)"
            ),
            RunError::StaticFn { static_, key } => match static_ {
                Some(s) => write!(f, "the static {:#x} points to fn instance {:?}, which no code of the program reaches, so it is not built yet", s.0, key.0),
                None => write!(f, "a static points to fn instance {:?}, which no code of the program reaches, so it is not built yet", key.0),
            },
            RunError::Trapped { trap } => write!(f, "{trap}"),
            RunError::Roots(error) => write!(f, "{error}"),
            RunError::UnwindRaised { function } => write!(
                f,
                "the program panicked and `{function}` raised the panic to unwind (`{UNWIND_RAISE}`): unwinding from code records is not registered yet (run.md piece 11, part C), so the run was stopped at the raise"
            ),
        }
    }
}

impl std::error::Error for RunError {}

impl RunError {
    /// This error as findings: the front end's refusals as they are; a later stage's as one
    /// refusal at the item of the function it names, under `ladder:program` (the build, its
    /// checker or its backend refused the program); none for a failure of placing or running.
    pub fn refusals(self) -> std::vec::Vec<Refusal, Global> {
        let mut out = std::vec::Vec::new_in(Global);
        // A construct the build does not take yet, at its place: a `RefusalRule::Unsupported`
        // finding naming the construct.
        if let RunError::Build {
            ref function,
            error:
                BuildError::Unsupported { what, .. }
                | BuildError::UnsupportedPat { what, .. }
                | BuildError::UnsupportedType { what, .. },
            range: Some(r),
        } = self
        {
            out.push(Refusal {
                file: Some(function.at.file),
                rule: RefusalRule::Unsupported,
                place: function.at.place,
                start: r.start,
                end: r.end,
                secondary: None,
                construct: Some(what),
                message: std::format!("{what} {NOT_YET}").into_boxed_str(),
            });
            return out;
        }
        let function = match self {
            RunError::Lower { refusals, .. } => return refusals,
            RunError::Place(_) => return out,
            ref other => other.function_at(),
        };
        out.push(Refusal {
            file: function.map(|at| at.file),
            rule: RefusalRule::Program,
            place: function.map_or(0, |at| at.place),
            start: 0,
            end: 0,
            secondary: None,
            construct: None,
            message: std::format!("{self}").into_boxed_str(),
        });
        out
    }

    /// Where the function this error is about is written, when it names one.
    fn function_at(&self) -> Option<At> {
        match *self {
            RunError::Lower { .. } | RunError::Place(_) => None,
            // The function that was called and is not built: its refusal's own place.
            RunError::NotBuilt { ref refusal, .. } => refusal.function_at(),
            RunError::Check { ref function, .. }
            | RunError::Need { ref function }
            | RunError::Types { ref function, .. }
            | RunError::Build { ref function, .. }
            | RunError::ItemRefused { ref function, .. }
            | RunError::NoAdt { ref function, .. }
            | RunError::Emit { ref function, .. }
            | RunError::CodeRecord { ref function, .. }
            | RunError::Callee { ref function, .. }
            | RunError::LeftOut { ref function, .. }
            | RunError::Projection { ref function, .. }
            | RunError::Resolve { ref function, .. }
            | RunError::NoBuiltinCall { ref function, .. }
            | RunError::Vtable { ref function, .. }
            | RunError::Poly { ref function, .. }
            | RunError::MainShape { main: ref function, .. }
            | RunError::NoHost { start: ref function }
            | RunError::NoArgs { start: ref function }
            | RunError::OwnProcess { start: ref function }
            | RunError::UnwindRaised { ref function }
            | RunError::ConstAt { ref function, .. }
            | RunError::Const { constant: ref function, .. } => Some(function.at),
            RunError::TooManyInstances
            | RunError::OverflowDisagrees { .. }
            | RunError::NoMain
            | RunError::OneBody { .. }
            | RunError::PriorEnsureFailure { .. }
            | RunError::StaticRecord { .. }
            | RunError::Lang(_)
            | RunError::Statics { .. }
            | RunError::Tls { .. }
            | RunError::TlsCap { .. }
            | RunError::Front2(_)
            | RunError::Crates(_)
            | RunError::Edition { .. }
            | RunError::Manifest { .. }
            | RunError::StaticFn { .. }
            | RunError::Trapped { .. }
            | RunError::Roots(_)
            | RunError::Args(_)
            | RunError::Names { .. } => None,
        }
    }
}

/// The build's questions answered from the front end: ADTs, literals, lang fns, `Drop` impls,
/// ABIs and intrinsics; and each `const` item's evaluated value, by item.
struct FrontAdts<'a, P>(&'a P, usize, &'a [(ItemKey, DataRecord<Global>)], &'a BackLangs, &'a Bodies<'a>);

/// The fn whose `#[track_caller]` a call of `instance` (asked in fn row `asking`'s world)
/// takes: a trait method's selected impl item (an impl-only `#[track_caller]`, such as
/// `Result::from_residual`, matches between caller and callee), or the item itself where it is
/// no trait method. The one route to the trait's DECLARATION is a call through a trait object
/// (`Self` is `dyn Trait`, no impl item to select): the attribute on the declaration applies
/// to every slot (blaze-build walk/track_caller.rs `refuse_tracked_slot`). Every other
/// refusal is the build's (`BuildError::Select`), a lazy `Missing` among them so `make_asked`
/// fills it: never the declaration's attribute in its place, which gave caller and callee
/// two ABIs (one passing the hidden location, one not; rule 3).
///
/// A body the LANGUAGE gives (fn_item_resolve.rs `language_body`: a closure's or a fn item's
/// `Fn*` method, a builtin clone, ..) is answered first, by the rule the call loop takes for
/// it, before selection: selection finds written impls only, so its `NoImpl` there is the
/// expected answer, and refusing it refused every closure call (dedup-1127, 3585c56945:
/// "`catch_unwind::do_call`: selecting an impl: resolving `FnOnce::call_once`: no impl ..
/// holds"; tests/d106_language_bodies.rs). A shim reader's own `Err` is this question's.
pub(crate) fn track_caller_item<P: FrontEnd>(program: &P, adts: &dyn Adts, asking: usize, instance: Instance, ground: &mut PortableTys<'_>) -> Result<TrackedBy, BuildError> {
    use crate::fn_item_resolve::{LanguageBody, language_body, language_body_past_no_impl};
    match language_body(program, adts, instance, ground)? {
        Some(LanguageBody::OwnKey) => return Ok(TrackedBy::Item(instance.item)),
        Some(LanguageBody::Redirect(item, _)) => return Ok(TrackedBy::Item(item)),
        Some(LanguageBody::Built | LanguageBody::Callable) => return Ok(TrackedBy::LanguageBody),
        None => {}
    }
    match program.resolve(asking, instance.item, instance.args, ground) {
        Ok((resolved, _)) => Ok(TrackedBy::Item(resolved)),
        Err(e @ blaze_typeck::ResolveError::NoImpl { trait_, .. }) => {
            match language_body_past_no_impl(program, asking, instance, trait_, ground).map_err(BuildError::Select)? {
                Some(LanguageBody::OwnKey) => return Ok(TrackedBy::Item(instance.item)),
                Some(LanguageBody::Redirect(item, _)) => return Ok(TrackedBy::Item(item)),
                Some(LanguageBody::Built | LanguageBody::Callable) => return Ok(TrackedBy::LanguageBody),
                None => {}
            }
            const PAST: BuildError = BuildError::Malformed { what: "a callee's arguments past their ground table (run.rs `track_caller_item`)" };
            let view = ground.view();
            let args = view.list(instance.args).map_err(|_| PAST)?;
            let self_is_object = match args.first() {
                Some(&self_ty) => matches!(view.node(self_ty).map_err(|_| PAST)?, PNode::Dynamic(_)),
                None => false,
            };
            if self_is_object { Ok(TrackedBy::Item(instance.item)) } else { Err(BuildError::Select(e)) }
        }
        Err(e) => Err(BuildError::Select(e)),
    }
}

/// Whose `#[track_caller]` decides a call ([`track_caller_item`]): the one answer the caller
/// and the callee's own build both take (blaze-build walk/track_caller.rs), so they agree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TrackedBy {
    /// That fn's attribute, as the front end reads it (`FrontEnd::track_caller`): the selected
    /// impl's fn, the fn itself, a body the language gives at the fn's own key
    /// (`LanguageBody::OwnKey`), or the trait's declaration for a trait object's call.
    Item(ItemKey),
    /// A body the builder makes with no hidden location (`LanguageBody::Built`, `Callable`): a
    /// closure's body, a fn item's or pointer's `Fn*` shim, a builtin clone, a coroutine's
    /// entry. Never tracked, as rustc's `InstanceKind::requires_caller_location` answers
    /// `false` for its shims (`FnPtrShim`, `CloneShim`) and blaze builds no
    /// `closure_track_caller`.
    LanguageBody,
}

impl TrackedBy {
    /// The `Adts::track_caller` answer: the item's attribute as `program` reads it, or `false`.
    pub(crate) fn answer<P: FrontEnd>(self, program: &P) -> Option<bool> {
        match self {
            TrackedBy::Item(item) => program.track_caller(item),
            TrackedBy::LanguageBody => Some(false),
        }
    }
}

/// What the build reads of the checked bodies beyond each one's own: every record (a float
/// literal's type) and every closure's facts.
struct Bodies<'a> {
    target: blaze_build::layout::TargetLayout,
    checked: &'a [Option<Checked<'static>>],
    /// Each constant and const block an instance built so far reads, at its ground arguments,
    /// as the front end evaluated it before that instance's walk (front2/const_at.rs): what
    /// [`FrontAdts`]'s `const_value` and `const_block_value` read.
    const_at: crate::front2::const_at::ConstTable<'static>,
    closures: ClosureTable,
    /// Every async block's facts, the states of the coroutine instances built so far, and the
    /// library's async items (front2/coroutines.rs).
    coroutines: crate::front2::coroutines::Coroutines,
    /// What [`FrontAdts`]'s `overflow_checks` answers: the build's caller's setting (D101).
    overflow: OverflowChecks,
    /// What [`FrontAdts`]'s `ub_checks` answers: on the record path the key's
    /// `Settings::debug_assertions` (code_records.rs), so the key covers it (rule 21).
    ub: blaze_build::UbChecks,
    /// What [`FrontAdts`]'s `panic` answers: on the record path the program's strategy (the
    /// key's, from which its inputs were made); Abort on the in-process paths (D91).
    panic: blaze_build::Panic,
    /// The build's allocator, handed down from its caller: the scratch of [`FrontAdts`]'s
    /// answers (an opaque type's hidden type, a promoted fn's key).
    alloc: Alloc<'a>,
}

/// One built coroutine instance, its three functions kept until each one's slot is reached
/// (`build_from`): `parts` by [`crate::front2::coroutines::Part`], poll, resume, drop.
struct BuiltParts {
    owner: ItemKey,
    ordinal: u32,
    args: Vec<PTy, Global>,
    parts: [Option<blaze_build::Built<Global>>; 3],
    /// The state it was built into, its full lay digested (code_reads.rs `laid_answer`): each
    /// part's `Laid` row.
    laid: ContentId,
    /// What its build asked (run/lay_states.rs `build_laid`), one log for the three parts:
    /// each part's make takes these rows into its read list (run/make_one.rs `build_one`).
    reads: crate::code_records::reads::ReadLog<'static>,
}

/// The most owner fns one instance's coroutine lay may have checked on demand (make_one.rs's
/// `Step::Check` loop; rule 18): past it the build is refused by name, never waited on.
const MOST_HELD_COROUTINES: usize = 4096;

/// Every closure's facts ([`LayoutFacts::closure`]), made from the check record of the body
/// that holds it by `blaze_build::layout::closure_facts` ([`ClosureTable::add`]), sorted by
/// (owner, ordinal). THE ONE RULE for every kind of body (rule 30): a fn's checked body (the
/// build's table, [`ClosureTable::of`]) and a constant's or a const block's body the constant
/// evaluator checked (front2/consts.rs `Consts::closures`) each add their closures here, keyed
/// by the owner the checker wrote into the closure's type (`BodyView::owner`, writeback.rs).
/// A closure whose owner did not check has no row: the builder refuses it, naming it.
pub struct ClosureTable {
    tys: PortableTys<'static>,
    rows: Covariant<'static, CapVec<(ItemKey, u32, Result<(blaze_build::FnTrait, PTy, PTy), BuildError>)>>,
}

impl ClosureTable {
    /// An empty table; `alloc` holds its types and its rows for the build or evaluator that
    /// keeps it.
    pub fn new(alloc: Alloc<'static>) -> ClosureTable {
        ClosureTable { tys: PortableTys::new_in(alloc), rows: Covariant::new(CapVec::new(), alloc) }
    }

    /// `alloc` holds the table's types for the build that keeps it, and each closure's scratch.
    fn of<P: FrontEnd>(program: &P, checked: &[Option<Checked<'static>>], alloc: Alloc<'static>) -> Result<ClosureTable, RunError> {
        let mut table = ClosureTable::new(alloc);
        for (i, done) in checked.iter().enumerate() {
            let Some(done) = done else { continue };
            let sig = program.sig(i).ok_or_else(|| missing_row(i))?;
            let generics = sig.parent_count + sig.own_count;
            let exec = published_exec(program, i, done)?;
            table.add(&exec, generics, alloc);
        }
        Ok(table)
    }

    /// The facts of every closure of `body` (checked as `checked`; `generics` its owner's
    /// parameter count, parents first), under the body's owner. A body whose owner already
    /// has rows (one fn body checked again for each of its const blocks) adds none: one body
    /// is one check, so its facts are the same.
    pub fn add(&mut self, exec: &CheckedExecBody<'_>, generics: u32, scratch: Alloc<'_>) {
        let body = &exec.body();
        let checked = exec.checked();
        let owner = body.owner;
        let count = checked.closures.len();
        if count == 0 || self.rows.binary_search_by_key(&(owner, 0), |r| (r.0, r.1)).is_ok() {
            return;
        }
        let at = self.rows.partition_point(|r| r.0 < owner);
        with alloc = self.rows.get().1 {
            for (ordinal, index) in (0..=u32::MAX).zip(0..count) {
                let facts = blaze_build::layout::closure_facts(body, checked, ordinal, generics, &mut self.tys, scratch);
                self.rows.insert_shift(at + index, (owner, ordinal, facts));
            }
        }
    }

    pub fn get(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::layout::ClosureFacts<'_>> {
        let at = self.rows.binary_search_by_key(&(owner, ordinal), |r| (r.0, r.1)).ok()?;
        let (kind, sig, env) = *self.rows.as_slice().get(at)?.2.as_ref().ok()?;
        Some(blaze_build::layout::ClosureFacts { types: self.tys.view(), kind, sig, env })
    }
}

/// The front end's normalization as the builder asks it: an answer not given is the builder's
/// own refusal naming the projection.
/// Whether `e` is a need the front end can fill (`FrontEnd::make_asked`) before the step is
/// taken again: an instance question's `Missing` (an answer no check made), an ADT whose row
/// is not made (`NoAdt`: the lazy program's `adt` noted its head), or an unmade ADT/record
/// fact (`MissingRecord`: the lazy program's `discriminant` / `repr` / `valid_range` noted
/// its head). A front end that noted nothing makes nothing, and `e` is the refusal.
fn build_error_asks_again(error: &BuildError) -> bool {
    matches!(error, BuildError::Select(blaze_typeck::ResolveError::Missing(_)) | BuildError::NoAdt { .. } | BuildError::MissingRecord { .. })
}

fn layout_refusal_asks_again(why: &blaze_build::layout::Refusal) -> bool {
    use blaze_build::layout::Refusal;
    match why {
        Refusal::NoAdt(_) | Refusal::Missing(_) => true,
        Refusal::Ground(error) | Refusal::FieldGround { error, .. } => build_error_asks_again(error),
        Refusal::Unsupported(_) | Refusal::Malformed(_) | Refusal::Recursive | Refusal::TooLarge
        | Refusal::UnsizeTailsPast { .. } | Refusal::NoClosure { .. } | Refusal::NoCoroutine { .. }
        | Refusal::NoSize(_) => false,
    }
}

fn asks_again(e: &RunError) -> bool {
    match e {
        RunError::Build { error, .. } | RunError::ItemRefused { error, .. } => build_error_asks_again(error),
        RunError::Resolve { error, .. } => matches!(error, ResolveError::Missing(_)),
        RunError::NoAdt { .. } => true,
        RunError::Vtable { why: VtableFail::Layout(error), .. } => layout_refusal_asks_again(&error.why),
        RunError::Vtable { why: VtableFail::Build(error), .. } => build_error_asks_again(error),
        RunError::Vtable { why: VtableFail::Shape(_) | VtableFail::NoDropGlue, .. }
        | RunError::Lower { .. } | RunError::TooManyInstances | RunError::OverflowDisagrees { .. }
        | RunError::Check { .. } | RunError::Need { .. } | RunError::Types { .. }
        | RunError::Emit { .. } | RunError::CodeRecord { .. } | RunError::Callee { .. }
        | RunError::LeftOut { .. } | RunError::ConstAt { .. } | RunError::Projection { .. }
        | RunError::NoBuiltinCall { .. } | RunError::Poly { .. } | RunError::Place(_)
        | RunError::NoMain | RunError::OneBody { .. } | RunError::PriorEnsureFailure { .. }
        | RunError::StaticRecord { .. } | RunError::Lang(_) | RunError::MainShape { .. }
        | RunError::NoHost { .. } | RunError::NoArgs { .. } | RunError::Args(_)
        | RunError::OwnProcess { .. } | RunError::Const { .. } | RunError::Statics { .. }
        | RunError::Tls { .. } | RunError::TlsCap { .. } | RunError::Front2(_) | RunError::Crates(_)
        | RunError::Edition { .. } | RunError::Names { .. } | RunError::Manifest { .. }
        | RunError::NotBuilt { .. } | RunError::UnwindRaised { .. } | RunError::StaticFn { .. }
        | RunError::Trapped { .. } | RunError::Roots(_) => false,
    }
}

fn normalized<P: FrontEnd>(program: &P, trait_: ItemKey, name: blaze_typeck::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, BuildError> {
    match program.normalize(trait_, name, args, ground) {
        Ok(Some(t)) => Ok(blaze_build::NormStep::Reduced(t)),
        Ok(None) => Err(BuildError::Projection { trait_, name }),
        // The solver's own refusal (an unmade answer is `Missing`, which the instance loop
        // makes and asks again), never "not normalized".
        Err(e) => Err(BuildError::Select(e)),
    }
}

/// `called` as a closure's `Fn*` method instance (`[closure, (A..)]` with the item one of
/// [`Adts::fn_trait_method`]'s): its owner's index, which tables it; `Ok(None)` for any other
/// call; `Err` when its arguments are past the ground table (fn_shim.rs `past_ground`).
fn closure_owner<P: FrontEnd>(program: &P, adts: &dyn Adts, called: Instance, ground: &PortableTys<'_>) -> Result<Option<usize>, BuildError> {
    let methods = [blaze_build::FnTrait::Fn, blaze_build::FnTrait::FnMut, blaze_build::FnTrait::FnOnce];
    if !methods.into_iter().any(|w| adts.fn_trait_method(w) == Some(called.item)) {
        return Ok(None);
    }
    let Some(&first) = ground.view().list(called.args).map_err(crate::fn_shim::past_ground)?.first() else { return Ok(None) };
    let Some(of) = blaze_build::closure_of(ground.view(), first) else { return Ok(None) };
    Ok(program.fn_index(of.owner))
}

/// The tabled index `called` runs as where the LANGUAGE gives its trait's method and no impl
/// is selected: an async block's `Future::poll` (its owner's, front2/coroutines.rs), a
/// closure's `Fn*` method (its owner's, [`closure_owner`]), a fn item's or pointer's `Fn*`
/// method (its shim, fn_shim.rs; a pointer's at the `Fn*` trait method's own row). One answer
/// for a call's callee and for a vtable's method word (census g091226: 467 words "NoImpl at a
/// closure" while calls found the closure's body). `Err`: a shim instance whose arguments are
/// past the ground table (clone_shim.rs, fn_shim.rs), which stops the chain, never read as "the
/// next rule".
fn language_owner<P: FrontEnd>(program: &P, adts: &dyn Adts, mut called: Instance, ground: &PortableTys<'_>) -> Result<Option<usize>, BuildError> {
    let mut shims: [Option<ItemKey>; 8] = [None; 8];
    let mut n = 0usize;
    for slot in &mut shims {
        let Some(target) = blaze_build::vtable_shim_of(called, ground.view()) else {
            break;
        };
        *slot = Some(target.item);
        n += 1;
        called = target;
    }
    // The rules in order, the first that answers wins; an `Err` of any leaves at once.
    if let Some(c) = crate::front2::coroutines::owner_of(program, adts, called, ground) {
        return Ok(Some(c));
    }
    if let Some(c) = closure_owner(program, adts, called, ground)? {
        return Ok(Some(c));
    }
    if let Some(c) = crate::fn_shim::fn_shim_owner(program, adts, called, ground)? {
        return Ok(Some(c));
    }
    if let Some(c) = blaze_build::reify_shim_of(called, ground.view()).and_then(|t| program.fn_index(t.item)) {
        return Ok(Some(c));
    }
    if let Some(target) = blaze_build::mono_outline_of(called, ground.view()) {
        return Ok(program.fn_index(target.owner));
    }
    if let Some(target) = blaze_build::witness_body_of(called, ground.view()) {
        return Ok(program.fn_index(target.owner));
    }
    if let Some(c) = crate::clone_shim::language_from(program, called, ground)?.and_then(|f| program.fn_index(f.from)) {
        return Ok(Some(c));
    }
    if let Some(c) = crate::clone_shim::language_fn_ptr(program, called, ground)?.and_then(|f| program.fn_index(f.item)) {
        return Ok(Some(c));
    }
    Ok(shims.iter().take(n).rev().flatten().find_map(|&item| program.fn_index(item)))
}

/// What a by-value `self` `VTableShim` build needs from its tabled row (one home for `run.rs`
/// and `run/make_one.rs`).
#[derive(Clone, Copy)]
struct VtableShimPlan {
    target: Instance,
    owner_args: List,
    needs_sig: bool,
}

/// `Err`: the target's arguments past the ground table (fn_shim.rs `past_ground`), never the
/// plan of a plain target.
fn vtable_shim_plan(adts: &dyn Adts, target: Instance, ground: &PortableTys<'_>) -> Result<VtableShimPlan, BuildError> {
    if let Some(s) = crate::fn_shim::fn_shim_of(adts, target, ground)? {
        return Ok(match s.item {
            Some((_, fn_args)) => VtableShimPlan { target, owner_args: fn_args, needs_sig: true },
            None => VtableShimPlan { target, owner_args: List::EMPTY, needs_sig: false },
        });
    }
    if adts.fn_trait_method(blaze_build::FnTrait::FnOnce) == Some(target.item) {
        if let [first, _] = ground.view().list(target.args).map_err(crate::fn_shim::past_ground)? {
            if let Some(of) = blaze_build::closure_of(ground.view(), *first) {
                return Ok(VtableShimPlan { target, owner_args: of.owner_args, needs_sig: false });
            }
        }
    }
    Ok(VtableShimPlan { target, owner_args: target.args, needs_sig: true })
}

/// The refusal of `function`'s call of trait fn `called` when impl selection refused it: a
/// [`RunError::NoBuiltinCall`] when `called` is an `Fn*` method at a `Self` the language gives
/// that impl for (fn_shim.rs `builtin_shape`: its built-in rule did not make it, so "no impl
/// holds" would name the wrong gap), else [`RunError::Resolve`] with `Self`'s form. A
/// `Missing` answer stays a `Resolve`: it is a question to ask and take the step again
/// (`asks_again`), never a refusal of the shape.
fn resolve_refusal<P: FrontEnd>(program: &P, adts: &dyn Adts, ground: &PortableTys<'_>, function: Named, called: Instance, error: blaze_typeck::ResolveError) -> RunError {
    let path = program.item_named(called.item);
    if !matches!(error, blaze_typeck::ResolveError::Missing(_)) {
        match crate::fn_shim::builtin_shape(adts, called, ground) {
            Ok(Some(shape)) => return RunError::NoBuiltinCall { function, callee: called.item, path, shape, error },
            Ok(None) => {}
            // Its arguments past the ground table: that malformed instance is the refusal.
            Err(error) => return RunError::Build { function, error, range: None },
        }
    }
    let at = crate::callee_shown::self_shown(program, ground.view(), called.args);
    RunError::Resolve { function, callee: called.item, path, at, error }
}

/// A [`crate::clone_shim::NoteError`] of `function`'s call of `called` as the run's refusal: the
/// solver's as [`RunError::Resolve`] with `Self`'s form, a build fact's as [`RunError::Build`].
/// THE ONE HOME of that mapping (a builtin clone's note, a shim's fn item self).
fn note_refusal<P: FrontEnd>(program: &P, ground: &PortableTys<'_>, function: Named, called: Instance, error: crate::clone_shim::NoteError) -> RunError {
    match error {
        crate::clone_shim::NoteError::Resolve(error) => {
            let at = crate::callee_shown::self_shown(program, ground.view(), called.args);
            RunError::Resolve { function, callee: called.item, path: program.item_named(called.item), at, error }
        }
        crate::clone_shim::NoteError::Build(error) => RunError::Build { function, error, range: None },
    }
}

/// The lang ADTs the builder asks for ([`blaze_build::Adts::lang_adt`]), asked of the front end
/// once before the build: a lookup the front end refuses stops the build by the item's name
/// ([`RunError::Lang`]), never a quiet `None` at the builder's question.
struct BackLangs {
    asked: [(LangItem, Option<ItemKey>); 2],
}

impl BackLangs {
    const ITEMS: [LangItem; 2] = [LangItem::ManuallyDrop, LangItem::OwnedBox];

    fn of<P: FrontEnd>(program: &P) -> Result<BackLangs, RunError> {
        let mut asked = [(LangItem::ManuallyDrop, None); 2];
        for (slot, item) in asked.iter_mut().zip(Self::ITEMS) {
            *slot = (item, program.lang_item(item).map_err(RunError::Lang)?);
        }
        Ok(BackLangs { asked })
    }
}

/// The constant evaluator's world: the front end's items and the checked bodies, and the value
/// records made so far (each read back by the constants that read it).
struct FrontConsts<'a, P> {
    program: &'a P,
    checked: &'a [Option<Checked<'static>>],
    // Infallible ConstWorld queries defer missing-row errors until the end of this step.
    missing: core::cell::Cell<Option<usize>>,
    store: Vec<ConstRecord<Alloc<'static>>, Global>,
}

/// As [`FrontAdts`]'s facts: the front end's ADTs and reprs.
impl<P: FrontEnd> LayoutFacts for FrontConsts<'_, P> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.program.adt(key)
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        self.program.repr(key)
    }

    /// The front end's answer (the seam's `discriminant`). Its `Missing` is the enum's unmade
    /// head; every reader asks `adt` or `repr` of the enum first, which refuse it as the head's
    /// need, so it reaches no reader of a value record.
    fn discriminant(&self, adt: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        self.program.discriminant(adt, variant)
    }

    /// The front end's answer (the seam's `valid_range`): the same one the code builder's
    /// layout reads ([`FrontAdts`]), so a constant and the code agree on every niche.
    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        self.program.valid_range(key)
    }

    fn normalize(&self, trait_: ItemKey, name: blaze_typeck::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, BuildError> {
        normalized(self.program, trait_, name, args, ground)
    }
}

impl<P: FrontEnd> ConstWorld for FrontConsts<'_, P> {
    fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> {
        let Some(i) = self.program.fn_index(item) else { return Ok(None) };
        let function = self.program.function(i).ok_or(blaze_typeck::Missing)?;
        let Some((body, l)) = function.body else { return Ok(None) };
        // Not checked yet: the evaluator stops with `NeedKind::Body`.
        let Some(Some(checked)) = self.checked.get(i) else { return Err(blaze_typeck::Missing) };
        let lits = Lits { text: &l.text, exprs: (&l.exprs, &l.expr_ranges), pats: (&l.pats, &l.pat_ranges) };
        let view = body.view(self.program.body_types(i));
        Ok(Some(Typed::new(view, checked, function.text, lits, self.program.code_of(i).ok_or(blaze_typeck::Missing)?)))
    }

    /// Constructors and explicit qualifiers precede caller-specific purity checks.
    fn fn_kind(&self, item: ItemKey) -> ConstFnKind {
        let missing = ConstFnKind::Missing(blaze_consteval::Fact::Signature);
        let Some(i) = self.program.fn_index(item) else { return missing };
        let Some(function) = self.program.function(i) else {
            self.missing.set(Some(i));
            return missing;
        };
        match function.kind {
            FnKind::Ctor => {
                self.program.ctor_of(item).map_or(missing, |(adt, variant)| ConstFnKind::Ctor { adt, variant })
            }
            FnKind::Free | FnKind::Trait(_) | FnKind::Impl(_) | FnKind::Foreign | FnKind::Const | FnKind::Static => {
                if function.const_fn { ConstFnKind::Const } else { ConstFnKind::NotConst }
            }
        }
    }

    fn is_pure_consteval(&self, caller: ItemKey, callee: ItemKey) -> bool {
        self.program.const_eval_call_decision(caller, callee).is_ok_and(|d| d.is_pure_consteval())
    }

    fn const_purity_denied(&self, caller: ItemKey, callee: ItemKey) -> bool {
        // The front end resolves the defining unit of each key separately.
        // Missing edition or signature rows must surface before the machine's
        // NotConstFn refusal can be reported as a user error.
        match self.program.const_eval_call_decision(caller, callee) {
            Ok(decision) => decision.const_purity_denied(),
            Err(missing_item) => {
                self.missing.set(self.program.fn_index(missing_item));
                true
            }
        }
    }

    fn code_id(&self, item: ItemKey) -> ContentId {
        let Some(i) = self.program.fn_index(item) else { return crate::symbols::item_identity(item) };
        match self.program.code_of(i) {
            Some(code) => code,
            None => {
                self.missing.set(Some(i));
                crate::symbols::item_identity(item)
            }
        }
    }

    fn code_signature(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        let index = self.program.fn_index(item)?;
        self.program.function(index)?.body?;
        self.program.sig(index)
    }

    fn is_static(&self, item: ItemKey) -> bool {
        self.program.static_item(item).is_some()
    }

    fn record(&self, key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> {
        self.store.iter().find(|r| r.key == key).ok_or(blaze_typeck::Missing)
    }

    fn explicit_discriminant(&self, _: ItemKey, _: u32) -> Option<ItemKey> {
        None
    }

    /// The item [`FrontAdts`]'s `fn_trait_method` answers the builder: the program's lang
    /// trait's method, by the one map (front2/langs.rs `fn_trait_method`).
    fn fn_trait_method(&self, which: blaze_build::FnTrait) -> blaze_consteval::FnTraitMethod {
        use blaze_consteval::FnTraitMethod::{Absent, Found};
        let (lang, name) = crate::front2::langs::fn_trait_method(which);
        self.program.lang_trait_fn(lang, name).map_or(Absent, Found)
    }

    fn deref_method(&self, mutbl: Mutbl) -> blaze_consteval::FnTraitMethod {
        use blaze_consteval::FnTraitMethod::{Absent, Found};
        let (lang, name) = match mutbl {
            Mutbl::Not => (LangItem::Deref, "deref"),
            Mutbl::Mut => (LangItem::DerefMut, "deref_mut"),
        };
        self.program.lang_trait_fn(lang, name).map_or(Absent, Found)
    }
}

/// Every `const` item's value, evaluated once each with what it reads settled first, as the
/// build reads it: the record's bytes in the build's allocator.
fn eval_consts<P: FrontEnd>(
    program: &P,
    target: blaze_build::layout::TargetLayout,
    checked: &[Option<Checked<'static>>],
    ground: &mut PortableTys<'_>,
    static_instances: &mut Map<InstanceKey, Instance>,
    static_vtables: &mut Map<VtableKey, VtableRef>,
) -> Result<Vec<(ItemKey, DataRecord<Global>), Global>, RunError> using alloc: Alloc<'static> {
    let mut world = FrontConsts { program, checked, missing: core::cell::Cell::new(None), store: Vec::new_in(Global) };
    let mut layout = Layouts::with_target_layout_in(target, alloc);
    let mut codes = Codes::new_in(alloc);
    let mut out = Vec::new_in(Global);
    for i in 0..program.fn_count() {
        let function = program.function(i).ok_or_else(|| missing_row(i))?;
        // A `where const` condition is evaluated at each impl selection's arguments (front2
        // check.rs `eval_where_const`), never once on its own.
        if !matches!(function.kind, FnKind::Const | FnKind::Static) || function.body.is_none() || function.condition {
            continue;
        }
        let mut settle = Settle::new(Need { kind: NeedKind::Value, item: function.key, args: List::EMPTY }, 64, alloc);
        let mut last = None;
        while let Some(n) = settle.next() {
            let answer = value_of(&world, &mut layout, &mut codes, n.item, n.args, ground, Limits::DEFAULT, alloc);
            if let Some(row) = world.missing.get() {
                return Err(missing_row(row));
            }
            let step = match answer {
                Ok(Answer::Done(record)) => {
                    last = Some(record.key);
                    if !world.store.iter().any(|r| r.key == record.key) {
                        world.store.push(record);
                    }
                    settle.done();
                    Ok(())
                }
                Ok(Answer::Need(need)) => settle.need(need),
                Err(error) => Err(error),
            };
            step.map_err(|error| RunError::Const { constant: function.named(), error })?;
        }
        let Some(record) = last.and_then(|key| world.store.iter().find(|r| r.key == key)) else {
            return Err(RunError::Build {
                function: function.named(),
                error: BuildError::Malformed { what: "a settled constant left no record" },
                range: None,
            });
        };
        if matches!(function.kind, FnKind::Static) {
            for named in &record.fns {
                static_instances.insert(named.key, named.instance);
            }
        }
        for named in &record.vtables {
            static_vtables.insert(named.key, named.vtable);
        }
        let mut allocs = Vec::with_capacity_in(record.data.allocs.len(), Global);
        for a in record.data.allocs.iter() {
            let mut bytes = Vec::with_capacity_in(a.bytes.len(), Global);
            bytes.extend_from_slice(&a.bytes);
            let mut relocs = Vec::with_capacity_in(a.relocs.len(), Global);
            relocs.extend_from_slice(&a.relocs);
            allocs.push(DataAlloc { bytes, align: a.align, mutable: a.mutable, relocs });
        }
        out.push((function.key, DataRecord { allocs }));
    }
    Ok(out)
}

/// The layout's facts from the front end: each the seam's own answer.
impl<P: FrontEnd> LayoutFacts for FrontAdts<'_, P> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.0.adt(key)
    }

    /// As front.rs read the ADT's `#[repr(..)]`.
    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        self.0.repr(key)
    }

    /// The front end's answer (the seam's `discriminant`; its `Missing` as [`FrontConsts`]'s).
    fn discriminant(&self, adt: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        self.0.discriminant(adt, variant)
    }

    /// The front end's `rustc_layout_scalar_valid_range_*` bounds (the seam's `valid_range`:
    /// front2's heads.rs `AdtRow::valid`).
    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        self.0.valid_range(key)
    }

    fn normalize(&self, trait_: ItemKey, name: blaze_typeck::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, BuildError> {
        normalized(self.0, trait_, name, args, ground)
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::layout::ClosureFacts<'_>> {
        self.4.closures.get(owner, ordinal)
    }

    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::CoroutineFacts<'_>> {
        self.4.coroutines.table.get(owner, ordinal)
    }

    /// `Missing` until the driver has built that instance ([`build_coroutines`]): the body
    /// that asked is then built again.
    fn coroutine_state(&self, owner: ItemKey, ordinal: u32, args: &[PTy], _: PTys<'_>) -> Result<Option<blaze_build::StateShape>, Missing> {
        self.4.coroutines.state(owner, ordinal, args)
    }

    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, BuildError> {
        crate::front2::coroutines::opaque_hidden(self.0, self.4.checked, self, opaque, args, ground, self.4.alloc)
    }
}

impl<P: FrontEnd> Adts for FrontAdts<'_, P> {
    fn target_layout(&self) -> blaze_build::layout::TargetLayout { self.4.target }

    fn fn_call_sig(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        self.0.fn_call_sig(item)
    }

    fn call_arg_binding(&self, owner: ItemKey, call: ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
        self.0.call_arg_binding(owner, call)
    }

    fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<blaze_build::ParamDefault> {
        self.0.fn_param_default(item, slot)
    }

    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.0.adt(key)
    }

    fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> {
        self.0.opaque_of(opaque)
    }

    fn overflow_checks(&self) -> OverflowChecks {
        self.4.overflow
    }

    fn ub_checks(&self) -> blaze_build::UbChecks {
        self.4.ub
    }

    fn panic(&self) -> blaze_build::Panic {
        self.4.panic
    }

    fn facts(&self) -> &dyn LayoutFacts {
        self
    }

    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        self.0.int_lit(owner, expr)
    }

    fn int_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        self.0.int_pat(owner, pat)
    }

    fn byte_str(&self, owner: ItemKey, expr: ExprId) -> Option<&[u8]> {
        self.0.string(owner, expr)
    }

    fn str_lit(&self, owner: ItemKey, expr: ExprId) -> Option<&str> {
        core::str::from_utf8(self.0.string(owner, expr)?).ok()
    }

    /// The front end's (front2: front2/fmt_template.rs, from the lowering's `FormatArgs` row).
    fn format_template(&self, owner: ItemKey, expr: ExprId) -> Option<&[blaze_build::FmtPiece<'_>]> {
        self.0.format_template(owner, expr)
    }

    fn fmt_argument_new(&self, trait_: blaze_typeck::FmtTrait) -> Option<ItemKey> {
        self.0.fmt_argument_new(trait_)
    }

    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        self.0.fmt_argument_adt()
    }

    /// The literal's bits at the type its body's check gave it: `f32`'s in the low 32, else
    /// `f64`'s (each rounded once from the text by the front end).
    fn float_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        let (wide, narrow) = self.0.float_lit(owner, expr)?;
        let done = self.4.checked.get(self.0.fn_index(owner)?)?.as_ref()?;
        let ty = *done.expr_ty.get(usize::try_from(expr.0).ok()?)?;
        let PNode::Float(kind) = done.types.view().node(ty).ok()? else { return None };
        match kind {
            blaze_typeck::FloatTy::F32 => Some(u128::from(narrow)),
            blaze_typeck::FloatTy::F64 => Some(u128::from(wide)),
            blaze_typeck::FloatTy::F16 | blaze_typeck::FloatTy::F128 => None,
        }
    }

    /// A float literal pattern's magnitude at the type its body's check gave the pattern, as
    /// [`Adts::float_lit`] an expression's.
    fn float_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        let (wide, narrow) = self.0.float_pat(owner, pat)?;
        let done = self.4.checked.get(self.0.fn_index(owner)?)?.as_ref()?;
        let ty = *done.pat_ty.get(usize::try_from(pat.0).ok()?)?;
        let PNode::Float(kind) = done.types.view().node(ty).ok()? else { return None };
        match kind {
            blaze_typeck::FloatTy::F32 => Some(u128::from(narrow)),
            blaze_typeck::FloatTy::F64 => Some(u128::from(wide)),
            blaze_typeck::FloatTy::F16 | blaze_typeck::FloatTy::F128 => None,
        }
    }

    fn str_pat(&self, owner: ItemKey, pat: PatId) -> Option<&[u8]> {
        self.0.str_pat(owner, pat)
    }

    /// The `Fn*` lang traits' methods, as looked up when the program was made (the one map,
    /// front2/langs.rs `fn_trait_method`).
    fn fn_trait_method(&self, which: blaze_build::FnTrait) -> Option<ItemKey> {
        let (lang, name) = crate::front2::langs::fn_trait_method(which);
        self.0.lang_trait_fn(lang, name)
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        self.0.fn_lang(FnLang::named(name)?)
    }

    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        self.0.type_names()
    }

    fn future_poll(&self) -> Option<ItemKey> {
        self.4.coroutines.poll
    }

    fn async_items(&self) -> Option<blaze_build::AsyncItems> {
        self.4.coroutines.items
    }

    /// `ty`'s `Drop` impl, found by the ground type's head; its `drop` fn as the trait's, which
    /// the instance loop resolves to the impl's. Only a struct, enum or union can implement
    /// `Drop` (E0120; the Reference, "Destructors"): a closure, tuple, array, pointer, `dyn` or
    /// primitive has none and drops only its parts, so it is answered without the solver (a
    /// closure's selection would import it, which needs its owner's checked record). An ADT's
    /// impl covers every instance (E0366/E0367), so it is found in the ADT's own bucket with no
    /// argument imported (blaze-typeck `adt_drop_impl`). Impls are found by the trait, never by
    /// the module: any body's world sees them all.
    fn drop_impl(&self, ty: PTy, ground: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
        let Some((trait_, f)) = self.0.drop_trait() else { return Ok(None) };
        let PNode::Adt(adt, _) = ground.view().node(ty).map_err(|_| BuildError::Malformed { what: "a type past the ground table" })? else {
            return Ok(None);
        };
        // The scratch lives in the ground table's allocator: the caller's, handed down (D102).
        if self.0.adt_drop_impl(self.1, trait_, adt, ground.alloc()).map_err(BuildError::Select)?.is_none() {
            return Ok(None);
        }
        f.map(Some).ok_or(BuildError::Malformed { what: "the `drop` lang trait has no `drop` fn" })
    }

    fn drop_with_impl(
        &self,
        ty: PTy,
        context: PTy,
        ground: &mut PortableTys<'_>,
    ) -> Result<Instance, BuildError> {
        crate::front2::drop_with::resolve_instance(self.0, self.1, ty, context, ground)
    }

    /// The `index` / `index_mut` lang traits' methods, as looked up when the program was made
    /// (front2's `SEAM_LANGS`); the instance loop resolves a call at `[Self, Idx]` to the
    /// selected impl's, as for `deref_fn`.
    fn index_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        match mutbl {
            Mutbl::Not => self.0.lang_trait_fn(LangItem::Index, "index"),
            Mutbl::Mut => self.0.lang_trait_fn(LangItem::IndexMut, "index_mut"),
        }
    }

    fn deref_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        match mutbl {
            Mutbl::Not => self.0.lang_trait_fn(LangItem::Deref, "deref"),
            Mutbl::Mut => self.0.lang_trait_fn(LangItem::DerefMut, "deref_mut"),
        }
    }

    /// From [`BackLangs`]; an item outside it is one the builder never asks (its doc's list).
    fn lang_adt(&self, item: LangItem) -> Option<ItemKey> {
        self.3.asked.iter().find(|(i, _)| *i == item).and_then(|(_, k)| *k)
    }

    fn object_trait(&self, t: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> {
        self.0.object_trait(t)
    }

    fn abi(&self, item: ItemKey) -> Option<Abi> {
        self.0.fn_abi(item)
    }
    /// From the front end (`FrontEnd::nounwind`, front2 program/head_abi.rs): `extern
    /// "C"`/"system" and `#[rustc_nounwind]` fns are nounwind; "Rust", "rust-call", "C-unwind"
    /// and "system-unwind" fns are not (the Reference, "Functions",
    /// [items.fn.extern.unwind.behavior]).
    fn nounwind(&self, owner: ItemKey) -> Option<bool> {
        self.0.nounwind(owner)
    }

    fn fn_attrs(&self, owner: ItemKey) -> blaze_lir::func::FnAttrs {
        self.0.fn_attrs(owner)
    }

    /// The front end resolves the function's own or inherited caller-tracking attribute.
    /// Trait methods are resolved to their concrete impl item first so an impl-only
    /// `#[track_caller]` (such as `Result::from_residual`) matches between caller and callee.
    /// A lazy `ResolveError::Missing` is propagated as `BuildError::Select` so `make_asked` fills
    /// the missing impl bucket instead of falling back to the trait method (Rule 3).
    fn track_caller(&self, instance: Instance, ground: &mut PortableTys<'_>) -> Result<Option<bool>, BuildError> {
        Ok(track_caller_item(self.0, self, self.1, instance, ground)?.answer(self.0))
    }

    fn item_track_caller(&self, item: ItemKey) -> Option<bool> {
        self.0.track_caller(item)
    }

    /// The library's `#[lang = "panic_location"]` struct (core/src/panic/location.rs).
    fn location_adt(&self) -> Option<ItemKey> {
        self.0.lang_named("panic_location")
    }

    /// From the front end (`FrontEnd::caller_site`): item-relative, never a line (rule 71).
    fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        self.0.caller_site(owner, expr)
    }

    /// From the front end (`FrontEnd::caller_site_at`): item-relative, never a line (rule 71).
    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        self.0.caller_site_at(owner, offset)
    }

    /// From the front end (`FrontEnd::def_site`): item-relative, as `caller_site`.
    fn def_site(&self, item: ItemKey) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        self.0.def_site(item)
    }

    /// From the front end (`FrontEnd::expr_site`): a trap row's site, with no file.
    fn expr_site(&self, owner: ItemKey, expr: ExprId) -> Option<u32> {
        self.0.expr_site(owner, expr)
    }

    fn fn_sig_meta(&self, item: ItemKey) -> blaze_build::FnSigMeta<'_> {
        self.0.fn_sig_meta(item)
    }

    fn c_variadic(&self, item: ItemKey) -> Option<u32> {
        self.0.c_variadic(item)
    }

    /// From the fn's head (`FnHead::legacy_const_generics`, front2 heads.rs).
    fn legacy_const_generics(&self, item: ItemKey) -> &[u32] {
        self.0.legacy_const_generics(item)
    }

    fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
        self.0.static_item(item)
    }

    /// A `const` item's value: the front end's own (front2 evaluates every constant its bodies
    /// read) or, for a front that evaluates none, as `eval_consts` made it from the tabled
    /// constants (the two never both hold one: front2 tables no constant).
    ///
    /// `args` (the path's recorded arguments, ground at the instance: blaze-typeck
    /// `Checked::const_args_of`): a path with arguments reads the value pulled for this
    /// instance before its walk, at exactly those arguments (front2/const_at.rs; the table is
    /// keyed by the constant and its arguments, so `<u8 as P>::S` and `<Q as P>::S` are two
    /// rows). A front end that evaluates no constant at arguments pulls none;
    /// its records were evaluated at NO arguments, and its evaluator refuses a generic
    /// parameter it has none for, so such a record read no parameter and is the same at every
    /// instance. front2 makes no record at no arguments for a path with arguments
    /// (program.rs `const_values`): there the table is the only answer.
    fn const_value(&self, item: ItemKey, args: &[PTy]) -> Option<&DataRecord<Global>> {
        // A pulled row first, at no arguments too: a non-generic ADT's field default (RFC
        // 3681) is pulled at no arguments (const_at.rs `needs_of`) and has no program record.
        if let Some(record) = self.4.const_at.get(crate::front2::const_at::ConstNeed::Item(item), args) {
            return Some(record);
        }
        match self.0.const_record(item) {
            Some(record) => Some(record),
            None => self.2.iter().find(|(k, _)| *k == item).map(|(_, record)| record),
        }
    }

    /// `const { .. }` block `block` of `owner` at the instance's ground arguments `args`: the
    /// value pulled before the instance's walk (front2/const_at.rs), keyed by the block and its
    /// arguments, so `const { size_of::<T>() }` at `u64` and at `u16` are two rows.
    fn const_block_value(&self, owner: ItemKey, block: blaze_typeck::ExprId, args: &[PTy]) -> Option<&DataRecord<Global>> {
        self.4.const_at.get(crate::front2::const_at::ConstNeed::Block { owner, block }, args)
    }

    /// Promoted borrow `borrow` of `owner` at the instance's ground arguments `args`: the
    /// operand's value pulled before the instance's walk (front2/const_at.rs
    /// `ConstNeed::Promoted`), as a const block's is.
    fn promoted_value(&self, owner: ItemKey, borrow: blaze_typeck::ExprId, args: &[PTy]) -> Option<&DataRecord<Global>> {
        self.4.const_at.get(crate::front2::const_at::ConstNeed::Promoted { owner, borrow }, args)
    }

    /// The fn instance a constant's record names by key (`DataTarget::Fn(key)`: `const F: fn()
    /// -> i32 = seven;`, `const G: fn(u8) -> u8 = id::<u8>;`, a closure coerced in a constant,
    /// a fn declared in the constant's own block). The evaluator that made the record named the
    /// instance it made each fn word from (blaze-consteval `ConstRecord::fns`), so the front end
    /// that kept the record answers it, its arguments copied into `ground`
    /// ([`FrontEnd::const_fn_instance`]); nothing is searched for and no fn's body needs to be
    /// checked first. One answer for both paths (rule 30): the whole-program build here and the
    /// record walk's maker (run/make_one.rs) read the same records. The walk files the instance
    /// in `Built::refs`, which the build loop reaches like any callee and the maker declares in
    /// the made entry (its row, made on its first call through the pointer), so a later process
    /// that finds the record by key never asks again. `None` (refused by the walk as
    /// `BuildError::NoConstFnInstance`): no record of the front end names the key.
    fn const_fn_instance(&self, key: InstanceKey, ground: &mut PortableTys<'_>) -> Option<Instance> {
        self.0.const_fn_instance(key, ground, self.4.alloc)
    }

    fn const_vtable_ref(&self, key: VtableKey, ground: &mut PortableTys<'_>) -> Option<VtableRef> {
        self.0.const_vtable_ref(key, ground, self.4.alloc)
    }

    fn intrinsic(&self, item: ItemKey) -> Option<Intrinsic> {
        self.0.intrinsic(item)
    }

    fn witness_builtin(&self, item: ItemKey) -> Option<blaze_build::WitnessBuiltin> {
        witness_builtin(self.0, item)
    }
}

pub(crate) fn witness_builtin<P: FrontEnd>(program: &P, item: ItemKey) -> Option<blaze_build::WitnessBuiltin> {
    if Some(item) == program.fn_lang(FnLang::DropInPlace) {
        return Some(blaze_build::WitnessBuiltin::DropInPlace);
    }
    let path = program.item_named(item)?;
    let builtin = match path.as_ref() {
        "core::mem::size_of" => blaze_build::WitnessBuiltin::SizeOf,
        "core::mem::align_of" => blaze_build::WitnessBuiltin::AlignOf,
        "core::mem::size_of_val" => blaze_build::WitnessBuiltin::SizeOfVal,
        "core::mem::align_of_val" => blaze_build::WitnessBuiltin::AlignOfVal,
        "core::mem::drop" => blaze_build::WitnessBuiltin::Drop,
        "core::mem::forget" => blaze_build::WitnessBuiltin::Forget,
        "core::ptr::read" => blaze_build::WitnessBuiltin::PtrRead,
        "core::ptr::write" => blaze_build::WitnessBuiltin::PtrWrite,
        "core::ptr::copy" => blaze_build::WitnessBuiltin::Copy,
        "core::ptr::copy_nonoverlapping" => blaze_build::WitnessBuiltin::CopyNonoverlapping,
        "core::ptr::drop_in_place" => blaze_build::WitnessBuiltin::DropInPlace,
        _ if path.starts_with("core::ptr::const_ptr::") || path.starts_with("core::ptr::mut_ptr::") => {
            let row = program.fn_index(item)?;
            let sig = program.sig(row)?;
            let &first = sig.inputs.first()?;
            if !matches!(sig.types.node(first), Ok(PNode::Ptr(_, _))) {
                return None;
            }
            match path.rsplit("::").next()? {
                "add" => blaze_build::WitnessBuiltin::PtrAdd,
                "sub" => blaze_build::WitnessBuiltin::PtrSub,
                "offset" => blaze_build::WitnessBuiltin::PtrOffset,
                "read" => blaze_build::WitnessBuiltin::PtrRead,
                "write" => blaze_build::WitnessBuiltin::PtrWrite,
                "copy_to" | "copy_from" => return None,
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(builtin)
}

/// What this build of blaze runs today: the closing line of a refusal.
pub const RUNS_TODAY: &str = "this build of blaze runs a package with no dependencies and no standard library \
     (`#![no_core]`), in the subset its ladder covers (crates/blaze-cli/tests/ladder/README.md)";

/// Refusals as plain lines, `path:line:col: words` each (positions become lines only here, at
/// print), then [`RUNS_TODAY`]. The stand-in for the renderer's drawing.
pub fn plain(files: &[SourceFile<'_>], refusals: &[Refusal]) -> std::string::String {
    use core::fmt::Write;
    let mut text = std::string::String::new();
    for r in refusals {
        if let Some(sf) = r.file.and_then(|f| files.get(usize::try_from(f).ok()?)) {
            if let Some(before) = r.place.checked_add(r.start).and_then(|at| sf.text.get(..usize::try_from(at).ok()?)) {
                let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
                let col = before.len() - before.rfind('\n').map_or(0, |i| i + 1) + 1;
                let _ = write!(text, "{}:{line}:{col}: ", sf.path);
            } else {
                let _ = write!(text, "{}:invalid byte offset {}+{}: ", sf.path, r.place, r.start);
            }
        }
        let _ = writeln!(text, "{}", r.message);
    }
    let _ = write!(text, "{RUNS_TODAY}");
    text
}

/// How `main` is called, from its signature: `fn main()`, `extern "C" fn main() -> i32`, a C
/// `extern "C" fn main(argc: i32, argv: *const *const c_char) -> i32`, or bstd's hosted entry.
fn entry_shape<P: FrontEnd>(program: &P, main: usize) -> Result<Start, RunError> {
    let sig = program.sig(main).ok_or_else(|| missing_row(main))?;
    let row = program.function(main).ok_or_else(|| missing_row(main))?;
    let shape = |what| RunError::MainShape { main: row.named(), what };
    let node = |t: PTy| sig.types.get(t);
    let returns_i32 = matches!(node(sig.output), Some(PNode::Int(blaze_typeck::IntTy::I32)));
    // A Rust-edition root: `fn main() -> T` starts through `lang_start::<T>`, called by the C
    // entry shim (blaze-build start.rs); `T: Termination` is the check's. The Reference,
    // "Crates and source files": "it must take no arguments". `rust_start` is `Some` exactly
    // when front2's start rule (`front2::program::start_of`) answered `LangStart`: the rule
    // [`entry_start`] asks before anything is built, so `blaze run` never builds this here.
    if program.rust_start().is_some() {
        if !sig.inputs.is_empty() {
            return Err(shape("a Rust program's `main` takes no arguments (the Reference, \"Crates and source files\")"));
        }
        return Ok(Start::Plain(Entry::CMainShim));
    }
    if row.export == Some(HOSTED_START) {
        let one_pointer = matches!(sig.inputs, [p] if matches!(node(*p), Some(PNode::Ptr(Mutbl::Not, _))));
        return if row.abi == Abi::C && one_pointer && returns_i32 {
            Ok(Start::Hosted)
        } else {
            Err(shape("bstd's hosted entry is `extern \"C\" fn(*const HostTable) -> i32`"))
        };
    }
    // A C `main` of its command line (C17 5.1.2.2.1: `int main(int argc, char *argv[])`):
    // called with the run's argument vector (crate::argv), the one a hosted program's `args`
    // grant reads. `c_char` is `i8` on arm64 macOS and `u8` on arm64 Linux (core::ffi's alias
    // resolves to the integer), so both are taken; either mutability at each level (`char **`
    // is `*mut *mut c_char`; the call passes the same address). Any other list is refused by
    // name: no start passes it.
    match sig.inputs {
        [] => {}
        [argc, argv] => {
            let is_argc = matches!(node(*argc), Some(PNode::Int(blaze_typeck::IntTy::I32)));
            let is_argv = matches!(node(*argv), Some(PNode::Ptr(_, inner))
                if matches!(node(*inner), Some(PNode::Ptr(_, ch))
                    if matches!(node(*ch), Some(PNode::Int(blaze_typeck::IntTy::I8) | PNode::Uint(blaze_typeck::UintTy::U8)))));
            return match (is_argc && is_argv, row.abi, returns_i32) {
                (false, _, _) => Err(shape("its two parameters are not `(argc: i32, argv: *const *const c_char)`")),
                (true, Abi::C, true) => Ok(Start::Main),
                (true, Abi::C, false) => Err(shape("it takes `argc` and `argv` and does not return `i32`, as a C `main` does")),
                (true, Abi::Rust | Abi::RustCall | Abi::SysV64 | Abi::Win64 | Abi::Aapcs | Abi::RustCold, _) => {
                    Err(shape("it takes `argc` and `argv` but is not `extern \"C\"`; write `extern \"C\"` and `#![no_main]`"))
                }
            };
        }
        [_] | [_, _, _, ..] => return Err(shape("its parameters are neither none nor `(argc: i32, argv: *const *const c_char)`")),
    }
    match node(sig.output) {
        Some(PNode::Tuple(list)) if list.len == 0 => Ok(Start::Plain(Entry::Unit)),
        Some(PNode::Int(blaze_typeck::IntTy::I32)) if row.abi == Abi::C => Ok(Start::Plain(Entry::I32)),
        Some(PNode::Int(blaze_typeck::IntTy::I32)) => {
            Err(shape("it returns `i32` with the Rust ABI; write `extern \"C\"` and `#![no_main]`"))
        }
        Some(_) | None => Err(shape("it returns neither `()` nor `i32`")),
    }
}

/// How the program starts: a plain entry, or bstd's hosted entry, given the host's table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Start {
    Plain(Entry),
    Hosted,
    /// A C `main(argc, argv)`: called with the run's argument vector ([`Given::args`]).
    Main,
}

/// A program built and ready to place: each reached instance's code, the entry's first.
pub struct Built {
    bodies: Vec<Body, Global>,
    /// Every vtable a body names, once each (`Body::vtables` index it).
    vtables: Vec<VtableImage, Global>,
    start: Start,
    start_fn: Named,
    /// Every static's first bytes, the thread-locals' templates and descriptor among them.
    image: Option<StaticImage<Global>>,
    /// With thread-locals: the getter's slot.
    getter: Option<u32>,
    /// With thread-locals: the ender's slot (the key's destructor, crate::tls_index).
    ender: Option<u32>,
    /// By stub number: why the instance in that stub's slot was not built (crate::stub).
    /// Empty unless the build stubbed its refusals ([`build_stubbed`]).
    refused: Vec<RunError, Global>,
    /// The instances the entry reaches, built or not: the slots before the getter's.
    reached: u32,
    /// Each fn instance a static points at, sorted by key, and its slot ([`static_fn_slots`]):
    /// placement writes the slot's thunk into the static's word.
    static_fns: GlobalSlots<(InstanceKey, place::StaticFnPlace)>,
    /// Each vtable a static points at, sorted by key, and its table index in `vtables`:
    /// placement writes the table's address into the static's word.
    static_vtables: GlobalSlots<(VtableKey, u32)>,
    /// Each slot's function path, by slot: what a trap's line names (crate::trap).
    paths: Vec<Box<str, Global>, Global>,
}

// Global slot tables can outlive the build allocator and cross threads.
type GlobalSlots<T> = LinearGuard<CapVec<T>, fn(CapVec<T>)>;

fn global_slots<T>() -> GlobalSlots<T> {
    fn free<T>(#[blaze::consumes] slots: CapVec<T>) {
        with alloc = Alloc::global() { slots.free() };
    }

    LinearGuard::new(CapVec::new(), free::<T> as fn(CapVec<T>))
}

impl Built {
    /// Why each stubbed instance was not built, by stub number: empty unless the build stubbed
    /// its refusals ([`build_stubbed`]). What a run that calls one stops with; read without
    /// running by examples/hello_stops.rs, which lists them all.
    pub fn refused(&self) -> &[RunError] {
        &self.refused
    }

    /// The instances the entry reaches, built or stubbed.
    pub fn reached(&self) -> u32 {
        self.reached
    }

    /// Slot `slot`'s code as placement binds it: its record id (place.rs `place`) and its bytes,
    /// source position fields zero; `None` for a slot past the bodies.
    pub fn code_record(&self, slot: usize) -> Option<(blaze_launch::wire::RecordId, &[u8])> {
        let body = self.bodies.get(slot)?;
        Some((place::record_id(&body.code), &body.code.bytes))
    }
}

/// Native layouts follow the emission target, including cross-target record builds.
fn native_target(isa: Isa) -> blaze_build::layout::TargetLayout {
    use blaze_build::layout::{PtrBytes, TargetLayout};
    use blaze_emit::Arch;
    let width = match isa.arch {
        Arch::Arm64 | Arch::X86_64 | Arch::Nvptx64 | Arch::Amdgpu => PtrBytes::B8,
    };
    TargetLayout::new(width)
}

fn native_layouts(isa: Isa, alloc: Alloc<'_>) -> Layouts<Alloc<'_>> {
    Layouts::with_target_layout_in(native_target(isa), alloc)
}

/// The machine the code is emitted for. Every Apple M-series core implements FEAT_LSE
/// (Armv8.1); the code runs in this process, so its system is this one's.
fn isa() -> Isa {
    let arch = match blaze_sys::host::ARCH {
        blaze_sys::host::HostArch::X86_64 => blaze_emit::Arch::X86_64,
        blaze_sys::host::HostArch::Aarch64 | blaze_sys::host::HostArch::Other => blaze_emit::Arch::Arm64,
    };
    let os = match blaze_sys::host::OS {
        blaze_sys::host::HostOs::MacOs => Os::MacOs,
        blaze_sys::host::HostOs::Windows => Os::Windows,
        blaze_sys::host::HostOs::Linux | blaze_sys::host::HostOs::Other => Os::Linux,
    };
    Isa { arch, lse: arch == blaze_emit::Arch::Arm64 && os != Os::Windows, os }
}

#[cfg(all(test, target_os = "windows", target_arch = "aarch64"))]
#[test]
fn host_isa_matches_windows_arm64_toolchain() {
    let host = isa();
    assert_eq!(crate::code_records::triple(host), blaze_sys::host::TRIPLE);
    assert!(!host.lse);
}

/// The thread-locals' descriptor static: not an item of the program, so a key of its own,
/// fixed, in the image beside the program's statics. Each thread-local's template has a key
/// derived from its own (crate::tls_index).
const TLS_DESC: ItemKey = ItemKey(u128::from_be_bytes(*b"blaze-ladder dsc"));

/// The program's statics as one image, and the run's numbering of its thread-locals: each
/// plain static's evaluated record, each thread-local's template and the descriptor
/// (THREADS.md D2). This whole-program run numbers every thread-local in item-key order here,
/// before any body is emitted, so each index a body names has its row in the image.
fn static_image<P: FrontEnd>(
    program: &P,
    values: &[(ItemKey, DataRecord<Global>)],
    refused: Option<&mut Vec<(Box<str>, Box<str>), Global>>,
) -> Result<(Option<StaticImage<Global>>, Option<TlsVars>), RunError> {
    let alloc = Alloc::global();
    let mut keys = guard(CapVec::new(), alloc);
    // `eval_consts`'s records (a front's tabled statics; front2 tables none) and the front end's own
    // (front2's, `static_records`): never both for one front.
    with alloc = alloc {
        for (key, _) in values.iter().chain(program.static_records()) {
            if program.static_item(*key).is_some_and(|s| s.thread_local) {
                keys.0.push(*key);
            }
        }
    }
    // A key with two records stays twice in neither list: `image_parts` refuses it by name.
    keys.0.sort_unstable();
    dedup_sorted(&mut keys.0);
    let mut vars = TlsVars::new();
    for &key in keys.0.iter() {
        vars.index_of(key)?;
    }
    let parts = match vars.is_empty() {
        true => None,
        false => Some(vars.image_parts(program, values)?),
    };
    let mut plain = Vec::new_in(Global);
    for (key, record) in values.iter().chain(program.static_records()) {
        if program.static_item(*key).is_some_and(|s| !s.thread_local) {
            plain.push((*key, record));
        }
    }
    if let Some((desc, templates)) = &parts {
        for (key, record) in templates.iter() {
            plain.push((*key, record));
        }
        plain.push((TLS_DESC, desc));
    }
    // A survey places what it can: a record relocating to a static the program does not place
    // (one the survey left out, or one with no evaluated value) is filed by its static and
    // dropped, in rounds (dropping one can leave another's relocation dangling; each round
    // drops one at least, so `plain.len()` rounds bound it). A run keeps every record and
    // `StaticImage::new` refuses the first such relocation by name.
    if let Some(out) = refused {
        let shown = |k: ItemKey| program.item_named(k).unwrap_or_else(|| format!("{:#x}", k.0).into_boxed_str());
        for _ in 0..=plain.len() {
            let mut placed = with alloc = alloc {
                let mut placed = guard(CapVec::with_capacity(plain.len()), alloc);
                placed.0.extend_from_iter(plain.iter().map(|p| p.0));
                placed
            };
            placed.0.sort_unstable();
            let before = plain.len();
            plain.retain(|(key, record)| {
                let dangling = record.allocs.iter().flat_map(|a| a.relocs.iter()).find_map(|r| match r.target {
                    DataTarget::Static(t) if placed.0.binary_search(&t).is_err() => Some(t),
                    DataTarget::Static(_) | DataTarget::Local(_) | DataTarget::Fn(_) | DataTarget::Vtable(_) => None,
                });
                match dangling {
                    Some(t) => {
                        out.push((shown(*key), format!("static: a relocation to static `{}`, which the program does not place", shown(t)).into_boxed_str()));
                        false
                    }
                    None => true,
                }
            });
            if plain.len() == before {
                break;
            }
        }
    }
    if plain.is_empty() {
        return Ok((None, None));
    }
    // The image copies each record's bytes.
    let image = StaticImage::new(&plain, Global).map_err(|error| RunError::Statics { error })?;
    drop(plain);
    Ok((Some(image), (!vars.is_empty()).then_some(vars)))
}

/// What the front end needs: the package as the names library takes it, and the profile's
/// overflow setting the build takes.
#[derive(Clone, Copy, Debug)]
pub struct NewFront<'a> {
    /// The package's name: its crate's name.
    pub package: &'a str,
    /// Its `Cargo.toml`'s edition, as written (`2024`, `blaze-2026.11`).
    pub edition: &'a str,
    /// The toolchain's shelf; `None` resolves over no toolchain crate (a `#![no_core]` program).
    pub shelf: Option<&'a str>,
    /// The profile's `overflow-checks` (decision D101): `run` and `test` build with the `dev`
    /// profile's (on unless the manifest's `[profile.dev]` says otherwise), `export` with
    /// `release`'s (off unless `[profile.release]` says otherwise).
    pub overflow: OverflowChecks,
}

/// A single hosted entry call borrows both the wire table and its callback state.
#[derive(Debug)]
pub struct HostTable<'a> {
    raw: NonNull<c_void>,
    _borrow: core::marker::PhantomData<&'a ()>,
}

impl<'a> HostTable<'a> {
    /// Erase the host types at the wire ABI boundary.
    ///
    /// # Safety
    /// `table` must be a compatible bstd `wire::HostTable` for `owner`. Its callbacks,
    /// state and exchange buffer must remain valid at stable addresses for 'a.
    /// Reserve the exchange buffer for this run and ensure all guest access ends
    /// before the entry returns, including on traps and on other threads.
    pub unsafe fn new<T, H>(table: &'a T, _owner: &'a H) -> Self {
        Self { raw: NonNull::from(table).cast(), _borrow: core::marker::PhantomData }
    }
}

/// Runs the program of `files` (crate root `root`, package `new`) in this process: its status.
/// `host` is the host's table (bstd's `wire::HostTable`, built by bstd's `Hosting`): a program
/// that starts at bstd's hosted entry is called with it, and refused without one; any other
/// program does not read it.
/// `alloc` holds what the run keeps past the program (a trap's names): the caller's.
pub fn run(files: &[SourceFile<'_>], root: &str, host: Option<HostTable<'_>>, new: NewFront<'_>, alloc: blaze_own::SharedAlloc<'static>) -> Result<u8, RunError> {
    let built = build_new(files, root, new, alloc.local())?;
    run_built(built, host, alloc)
}

/// The last stage of [`run`]: `built` placed in this process and its entry called; the
/// program's status.
pub fn run_built(built: Built, host: Option<HostTable<'_>>, alloc: blaze_own::SharedAlloc<'static>) -> Result<u8, RunError> {
    ran_built(built, host, alloc).map(|ran| ran.status)
}

/// [`run_built`], with the count of instances not built; a called stub is
/// [`RunError::NotBuilt`] with that instance's refusal. A trap's names are kept in `alloc`, the
/// caller's (D102: no allocator is fetched here).
pub fn ran_built(built: Built, host: Option<HostTable<'_>>, alloc: blaze_own::SharedAlloc<'static>) -> Result<Ran, RunError> {
    ran_built_given(built, Given { host, args: None }, alloc)
}

/// What a run gives the program to start with (run.md, "What a program is given"): the host's
/// table, for bstd's hosted entry, and the command line's C form, for a C `main(argc, argv)`.
/// Both come from one command line: the caller makes its `Argv` (crate::argv) once, hands the
/// host `Argv::strings` and this `Argv::c`. An entry that needs one that is `None` is refused
/// by name ([`RunError::NoHost`], [`RunError::NoArgs`]).
#[derive(Debug)]
pub struct Given<'a> {
    /// bstd's `wire::HostTable`, alive until the run returns (the caller holds its `Hosting`).
    pub host: Option<HostTable<'a>>,
    /// Keeps the program's argument storage borrowed through the entry call.
    pub args: Option<crate::argv::CArgsGuard<'a>>,
}

/// [`ran_built`], given the host's table and the command line ([`Given`]).
pub fn ran_built_given(mut built: Built, given: Given<'_>, alloc: blaze_own::SharedAlloc<'static>) -> Result<Ran, RunError> {
    let entry = match (built.start, given.host.as_ref(), given.args.as_deref().copied()) {
        // L1b: a Rust-edition program never runs inside blaze's process (its `process::exit`
        // would end blaze, and its argv would be blaze's own): run.md piece 6. `blaze run`
        // decides that before building ([`entry_start`]) and never hands one here; a caller
        // that does is refused by name, never placed.
        (Start::Plain(Entry::CMainShim), _, _) => return Err(RunError::OwnProcess { start: built.start_fn }),
        (Start::Plain(entry), _, _) => entry,
        (Start::Hosted, Some(table), _) => Entry::Hosted(table.raw),
        (Start::Hosted, None, _) => return Err(RunError::NoHost { start: built.start_fn }),
        (Start::Main, _, Some(args)) => Entry::Main(args),
        (Start::Main, _, None) => return Err(RunError::NoArgs { start: built.start_fn }),
    };
    let image = match &built.image {
        Some(image) => Some((image, place::load_statics(image).map_err(RunError::Place)?)),
        None => None,
    };
    let tls = match (built.getter, image) {
        (Some(getter), Some((image, base))) if built.ender.is_some() => {
            let at = image.static_at(TLS_DESC).ok_or(RunError::Place(PlaceError::NoDescriptor))?;
            let end = usize::try_from(at).map_err(|_| RunError::Place(PlaceError::NoDescriptor))?.checked_add(tls::index::DESC_BYTES).ok_or(RunError::Place(PlaceError::NoDescriptor))?;
            if end > image.bytes.len() {
                return Err(RunError::Place(PlaceError::NoDescriptor));
            }
            // The key goes into the descriptor after `place` wrote the image (below).
            let desc = base.checked_add(u64::from(at)).ok_or(RunError::Place(PlaceError::NoDescriptor))?;
            Some(place::Tls { desc, getter })
        }
        (Some(_), Some(_)) | (None, _) | (Some(_), None) => None,
    };
    // Each stub's refusal in words, for the one stop that cannot come back here (a stub called
    // on a thread the program started: stub.rs `stopped`).
    let said: Box<[Box<str>]> = built.refused.iter().map(|refusal| format!("{refusal}").into_boxed_str()).collect();
    // A raise's stub (D91) is no function left unbuilt: not counted.
    let raises = built.refused.iter().filter(|refusal| matches!(refusal, RunError::UnwindRaised { .. })).count();
    let not_built = u32::try_from(built.refused.len() - raises).map_err(|_| RunError::TooManyInstances)?;
    // SAFETY: load_statics above allocated this exact image for this call alone.
    // Built's private fields pair the host emitter's bodies with their placement tables.
    let placed = unsafe {
        place::place(&built.bodies, &built.vtables, image, &built.static_fns, &built.static_vtables, tls, said)
    }.map_err(RunError::Place)?;
    if let (Some(tls), Some(ender)) = (tls, built.ender) {
        let ender = placed.thunk(ender).ok_or(RunError::Place(PlaceError::NoEnder))?;
        // SAFETY: TlsVars::parts_of emits an 8-aligned descriptor, bounded above
        // and initialized by placement in process-lifetime storage. No program
        // thread runs yet. emit_tls_helpers built this C thread-table destructor
        // and the launcher keeps its thunk and code mapped through thread exit.
        unsafe { tls_index::create_key(tls.desc, ender) }.map_err(RunError::Place)?;
    }
    // SAFETY: the entry was reached first (slot 0), and Built records its
    // calling convention. This is the placement's only call. Hosted and main
    // entries rely on Given's backing storage staying live through the call.
    match unsafe { placed.call(0, entry) }.map_err(RunError::Place)? {
        place::Ended::Status(status) => Ok(Ran { status, not_built, reached: built.reached }),
        // D91: the program raised a panic to unwind; stopped there, by its own error.
        place::Ended::Stub(stub) => {
            let slot = usize::try_from(stub).map_err(|_| RunError::Place(PlaceError::NoEntry { slot: 0 }))?;
            let Some(refusal) = built.refused.get(slot) else {
                return Err(RunError::Place(PlaceError::NoEntry { slot: 0 }));
            };
            if matches!(refusal, RunError::UnwindRaised { .. }) {
                return Err(built.refused.swap_remove(slot));
            }
            Err(RunError::NotBuilt { refusal: Box::new(built.refused.swap_remove(slot)), not_built, reached: built.reached })
        }
        // A trap in the placed code: the program's own failure, by name (crate::trap).
        place::Ended::Trap { code, slot, offset, callers } => Err(RunError::Trapped {
            trap: crate::trap::Trap::new(code, slot, offset, &callers, &built.paths, alloc),
        }),
    }
}

fn infer_frame() -> Result<blaze_mem::Frame, RunError> {
    blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).map_err(|e| RunError::Names { shown: std::format!("the command's frame: {e}").into_boxed_str() })
}

/// Every stage of [`run`] before placing: the program's names resolved by the names library
/// over the toolchain `new` names, then front2's answers to the back half ([`build_with`]):
/// read, check, build and emit.
pub fn build_new(files: &[SourceFile<'_>], root: &str, new: NewFront<'_>, alloc: Alloc<'static>) -> Result<Built, RunError> {
    // The in-process path (D91): the program's inputs say Unwind, Rust's default, so std binds
    // panic_unwind and a raise stops at D91's `UnwindRaised`; the code is built Abort.
    let panic = blaze_build::Panic::Unwind;
    let tc = crate::library_set::toolchain_for(files, root, new, panic, alloc)?;
    let texts = ProgramTexts::new(files, root, new, &tc, panic)?;
    let user = texts.user();
    let names_frame = infer_frame()?;
    let names_erased = blaze_own::Erased::new(&names_frame);
    let inputs = Inputs::new(&user, &tc).map_err(RunError::Crates)?;
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, names_erased.bump()).map_err(|e| RunError::Names { shown: std::format!("{e}").into_boxed_str() })?;
    build_over(&names, files, &texts, alloc)
}

/// [`build_new`] from the program's names on: front2's answers to the back half over `names`
/// (the program's crate at index 0, resolved from `texts`). For a caller that resolved the
/// names itself (examples/front2_rungs.rs: the toolchain library once, `crates::library`).
pub fn build_over(names: &blaze_scope::resolve::Names<'_>, files: &[SourceFile<'_>], texts: &ProgramTexts, alloc: Alloc<'static>) -> Result<Built, RunError> {
    let frame = infer_frame()?;
    let mut program = Front2Program::new(names, &frame, files, alloc).map_err(RunError::Front2)?;
    build_with(&mut program, texts.overflow, alloc)
}

/// `blaze run`'s first question of the program of `files` (crate root `root`, package `new`,
/// built with the profile's `panic`): WHICH START it has, as the launcher's form
/// ([`special::EntryForm`]), from the cheapest facts that decide it, before any body is
/// lowered, checked or built. Every program runs in the launcher's child (run.md, "Every
/// program runs in the child"); the form says how the child starts its entry.
///
/// One rule, [`crate::front2::program::start_of`] (through [`entry_start_of`]), so the run and
/// the build cannot disagree:
/// - the package's edition alone, first: a blaze edition's `std` is bstd, which links no
///   `#[lang = "start"]` (start.rs `may_link_lang_start`), and its root's `fn main` is always
///   expanded by `bstd::main` into the exported hosted entry (D104), so its form is
///   [`special::EntryForm::Hosted`] with no file read and no name resolved (a root that exports
///   none is refused by the walk's roots, `Front2Refusal::NoHostedStart`, never started);
/// - otherwise the program's names, resolved as the run resolves them, and [`entry_start_of`]
///   over them: crate 0's items (its exports), its root's attributes, the linked crates' lang
///   rows, and for a Rust start `main`'s head (its return type is `lang_start`'s `T`).
///
/// `alloc` is the caller's, handed down from its entry: the names live in it for the call.
pub fn entry_start(files: &[SourceFile<'_>], root: &str, new: NewFront<'_>, panic: Panic, alloc: Alloc<'static>) -> Result<special::EntryForm, RunError> {
    let edition = edition::PackageEdition::of_manifest(new.edition).map_err(|_| RunError::Edition { written: new.edition.into() })?;
    if !crate::front2::start::may_link_lang_start(crate::crates::program_implicit(edition).std) {
        return Ok(special::EntryForm::Hosted);
    }
    let tc = crate::library_set::toolchain_for(files, root, new, panic, alloc)?;
    let texts = ProgramTexts::new(files, root, new, &tc, panic)?;
    let user = texts.user();
    let frame = infer_frame()?;
    let erased = blaze_own::Erased::new(&frame);
    let inputs = Inputs::new(&user, &tc).map_err(RunError::Crates)?;
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, erased.bump()).map_err(|e| RunError::Names { shown: std::format!("{e}").into_boxed_str() })?;
    Ok(entry_start_of(&names, &frame, alloc, alloc)?.form)
}

/// The run's roots over any names source (run/special.rs [`special::roots`]): `blaze run`'s
/// parent asks it over the names RECORDS with nothing solved (D124), [`entry_start`] over the
/// solved names. `frame` and `tables` hold the head store `main`'s head is lowered in (for a
/// Rust start); `alloc` holds the roots.
pub fn entry_start_of<'n, 'a, S: crate::front2::source::NamesSource<'n>>(names: S, frame: &'n blaze_mem::Frame, tables: Alloc<'static>, alloc: Alloc<'a>) -> Result<special::Roots<'a>, RunError> {
    special::roots(names, frame, tables, alloc).map_err(RunError::Roots)
}

/// [`build_over`] for a run that starts although some reached function cannot be built: a
/// function not yet compiled is a stub (docs/plan/design/bottom.md, section 11), and the
/// first call of a stub whose function blaze cannot build stops the program AT THAT CALL with
/// an error naming the function and the refusal (crate::stub; [`RunError::NotBuilt`]).
///
/// This is not a fallback (rule 3): no other route is taken and nothing is skipped quietly. A
/// function that is never called was never owed its code; one that is called and has none
/// stops the program by name; and the run's answer carries how many reached functions are not
/// built ([`Ran::not_built`] of [`Ran::reached`]), which the command prints.
///
/// The program is still refused BEFORE it starts when the finding is its own: its entry did
/// not check (the strict front end names why), or a function or item of its own crate was left
/// out ([`Front2Program::own_left_out`]). Only a library's function blaze cannot check or
/// build is left behind a stub.
pub fn build_stubbed(names: &blaze_scope::resolve::Names<'_>, files: &[SourceFile<'_>], texts: &ProgramTexts, alloc: Alloc<'static>) -> Result<Built, RunError> {
    let frame = infer_frame()?;
    // The survey front leaves a fn it refuses out of the program (each caller's build then
    // names it: [`RunError::LeftOut`]); its list of them is the seam's `left_out`, read there.
    let mut left_out = Vec::new_in(Global);
    let mut program = Front2Program::survey(names, &frame, files, &mut left_out, alloc).map_err(RunError::Front2)?;
    if program.entry().is_none() {
        // The entry did not check or could not be tabled: the strict front end stops at
        // exactly that, and its refusal is the answer.
        return Err(match Front2Program::new(names, &frame, files, alloc) {
            Err(refusal) => RunError::Front2(refusal),
            Ok(_) => RunError::NoMain,
        });
    }
    if let Some((item, why)) = program.own_left_out() {
        return Err(RunError::Front2(Front2Refusal::OwnLeftOut { item, why }));
    }
    // Placed in this process as literal-word code (place.rs), which carries no landing pads:
    // built Abort, with D91's stop at a raise, until run.md piece 13 deletes this path.
    let plan = BuildPlan { entry: BuildEntry::Program, stub_refusals: true, overflow: texts.overflow, ub: IN_PROCESS_UB, panic: blaze_build::Panic::Abort };
    let built = build_from(&mut program, None, None, plan, alloc)?;
    built.ok_or(RunError::NoMain)
}

/// The back half over any front end (crate::seam): its bodies checked, consts and statics
/// evaluated, instances built from the entry forward, emitted, with the profile's `overflow`.
/// `alloc` is the caller's: the build's tables and scratch live in it.
pub fn build_with<P: FrontEnd>(program: &mut P, overflow: OverflowChecks, alloc: Alloc<'static>) -> Result<Built, RunError> {
    // Only a survey goes on with no entry: a run's `None` is no `main`. Placed in this process
    // (place.rs): built Abort with D91's stop, until run.md piece 13 deletes this path.
    let plan = BuildPlan { entry: BuildEntry::Program, stub_refusals: false, overflow, ub: IN_PROCESS_UB, panic: blaze_build::Panic::Abort };
    build_from(program, None, None, plan, alloc)?.ok_or(RunError::NoMain)
}

/// Instantiate a checked, constant-free generic leaf with nominal types published
/// by the comptime resolver. The caller supplies the ground substitution explicitly
/// until front2 can resolve these type applications in source.
#[cfg(feature = "testing")]
pub fn build_nominal_instance(
    program: &mut Front2Program<'_>,
    row: usize,
    subst: &mut Subst<'_, '_>,
    types: &blaze_build::comptime_type::ComptimeTypes<'_>,
    alloc: Alloc<'static>,
) -> Result<blaze_build::Built<Alloc<'static>>, RunError> {
    let mut checked = program.check_all()?;
    let result = (|| {
        let done = checked.get(row).and_then(Option::as_ref).ok_or_else(|| missing_row(row))?;
        let exec = published_exec(program, row, done)?;
        let signature = program.sig(row).ok_or_else(|| missing_row(row))?;
        let langs = BackLangs::of(program)?;
        let bodies = Bodies {
            target: native_target(isa()),
            checked: &checked,
            closures: ClosureTable::of(program, &checked, alloc)?,
            coroutines: crate::front2::coroutines::Coroutines::of(program, &checked, alloc),
            const_at: crate::front2::const_at::ConstTable::new_in(alloc),
            overflow: OverflowChecks::Off,
            ub: IN_PROCESS_UB,
            panic: Panic::Abort,
            alloc,
        };
        let front = FrontAdts(&*program, row, &[], &langs, &bodies);
        let facts = blaze_build::comptime_type::ComptimeAdts::new(&front, types);
        blaze_build::build(&exec.body(), exec.checked(), &signature, subst, &facts, alloc)
            .map_err(|error| map_step_build_error(program, row, error))
    })();
    program.restore_checked(&mut checked);
    result
}

/// Builds one test row of a whole-program suite ([`crate::front2::program::suite::SuiteEntry`]):
/// either the test fn directly (`Direct`, `Entry::Unit`) or its test report shim (`Report`,
/// `Entry::I32`, calling `test()` then `<R as Termination>::report`, returning the `ExitCode` byte).
pub fn build_suite_entry<P: FrontEnd>(program: &mut P, entry: crate::front2::program::suite::SuiteEntry, overflow: OverflowChecks, alloc: Alloc<'static>) -> Result<Built, RunError> {
    let mode = match entry {
        crate::front2::program::suite::SuiteEntry::Direct { row } => BuildEntry::Direct(row),
        crate::front2::program::suite::SuiteEntry::Report { test, .. } => BuildEntry::TestReport(test),
    };
    let plan = BuildPlan { entry: mode, stub_refusals: true, overflow, ub: IN_PROCESS_UB, panic: blaze_build::Panic::Abort };
    build_from(program, None, None, plan, alloc)?.ok_or(RunError::NoMain)
}

/// What `ub_checks()` is on the in-process paths ([`build_with`], [`build_survey`], the
/// strict front's build), which make no records and keep no key: off, as the record path's
/// baseline settings (code_records.rs `Settings::baseline`: no debug assertions), until run.md
/// piece 13 deletes these paths.
const IN_PROCESS_UB: blaze_build::UbChecks = blaze_build::UbChecks::Off;

/// The run path's code records (code_records.rs; run.md pieces 3 and 7): every instance the
/// entry reaches, each as one entry in `records.store` under its full key, computed before the
/// work. An instance whose key the store holds is not built: its entry's declared instances are
/// what the walk goes on to. A made instance's record names every target by symbol or C name;
/// nothing is placed or run. `records.met` lists each instance met, in the walk's order, then
/// the thread-local getter when the program has thread-locals: one function a program, made as
/// its own record (`RecordRun::getter`) since no caller declares it. The program's vtables and
/// statics are data, not records here: placed by the launcher's piece.
/// The walk's overflow setting and panic strategy are the ones the records are keyed by
/// (`records.builder`): the key is where the record path's strategy lives.
pub fn build_records<P: FrontEnd>(program: &mut P, records: &mut crate::code_records::RecordRun<'_>, alloc: Alloc<'static>) -> Result<(), RunError> {
    let overflow = records.builder.settings.overflow_checks;
    let panic = crate::panic_strategy::of_strategy(records.builder.settings.panic);
    let ub = blaze_build::UbChecks::of_debug_assertions(records.builder.settings.debug_assertions);
    let plan = BuildPlan { entry: BuildEntry::Program, stub_refusals: false, overflow, ub, panic };
    build_from(program, None, Some(records), plan, alloc)?;
    Ok(())
}

/// [`build_records`] over the new front end, the program read as [`build_new`] reads it: the
/// run path of `blaze run` on front2 (run.md piece 3).
pub fn build_records_new(files: &[SourceFile<'_>], root: &str, new: NewFront<'_>, records: &mut crate::code_records::RecordRun<'_>, alloc: Alloc<'static>) -> Result<(), RunError> {
    build_records_for_unit(files, root, new, records, None, |_, _| {}, alloc)
}

/// Build records under the workspace unit that owns the live program's symbols.
/// Standalone programs use the package-derived key supplied by [`Inputs::crates`].
/// For a workspace unit, report definition files of its monomorphic free functions.
pub fn build_records_for_unit(
    files: &[SourceFile<'_>],
    root: &str,
    new: NewFront<'_>,
    records: &mut crate::code_records::RecordRun<'_>,
    unit: Option<blaze_id::CrateItemKey>,
    mut source: impl FnMut([u8; 32], Result<&str, blaze_build::SiteGap>),
    alloc: Alloc<'static>,
) -> Result<(), RunError> {
    let key = records.builder.settings.overflow_checks;
    if new.overflow != key {
        return Err(RunError::OverflowDisagrees { walk: new.overflow, key });
    }
    // The record path: the program's inputs are made from the key's strategy, so the code and
    // the key it is filed under cannot disagree (rule 21) and nothing compares two copies.
    let panic = crate::panic_strategy::of_strategy(records.builder.settings.panic);
    let tc = crate::library_set::toolchain_for(files, root, new, panic, alloc)?;
    let texts = ProgramTexts::new(files, root, new, &tc, panic)?;
    let user = texts.user();
    let frame = infer_frame()?;
    let erased = blaze_own::Erased::new(&frame);
    let inputs = Inputs::new(&user, &tc).map_err(RunError::Crates)?;
    let mut crates = inputs.crates();
    if let Some(key) = unit {
        crates.first_mut().ok_or_else(|| RunError::Names { shown: "missing root crate for the unit key".into() })?.key = key;
    }
    let names = inputs.resolve(&crates, erased.bump()).map_err(|e| RunError::Names { shown: std::format!("{e}").into_boxed_str() })?;
    let mut program = Front2Program::new(&names, &frame, files, alloc).map_err(RunError::Front2)?;
    build_records(&mut program, records, alloc)?;
    if unit.is_some() {
        for i in 0..program.fn_count() {
            let function = program.function(i).ok_or_else(|| missing_row(i))?;
            if function.kind != FnKind::Free || function.body.is_none() || is_generic_fn(&program, i)? {
                continue;
            }
            // The checker key of a free function is its library key's first 16 bytes.
            // Only crate zero is the edited unit. Shelf crates can share its file names.
            let item = names.key_beginning(function.key.0.to_be_bytes());
            if item.and_then(|key| names.crate_of(key)) != Some(0) {
                continue;
            }
            let symbol = crate::symbols::fn_symbol(function.key, List::EMPTY, PTys::EMPTY, alloc)
                .map_err(|why| RunError::CodeRecord {
                    function: function.named(),
                    error: crate::code_records::CodeRecordError::Symbol(why),
                })?;
            source(symbol.0, program.def_site(function.key).map(|site| site.file));
        }
    }
    Ok(())
}

/// What [`build_survey`] tried: instances built clean, instances tried, and the generic fns no
/// built body called at a ground instance (never built: "no instance"), by name.
pub struct SurveyCounts {
    pub built: usize,
    pub tried: usize,
    pub no_instance: Vec<Box<str>, Global>,
}

/// What the back half builds of a program, never run: EVERY clean fn, not only what the entry
/// reaches: the entry, then each non-generic fn with a checked body as an instance of its own
/// (in key order), then each generic fn at every ground instance a built body calls it at. Each
/// is built as the run builds it, but a refusal (the builder's, a callee's resolution or
/// absence, the emitter's) is filed in `refused` (the fn, the refusal's typed name) and the
/// walk goes on, so one refusal hides nothing behind it but the callees of the refused fn.
pub fn build_survey<P: FrontEnd>(program: &mut P, refused: &mut Vec<(Box<str>, Box<str>), Global>, overflow: OverflowChecks, alloc: Alloc<'static>) -> Result<SurveyCounts, RunError> {
    let mut counts = SurveyCounts { built: 0, tried: 0, no_instance: Vec::new_in(Global) };
    // As the in-process run builds (D91): Abort, until run.md piece 13.
    let plan = BuildPlan { entry: BuildEntry::Program, stub_refusals: false, overflow, ub: IN_PROCESS_UB, panic: blaze_build::Panic::Abort };
    build_from(program, Some((refused, &mut counts)), None, plan, alloc)?;
    Ok(counts)
}

/// In a survey, `e` filed by its fn and typed name (a callee's prefixed `callee:`, the
/// emitter's `emit:`) and the walk goes on; in the stub build, `e` kept as its slot's refusal
/// ([`Stubs::keep`]) and the walk goes on; in a strict run, `e` stops it.
fn filed(sink: &mut Sink<'_>, e: RunError) -> Result<(), RunError> {
    if sink.stub_refusals {
        if let Some(stubs) = sink.stubs.as_mut() {
            if !stubbed(&e) {
                return Err(e);
            }
            stubs.keep(e);
            return Ok(());
        }
    }
    let Some(out) = sink.survey.as_deref_mut() else { return Err(e) };
    let (function, class) = match &e {
        // The builder's refusal with its own words (a `Malformed`'s `what`), cut to one line.
        RunError::Build { function, error, .. } => {
            let said = format!("{}: {error}", class_of(&format!("{error:?}")));
            (function, Box::from(said.char_indices().nth(200).and_then(|(i, _)| said.get(..i)).unwrap_or(&said)))
        }
        // By the variant and the item's name, so each refused item is one class.
        RunError::ItemRefused { function, error, item, path } => {
            let shown = path.as_deref().map_or_else(|| format!("{:#x}", item.0), |p| format!("`{p}`"));
            (function, format!("{}: {shown}", class_of(&format!("{error:?}"))).into_boxed_str())
        }
        RunError::NoAdt { function, adt, path } => {
            let shown = path.as_deref().map_or_else(|| format!("{:#x}", adt.0), |p| format!("`{p}`"));
            (function, format!("NoAdt: no row for the ADT {shown}").into_boxed_str())
        }
        RunError::Emit { function, error } => (function, crate::emit_class::emit_class(&error)),
        // A soft-float routine not bound is the emitter's (legalize's) refusal: filed at the
        // tier with the routine and why (builtins_shim.rs `BuiltinsRefused`).
        RunError::CodeRecord { function, error: crate::code_records::CodeRecordError::Routine(refused) } => (function, format!("emit: {refused}").into_boxed_str()),
        RunError::CodeRecord { function, error } => (function, format!("code record: {}", class_chain(&format!("{error:?}"), 2)).into_boxed_str()),
        // By the callee's key, so each fn the walk never reached is its own class.
        RunError::Callee { function, callee, path, gap, .. } => {
            let shown = path.as_deref().map_or_else(|| format!("{:#x}", callee.0), |p| format!("`{p}` ({:#x})", callee.0));
            (function, format!("callee {shown}: {gap}").into_boxed_str())
        }
        RunError::Projection { function, why } => (function, format!("Projection: {why}").into_boxed_str()),
        // Grouped by the item and its cause, so each left-out item is one class.
        RunError::LeftOut { function, item, path, why } => {
            let shown = path.as_deref().map_or_else(|| format!("{:#x}", item.0), |p| format!("`{p}`"));
            let said = format!("left out: {shown}: {why}");
            (function, Box::from(said.char_indices().nth(240).and_then(|(i, _)| said.get(..i)).unwrap_or(&said)))
        }
        // By the constant and the evaluator's reason, so each refused constant is one class.
        // Cut at 480: the need and the place take some 200 characters before the reason
        // (census g054702 cut "a body it needs: .." at its first letters, 32 rows).
        RunError::ConstAt { function, refusal, path } => {
            let said = match path {
                Some(path) => format!("const at the instance: `{path}`: {refusal}"),
                None => format!("const at the instance: {refusal}"),
            };
            (function, Box::from(said.char_indices().nth(480).and_then(|(i, _)| said.get(..i)).unwrap_or(&said)))
        }
        // By the error's variant chain (`Check(Solve(Overflow`) and the callee's name, so each
        // cause at each trait fn is one class and the cause is not cut at its first field.
        RunError::Resolve { function, callee, path, at, error } => {
            let shown = path.as_deref().map_or_else(|| format!("{:#x}", callee.0), |p| format!("`{p}`"));
            (function, format!("callee: resolve {} at {at}: {shown}", class_chain(&format!("{error:?}"), 3)).into_boxed_str())
        }
        // By the shape and the `Fn*` method: one class per built-in rule not built.
        RunError::NoBuiltinCall { function, callee, path, shape, .. } => {
            let shown = path.as_deref().map_or_else(|| format!("{:#x}", callee.0), |p| format!("`{p}`"));
            (function, format!("callee: no built-in Fn* call at {shape}: {shown}").into_boxed_str())
        }
        RunError::Vtable { function, why, .. } => (function, format!("vtable: {}", class_of(&format!("{why:?}"))).into_boxed_str()),
        RunError::Poly { function, error } => (function, format!("generic sharing: {}", class_of(&format!("{error:?}"))).into_boxed_str()),
        RunError::Lower { .. } | RunError::TooManyInstances | RunError::OverflowDisagrees { .. }
        | RunError::Check { .. } | RunError::Need { .. } | RunError::Types { .. }
        | RunError::Place(_) | RunError::NoMain | RunError::OneBody { .. } | RunError::PriorEnsureFailure { .. }
        | RunError::StaticRecord { .. } | RunError::Lang(_) | RunError::MainShape { .. }
        | RunError::NoHost { .. } | RunError::NoArgs { .. } | RunError::Args(_)
        | RunError::OwnProcess { .. } | RunError::Const { .. } | RunError::Statics { .. }
        | RunError::Tls { .. } | RunError::TlsCap { .. } | RunError::Front2(_) | RunError::Crates(_)
        | RunError::Edition { .. } | RunError::Names { .. } | RunError::Manifest { .. }
        | RunError::NotBuilt { .. } | RunError::UnwindRaised { .. } | RunError::StaticFn { .. }
        | RunError::Trapped { .. } | RunError::Roots(_) => return Err(e),
    };
    out.push((format!("{function}").into_boxed_str(), class));
    Ok(())
}

/// The refusal of `function`'s call of `callee`, which is neither a tabled body nor an outside
/// symbol: the survey's cause where it left the callee out ([`RunError::LeftOut`]), else
/// [`RunError::Callee`] (a fn the walk never reached: reach.rs's `Instances` did not table it).
fn callee_refusal<P: FrontEnd>(program: &P, function: Named, at: List, callee: Instance, gap: crate::callee_shown::CalleeGap, ground: PTys<'_>) -> RunError {
    match program.left_out(callee.item) {
        Some(why) => RunError::LeftOut { function, item: callee.item, path: program.item_named(callee.item), why: Box::from(why) },
        None => {
            let name = |k: ItemKey| program.item_named(k);
            RunError::Callee {
                function,
                at: crate::callee_shown::args_shown(ground, at, &name),
                callee: callee.item,
                path: program.item_named(callee.item),
                args: crate::callee_shown::args_shown(ground, callee.args, &name),
                gap,
            }
        }
    }
}

/// Why a vtable was not made, named.
#[derive(Debug)]
pub enum VtableFail {
    /// The object trait's shape: no facts for a trait on its supertrait tree, or too large.
    Shape(blaze_build::vtable::VtableError),
    /// The concrete type's size and alignment.
    Layout(blaze_build::layout::LayoutError),
    Build(BuildError),
    /// The drop word needs `drop_in_place::<T>` and the program has none.
    NoDropGlue,
}

/// The program's vtables, each made once: `refs[n]` is what `images[n]` is the table of.
struct Tables {
    refs: Vec<VtableRef, Global>,
    images: Vec<VtableImage, Global>,
}

/// Builds `want` (and any supertrait tables off its first chain) into `tables`, reaching each
/// method and drop glue into `reached`; returns `want`'s table index.
fn build_vtable_in_tables<P: FrontEnd>(
    program: &P,
    adts: &FrontAdts<'_, P>,
    caller_i: usize,
    caller_name: &impl Fn() -> Named,
    caller_args: List,
    want: VtableRef,
    tables: &mut Tables,
    reached: &mut Reached,
    ground: &mut PortableTys<'_>,
    layouts: &mut Layouts<Alloc<'static>>,
    key_of: &impl Fn(&P, usize, Instance, &mut PortableTys<'_>, &dyn LayoutFacts) -> Result<InstanceKey, RunError>,
    alloc: Alloc<'static>,
) -> Result<u32, RunError> {
    let fail = |why| RunError::Vtable { function: caller_name(), principal: want.principal, why };
    let full = || fail(VtableFail::Build(BuildError::Malformed { what: "the ground table is full" }));
    let mut stack = guard(CapVec::new(), alloc);
    with alloc = alloc { stack.0.push(want) };
    while let Some(&t) = stack.0.last() {
        if tables.refs.contains(&t) {
            stack.0.pop();
            continue;
        }
        let shape = Shape::of(t.principal, |k| program.object_trait(k), alloc).map_err(|e| fail(VtableFail::Shape(e)))?;
        let mut cx = LayoutCx { ground, facts: adts, scratch: alloc };
        let id = layouts.of(t.concrete, &mut cx).map_err(|e| fail(VtableFail::Layout(e)))?;
        let layout = *layouts.get(id);
        let (size, align) = (layout.size, layout.align_bytes());
        // Word 0: `drop_in_place::<T>` (a no-op glue when `T` needs none). With no
        // glue fn AND no `Drop` trait, no type of the program can need drop: word 0
        // is 0, which the built object drop skips (walk.rs `dyn_glue`).
        let glue = match program.fn_lang(FnLang::DropInPlace) {
            Some(item) => Some(Instance { item, args: ground.intern_list(&[t.concrete]).map_err(|_| full())? }),
            None => match program.lang_item(LangItem::Drop).map_err(RunError::Lang)? {
                None => None,
                Some(_) => return Err(fail(VtableFail::NoDropGlue)),
            },
        };
        let glue_item = glue.map(|g| g.item);
        let args = ground.view().list(t.args).map_err(|_| full())?;
        let targs = guard(with alloc = alloc { CapVec::from_slice(args) }, alloc);
        let witness = t.slot_mask.map(|mask| (mask, layout));
        let table = Vtable::build(&shape, t.concrete, &targs.0, size, align, glue, witness, ground, adts, alloc, Global)
            .map_err(|e| fail(VtableFail::Build(e)))?;
        let mut pushed_super = false;
        for &(_, to) in table.relocs.iter() {
            if let VtableTarget::Super(sup) = to {
                if !tables.refs.contains(&sup) && !stack.0.contains(&sup) {
                    with alloc = alloc { stack.0.push(sup) };
                    pushed_super = true;
                }
            }
        }
        if pushed_super {
            continue;
        }
        let mut words = Vec::with_capacity_in(table.relocs.len(), Global);
        for &(offset, to) in table.relocs.iter() {
            let word = match to {
                VtableTarget::Fn(f) if f.item == VWT_ENUM_TAG_ITEM => {
                    let tag = VwtEnumTag::of(f, ground.view())
                        .ok_or_else(|| fail(VtableFail::Build(BuildError::Malformed { what: "invalid value witness enum tag instance" })))?;
                    VtableWord::Slot(reached.slot(f, caller_i, tag.key())?)
                }
                VtableTarget::Fn(f) | VtableTarget::ByValueShim(f) => {
                    let by_value_shim = matches!(to, VtableTarget::ByValueShim(_));
                    let f = crate::fn_item_resolve::resolved_shim_self(program, adts, caller_i, f, ground)
                        .map_err(|error| note_refusal(program, ground, caller_name(), f, error))?;
                    let owner = language_owner(program, adts, f, ground).map_err(|error| RunError::Build { function: caller_name(), error, range: None })?;
                    if let Some(c) = owner {
                        let inst = match by_value_shim {
                            true => blaze_build::vtable_shim_instance(f, ground).map_err(|e| fail(VtableFail::Build(e)))?,
                            false => f,
                        };
                        let key = key_of(program, c, inst, ground, adts)?;
                        VtableWord::Slot(reached.slot(inst, c, key)?)
                    } else {
                        let (item, args) = match Some(f.item) == glue_item {
                            true => (f.item, f.args),
                            false => program
                                .resolve(caller_i, f.item, f.args, ground)
                                .map_err(|error| RunError::Resolve { function: caller_name(), callee: f.item, path: program.item_named(f.item), at: crate::callee_shown::self_shown(program, ground.view(), f.args), error })?,
                        };
                        let c = program.fn_index(item).filter(|&c| program.function(c).and_then(|f| f.body).is_some());
                        let Some(c) = c else {
                            return Err(callee_refusal(program, caller_name(), caller_args, Instance { item, args }, crate::callee_shown::CalleeGap::VtableWord, ground.view()));
                        };
                        let target = Instance { item, args };
                        let inst = match by_value_shim {
                            true => blaze_build::vtable_shim_instance(target, ground).map_err(|e| fail(VtableFail::Build(e)))?,
                            false => target,
                        };
                        let key = key_of(program, c, inst, ground, adts)?;
                        VtableWord::Slot(reached.slot(inst, c, key)?)
                    }
                }
                VtableTarget::Super(sup) => match tables.refs.iter().position(|r| *r == sup) {
                    Some(n) => VtableWord::Table(u32::try_from(n).map_err(|_| RunError::TooManyInstances)?),
                    None => return Err(fail(VtableFail::Shape(blaze_build::vtable::VtableError::NoTrait(sup.principal)))),
                },
            };
            words.push((offset, word));
        }
        tables.refs.push(t);
        tables.images.push(VtableImage { bytes: table.bytes, words });
        stack.0.pop();
    }
    match tables.refs.iter().position(|r| *r == want) {
        Some(n) => u32::try_from(n).map_err(|_| RunError::TooManyInstances),
        None => Err(fail(VtableFail::Shape(blaze_build::vtable::VtableError::NoTrait(want.principal)))),
    }
}

/// Slots are append-only. Slot `n` is `instances[n]`, of fn `tabled[n]`. Only resolved
/// instances have keys, so unresolved stubs never alias another slot.
struct Reached {
    instances: Vec<Instance, Global>,
    tabled: Vec<usize, Global>,
    by_key: Covariant<'static, Map<InstanceKey, u32>>,
    /// The stub build's unresolved references ([`Reached::unresolved`]): each one's slot and
    /// refusal, in slot order; the walk takes a slot's refusal when it comes to that slot.
    pre: Vec<(usize, Option<RunError>), Global>,
    /// How many of `pre` the walk has passed.
    pre_taken: usize,
}

impl Reached {
    fn tabled_at(&self, slot: usize) -> Result<usize, RunError> {
        let slot_id = u32::try_from(slot).map_err(|_| RunError::TooManyInstances)?;
        self.tabled.get(slot).copied().ok_or(RunError::Place(PlaceError::NoEntry { slot: slot_id }))
    }

    fn new(fn_count: usize, alloc: Alloc<'static>) -> Self {
        Self {
            instances: Vec::with_capacity_in(fn_count, Global),
            tabled: Vec::with_capacity_in(fn_count, Global),
            by_key: Covariant::new(Map::new(), alloc),
            pre: Vec::new_in(Global),
            pre_taken: 0,
        }
    }

    /// `callee`'s slot (of fn `c`, key `key`): the one reached before under that key, else a new
    /// one at the end, built in its turn.
    fn slot(&mut self, callee: Instance, c: usize, key: InstanceKey) -> Result<u32, RunError> {
        if let Some(&slot) = self.by_key.get().0.get(&key) {
            return Ok(slot);
        }
        let slot = u32::try_from(self.instances.len()).map_err(|_| RunError::TooManyInstances)?;
        self.instances.push(callee);
        self.tabled.push(c);
        with alloc = self.by_key.get().1 { self.by_key.insert(key, slot) };
        Ok(slot)
    }

    /// A slot of its own for `called`, a reference of fn `caller` that has no instance (it did
    /// not resolve, or has no key): the slot holds a stub with `refusal`, so the caller is built
    /// and only a call through this reference stops the program.
    fn unresolved(&mut self, called: Instance, caller: usize, refusal: RunError) -> Result<u32, RunError> {
        let slot = self.instances.len();
        let index = u32::try_from(slot).map_err(|_| RunError::TooManyInstances)?;
        self.instances.push(called);
        self.tabled.push(caller);
        self.pre.push((slot, Some(refusal)));
        Ok(index)
    }

    /// The refusal `slot` was made with, once: `Some` only for a slot of [`Reached::unresolved`].
    fn refusal_of(&mut self, slot: usize) -> Option<RunError> {
        let (at, refusal) = self.pre.get_mut(self.pre_taken)?;
        if *at != slot {
            return None;
        }
        self.pre_taken += 1;
        refusal.take()
    }
}

#[cfg(test)]
#[test]
fn reached_indexes_first_slots_across_growth_and_unresolved_stubs() {
    let mut reached = Reached::new(1, blaze_own::testing::heap().alloc());
    let instance = |n: u8| Instance { item: ItemKey(u128::from(n)), args: List::EMPTY };
    let key = |n: u8| InstanceKey(ContentId([n; 32]));
    for n in 0..128u8 {
        let slot = 2 * u32::from(n);
        let called = instance(n);
        assert_eq!(crate::must_ok(reached.slot(called, usize::from(n), key(n)), "first slot"), slot);
        assert_eq!(crate::must_ok(reached.unresolved(called, 999, RunError::TooManyInstances), "unresolved slot"), slot + 1);
    }
    for n in 0..128u8 {
        let slot = 2 * usize::from(n);
        let expected = 2 * u32::from(n);
        assert_eq!(reached.by_key.get().0.get(&key(n)), Some(&expected));
        assert_eq!(crate::must_ok(reached.slot(instance(255), 999, key(n)), "existing slot"), expected);
        assert_eq!(reached.instances[slot], instance(n));
        assert_eq!(reached.tabled[slot], usize::from(n));
        assert!(reached.refusal_of(slot).is_none());
        assert!(matches!(reached.refusal_of(slot + 1), Some(RunError::TooManyInstances)));
        assert!(reached.refusal_of(slot + 1).is_none());
    }
    assert_eq!(reached.by_key.len(), 128);
    assert_eq!(reached.instances.len(), 256);
    assert_eq!(reached.tabled.len(), 256);
}

/// Where the walk of [`build_from`] puts a refusal it can go on from ([`filed`]): nowhere (a
/// strict build stops at it), a survey's list, or the stub build's table.
struct Sink<'a> {
    survey: Option<&'a mut Vec<(Box<str>, Box<str>), Global>>,
    /// The stubs of a build that runs (the stub build's and a strict one's): a strict build
    /// keeps only the stops no build can avoid yet (an unwind's raise, D91).
    stubs: Option<Stubs>,
    /// Whether a refusal of one instance becomes its stub ([`build_stubbed`]) rather than the
    /// strict build's stop.
    stub_refusals: bool,
}

/// The stub build's refusals ([`build_stubbed`]): each instance that could not be built keeps
/// its FIRST refusal, and its slot holds a stub with that refusal's number (crate::stub).
struct Stubs {
    /// By stub number ([`Built::refused`]).
    refused: Vec<RunError, Global>,
    /// The slot the walk is at.
    slot: usize,
    /// The slot `refused`'s last is of.
    last: Option<usize>,
}

impl Stubs {
    /// `refusal` kept as the walk's slot's, unless that slot has one already.
    fn keep(&mut self, refusal: RunError) {
        if self.last != Some(self.slot) {
            self.refused.push(refusal);
            self.last = Some(self.slot);
        }
    }

    /// The stub for `slot`, the last slot refused; `None` when `slot` kept no refusal.
    fn body(&self, slot: usize) -> Option<Body> {
        if self.last != Some(slot) {
            return None;
        }
        let number = u32::try_from(self.refused.len().checked_sub(1)?).ok()?;
        let mut code = Code::new_in(Global);
        code.bytes.extend_from_slice(&crate::stub::code(number));
        code.fixups.push(blaze_emit::Fixup { at: crate::stub::STOPS_AT, place: 0 });
        code.fixups.push(blaze_emit::Fixup { at: crate::stub::STOP_AT, place: 1 });
        let mut targets = Vec::with_capacity_in(2, Global);
        targets.push(Target::Stops);
        targets.push(Target::Stop);
        Some(Body { code, targets, statics: Vec::new_in(Global), tls: Vec::new_in(Global), vtables: Vec::new_in(Global), positions: Vec::new_in(Global) })
    }
}

/// A call of `called` by fn `caller` that has no instance (`refusal`): in the stub build a slot
/// of its own holding a stub (`Some`: the caller is built, and stops only if it makes this
/// call); else `refusal` goes to [`filed`] and the caller is left unbuilt (`None`).
fn unresolved(sink: &mut Sink<'_>, reached: &mut Reached, called: Instance, caller: usize, refusal: RunError) -> Result<Option<u32>, RunError> {
    if sink.stub_refusals && sink.stubs.is_some() && stubbed(&refusal) {
        return reached.unresolved(called, caller, refusal).map(Some);
    }
    filed(sink, refusal)?;
    Ok(None)
}

/// The stub build's own error: a slot of `function` left with neither a body nor a refusal, so
/// slot `n` would not be `bodies[n]`.
fn unstubbed(function: Named) -> RunError {
    RunError::Build { function, error: BuildError::Malformed { what: "a slot the stub build left with neither a body nor a refusal" }, range: None }
}

/// Whether `e` is a refusal of ONE instance (the walk can go on past it): what a survey files
/// and the stub build puts behind a stub. Any other error is the whole build's.
fn stubbed(e: &RunError) -> bool {
    matches!(
        e,
        RunError::Build { .. }
            | RunError::ItemRefused { .. }
            | RunError::NoAdt { .. }
            | RunError::Emit { .. }
            | RunError::CodeRecord { .. }
            | RunError::Callee { .. }
            | RunError::Projection { .. }
            | RunError::LeftOut { .. }
            | RunError::ConstAt { .. }
            | RunError::Resolve { .. }
            | RunError::NoBuiltinCall { .. }
            | RunError::Vtable { .. }
            | RunError::Poly { .. }
    )
}

/// A refusal's typed name: its `Debug` form up to its first field.
fn class_of(debug: &str) -> Box<str> {
    Box::from(debug.split(['(', ' ', '{']).next().unwrap_or(debug))
}

/// `None` only in a survey whose program has no entry (its `main` did not check): every clean
/// fn is still built, and no image is made.
///
/// With `records` ([`build_records`]): each instance is made as a code record into its store
/// (or found there by key and not built), no body is kept, and the answer is `None`.
///
/// With `stub_refusals` ([`build_stubbed`]; never with a survey or `records`): an instance the
/// walk cannot build keeps its first refusal and its slot holds a stub (crate::stub), and a
/// reference that has no instance gets a stub slot of its own ([`unresolved`]): the answer's
/// `refused` lists them by stub number.
#[derive(Clone, Copy)]
enum BuildEntry {
    Program,
    Direct(usize),
    TestReport(usize),
}

#[derive(Clone, Copy)]
struct BuildPlan {
    entry: BuildEntry,
    stub_refusals: bool,
    overflow: OverflowChecks,
    ub: blaze_build::UbChecks,
    panic: blaze_build::Panic,
}

fn is_generic_fn<P: FrontEnd>(program: &P, c: usize) -> Result<bool, RunError> {
    let sig = program.sig(c).ok_or_else(|| missing_row(c))?;
    Ok(sig.parent_count != 0 || sig.own_count != 0)
}

#[inline(never)]
fn resolve_build_entry<P: FrontEnd>(
    program: &P,
    entry_mode: BuildEntry,
    is_survey: bool,
) -> Result<(Option<usize>, bool, Start), RunError> {
    let (entry, test_report_entry) = match entry_mode {
        BuildEntry::Direct(row) => (Some(row), false),
        BuildEntry::TestReport(row) => (Some(row), true),
        BuildEntry::Program => match (program.entry(), is_survey) {
            (Some(main), _) => (Some(main), false),
            (None, true) => (None, false),
            (None, false) => return Err(RunError::NoMain),
        },
    };
    // A survey builds what the entry reaches whatever its shape (his `main` takes `cx, io`).
    let start = match (is_survey, entry_mode, entry) {
        (false, BuildEntry::Direct(_), Some(_)) => Start::Plain(Entry::Unit),
        (false, BuildEntry::TestReport(_), Some(_)) => Start::Plain(Entry::I32),
        (false, BuildEntry::Program, Some(main)) => entry_shape(program, main)?,
        (true, _, _) | (false, _, None) => Start::Plain(Entry::Unit),
    };
    if let Some(main) = entry {
        let row = program.function(main).ok_or_else(|| missing_row(main))?;
        if row.body.is_none() {
            return Err(RunError::MainShape { main: row.named(), what: "it has no body" });
        }
    }
    Ok((entry, test_report_entry, start))
}

#[inline(never)]
fn instance_key_with<P: FrontEnd>(
    program: &P,
    checked: &[Option<Checked<'static>>],
    clones: &crate::clone_shim::Clones,
    code: ContentId,
    c: usize,
    instance: Instance,
    ground: &mut PortableTys<'_>,
    facts: &dyn LayoutFacts,
    alloc: Alloc<'static>,
) -> Result<InstanceKey, RunError> {
    let facts_row = program.function(c).ok_or_else(|| missing_row(c))?;
    let fail = |error| {
        let function = facts_row.named();
        if let BuildError::Projection { .. } = error {
            if let Some(why) = program.last_projection() {
                return RunError::Projection { function, why };
            }
        }
        RunError::Build { function, error, range: None }
    };
    if instance.item == VWT_ENUM_TAG_ITEM {
        return VwtEnumTag::of(instance, ground.view())
            .map(VwtEnumTag::key)
            .ok_or_else(|| fail(BuildError::Malformed { what: "invalid value witness enum tag instance" }));
    }
    if let Some(target) = blaze_build::vtable_shim_of(instance, ground.view()) {
        let args = blaze_build::vtable_shim_key_args(target, ground, alloc).map_err(fail)?;
        return blaze_build::instance_key_normalized(code, args, PTys::EMPTY, ground, facts, alloc).map_err(fail);
    }
    if blaze_build::test_report_shim_of(instance, ground.view()).is_some() {
        let args = blaze_build::test_report_shim_key_args(ground).map_err(fail)?;
        return blaze_build::instance_key_normalized(code, args, PTys::EMPTY, ground, facts, alloc).map_err(fail);
    }
    if let Some(target) = blaze_build::mono_outline_of(instance, ground.view()) {
        let args = blaze_build::mono_outline_key_args(target, ground).map_err(fail)?;
        return blaze_build::instance_key_normalized(code, args, PTys::EMPTY, ground, facts, alloc).map_err(fail);
    }
    if let Some(target) = blaze_build::witness_body_of(instance, ground.view()) {
        let args = blaze_build::witness_body_key_args(&target, ground).map_err(fail)?;
        return blaze_build::instance_key_normalized(code, args, PTys::EMPTY, ground, facts, alloc).map_err(fail);
    }
    let from = checked.get(c).and_then(Option::as_ref).map_or(PTys::EMPTY, |d| d.types.view());
    let args = if let Some(shim) = clones.shim_of(instance, ground).map_err(fail)? {
        // A builtin clone, keyed by `Self` and whether it is `Copy` (clone_shim.rs).
        clones.plan_of(shim).map_err(fail)?.0.key_args
    } else if instance.item == facts_row.key {
        instance.args
    } else if let Some(target) = blaze_build::reify_shim_of(instance, ground.view()) {
        blaze_build::reify_shim_key_args(target, ground, alloc).map_err(fail)?
    } else if crate::front2::coroutines::self_is_coroutine(instance, ground) {
        // One of a coroutine's three functions, tabled as its owner (front2/coroutines.rs).
        crate::front2::coroutines::key_args(instance, ground, alloc).map_err(fail)?
    } else if crate::fn_shim::self_is_fn(instance, ground).map_err(fail)? {
        crate::fn_shim::fn_shim_key_args(instance, ground).map_err(fail)?
    } else {
        blaze_build::closure_method_key_args(instance, ground, alloc).map_err(fail)?
    };
    let own = facts_row.body.map(|(b, _)| b.view(program.body_types(c)));
    blaze_build::instance_key_normalized_own(code, args, from, own.as_ref(), ground, facts, alloc).map_err(fail)
}

type BuiltLir = blaze_build::Built<Global>;

struct StepDispatch {
    vwt_enum_tag: Option<VwtEnumTag>,
    vtable_shim: Option<VtableShimPlan>,
    reify: Option<Instance>,
    test_report: Option<ItemKey>,
    mono_outline: Option<blaze_build::MonoOutlineTarget>,
    witness_body: Option<blaze_build::WitnessBodyTarget>,
    coroutine: Option<(blaze_build::CoroutineOf, crate::front2::coroutines::Part)>,
    shim: Option<crate::fn_shim::FnShim>,
    closure: Option<(u32, blaze_build::FnTrait)>,
    owner_args: List,
}

enum CoroPrep {
    Ready(Option<BuiltLir>),
    FiledContinue,
    Refused(RunError),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StepResolve {
    Done,
    AskAgain,
    Broken,
}

struct StepTargets {
    via: Vec<Via, Global>,
    targets: Vec<Target, Global>,
    table_of: Vec<u32, Global>,
}

struct EmittedCode {
    code: Code<Global>,
    tls_at: Vec<u32, Global>,
}

struct BuildState<'a, 'c, P: FrontEnd> {
    program: &'a mut P,
    entry: Option<usize>,
    consts: Vec<(ItemKey, DataRecord<Global>), Global>,
    langs: BackLangs,
    clones: crate::clone_shim::Clones,
    checked_bodies: Bodies<'c>,
    ground: PortableTys<'static>,
    layouts: Layouts<Alloc<'static>>,
    query_cache: core::cell::RefCell<make_one::QueryCache>,
    coroutine_stash: Vec<BuiltParts, Global>,
    reached: Reached,
    tables: Tables,
    builtins: crate::front2::builtins_shim::Builtins,
    bound: crate::front2::builtins_shim::Bound,
    routine_slots: [Option<u32>; blaze_lir::legalize::SoftFloat::ALL.len()],
    image: Option<StaticImage<Global>>,
    tls_vars: Option<TlsVars>,
    tls_rows: u32,
    foreign_static_fns: Covariant<'static, Map<InstanceKey, Covariant<'static, CapString>>>,
    static_vtables: GlobalSlots<(VtableKey, u32)>,
    bodies: Vec<Body, Global>,
    args: Vec<PTy, Global>,
    const_needs: crate::front2::const_at::Needs<'static>,
    survey: Sink<'a>,
    at: usize,
    asked_rounds: (usize, u32),
    alloc: Alloc<'static>,
}

#[inline(never)]
fn map_step_build_error<P: FrontEnd>(program: &P, i: usize, error: BuildError) -> RunError {
    let Some(function) = program.function(i) else { return missing_row(i) };
    make_one::build_refusal(program, function.named(), function.body.map(|(body, _)| body), error)
}

#[inline(never)]
fn push_unresolved_target(
    survey: &mut Sink<'_>,
    reached: &mut Reached,
    called: Instance,
    caller: usize,
    refusal: RunError,
    out: &mut StepTargets,
    broken: &mut bool,
) -> Result<(), RunError> {
    match unresolved(survey, reached, called, caller, refusal)? {
        Some(slot) => {
            out.via.push(Via::Slot);
            out.targets.push(Target::Slot(slot));
        }
        None => *broken = true,
    }
    Ok(())
}

#[inline(never)]
fn finish_code_record<'d>(
    run: &mut crate::code_records::RecordRun<'_>,
    parts: crate::code_records::KeyParts,
    key: crate::code_records::CodeKey,
    function_name: &dyn Fn() -> Named,
    func: blaze_lir::Verified<'_>,
    names: &crate::code_records::InstanceNames<'_>,
    routines: crate::front2::builtins_shim::Routines<'d>,
    reaches: &'d [(ItemKey, Covariant<'static, CapVec<u8>>)],
    built_vtables: &[VtableRef],
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'static>,
) -> Result<(), RunError> {
    let fail = |error| RunError::CodeRecord { function: function_name(), error };
    let mut declared = with alloc = alloc { Covariant::new(CapVec::with_capacity(reaches.len()), alloc) };
    with alloc = alloc {
        for (tabled, bytes) in reaches.iter() {
            declared.push(Declared { tabled: *tabled, name: bytes.as_slice() });
        }
    }
    // A census walk (`RecordRun::census`): the instance's LIR and names go to the census,
    // which emits them itself; no record is made. The walk goes on to the slots it filled.
    if let Some(seen) = run.seen.as_deref_mut() {
        let function = format!("{}", function_name());
        let declares = crate::code_records::instance_declares(&declared, names, built_vtables, ground.view(), &routines, alloc).map_err(fail)?;
        let instance = crate::code_records::SeenInstance {
            function: &function,
            symbol: parts.symbol,
            func,
            names,
            routines: *routines.places(),
            declares,
        };
        seen.seen(instance);
        run.met.push(crate::code_records::Met { symbol: parts.symbol, key, parts, function: function.into_boxed_str(), found: false });
        return Ok(());
    }
    let reads = run.reads.seal(ground, alloc).map_err(|e| fail(CodeRecordError::Reads(e)))?;
    let (entry, _) = crate::code_records::make_body_entry_with_vtables(
        crate::code_records::CodeBody::Lir(func), names, &mut [],
        routines, &mut declared, &reads, &[], run.builder.isa, run.builder.windows_hosted_tls(), alloc,
    ).map_err(fail)?;
    // Put under its content key, and its code key pointed at it: an entry built again
    // after a stale one replaces the pointer, never the bytes under a key.
    let content = crate::code_records::content_key(&entry);
    // The whole-program record walk keys an instance by its parts, not by the crates of
    // its items: kept under the program's root (the lazy walk, body_ids.rs, classes it).
    let class = crate::code_records::CodeClass::Program;
    run.store.put(class, content, &entry).map_err(|e| fail(CodeRecordError::Store(e)))?;
    run.store.point(class, key, content).map_err(|e| fail(CodeRecordError::Store(e)))?;
    run.met.push(crate::code_records::Met { symbol: parts.symbol, key, parts, function: format!("{}", function_name()).into_boxed_str(), found: false });
    Ok(())
}

impl<'a, 'c, P: FrontEnd> BuildState<'a, 'c, P> {
    #[inline(never)]
    fn seed_entry_instance(&mut self, main: usize, test_report_entry: bool) -> Result<(), RunError> {
        let entry = self.program.function(main).ok_or_else(|| missing_row(main))?;
        let root_inst = if test_report_entry {
            blaze_build::test_report_shim_instance(entry.key, &mut self.ground)
                .map_err(|error| RunError::Build { function: entry.named(), error, range: None })?
        } else {
            Instance { item: entry.key, args: List::EMPTY }
        };
        // The entry's key reads its body's types' facts (a `Drop` impl at each): an answer no
        // check made is made (`FrontEnd::make_asked`) and the key asked again, as an
        // instance's step is (at most `MOST_ROUNDS`).
        let mut rounds = 0;
        let key = loop {
            let program = &*self.program;
            let keyer = FrontAdts(program, main, &self.consts, &self.langs, &self.checked_bodies);
            match instance_key_with(program, self.checked_bodies.checked, &self.clones, program.code_of(main).ok_or_else(|| missing_row(main))?, main, root_inst, &mut self.ground, &keyer, self.alloc) {
                Err(e) if asks_again(&e) && rounds < crate::front2::check::MOST_ROUNDS => {
                    if !self.program.make_asked(main)? {
                        return Err(e);
                    }
                    rounds += 1;
                }
                made => break made?,
            }
        };
        self.reached.slot(root_inst, main, key)?;
        Ok(())
    }

    #[inline(never)]
    fn seed_survey_instances(&mut self) -> Result<(), RunError> {
        let program = &*self.program;
        let keyer = FrontAdts(program, self.entry.unwrap_or(0), &self.consts, &self.langs, &self.checked_bodies);
        // A survey seeds every non-generic fn with a checked body, by key (the program's order,
        // never the asking's); a generic one is met at the instances built bodies call it at.
        let mut seeds = guard(CapVec::new(), self.alloc);
        with alloc = self.alloc {
            for c in 0..program.fn_count() {
                let row = program.function(c).ok_or_else(|| missing_row(c))?;
                if Some(c) != self.entry && row.body.is_some() && matches!(self.checked_bodies.checked.get(c), Some(Some(_))) && !is_generic_fn(program, c)? {
                    seeds.0.push((row.key, c));
                }
            }
        }
        seeds.0.sort_unstable_by_key(|s| s.0);
        for &(item, c) in seeds.0.iter() {
            let instance = Instance { item, args: List::EMPTY };
            let key = match instance_key_with(program, self.checked_bodies.checked, &self.clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, instance, &mut self.ground, &keyer, self.alloc) {
                Ok(k) => k,
                Err(e) => {
                    filed(&mut self.survey, e)?;
                    continue;
                }
            };
            self.reached.slot(instance, c, key)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn seed_static_fns(&mut self, static_instances: &Map<InstanceKey, Instance>) -> Result<(), RunError> {
        // A build that runs: each fn a static points at is reached as the entry is (a static's fn
        // pointer is called through the static, which no walk step sees). The transient image's key
        // is the evaluator's key, so resolve it to the instance and normalize it exactly as the
        // build's own slot key before placement. A missing descriptor or untabled body remains a
        // static-fn stub and keeps the named first-call refusal in [`static_fn_slots`].
        let Some(image) = self.image.as_mut() else {
            return Ok(());
        };
        let mut canonical = guard(Map::new(), self.alloc);
        for reloc in &mut image.relocs {
            let ImageTarget::Fn(key) = reloc.target else { continue };
            let reached_key = match canonical.0.get(&key) {
                Some(&known) => known,
                None => {
                    let program = &*self.program;
                    let target = if program.evaluates_at_args() {
                        program.const_fn_instance(key, &mut self.ground, self.alloc)
                    } else {
                        static_instances.get(&key).copied()
                    };
                    let Some(mut instance) = target else { continue };
                    if program.track_caller(instance.item) == Some(true) {
                        instance = blaze_build::reify_shim_instance(instance, &mut self.ground)
                            .map_err(|error| with_name(program, self.entry.unwrap_or(0), |function| RunError::Build { function, error, range: None }))?;
                    }
                    let tabled = make_one::static_fn_tabled(program, instance, self.ground.view());
                    let Some(c) = program.fn_index(tabled) else { continue };
                    let row = program.function(c).ok_or_else(|| missing_row(c))?;
                    if row.kind == FnKind::Foreign {
                        // Only the first occurrence misses `canonical`.
                        let name = with alloc = self.alloc { CapString::from_str(row.symbol) };
                        let name = Covariant::new(name, self.alloc);
                        with alloc = self.alloc { self.foreign_static_fns.insert(key, name) };
                        with alloc = self.alloc { canonical.0.insert(key, key) };
                        key
                    } else {
                        // A static can reach an already selected clone before any call
                        // has recorded its plan, just like a cached declaration.
                        let mut rounds = 0;
                        let normalized = loop {
                            let program = &*self.program;
                            let facts = FrontAdts(program, c, &self.consts, &self.langs, &self.checked_bodies);
                            let result = match self.clones.owner(program, &facts, c, instance, &mut self.ground, self.alloc) {
                                Some(Err(error)) => Err(note_refusal(program, &self.ground, program.function(c).ok_or_else(|| missing_row(c))?.named(), instance, error)),
                                Some(Ok(_)) | None => instance_key_with(
                                    program, self.checked_bodies.checked, &self.clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, instance, &mut self.ground, &facts, self.alloc,
                                ),
                            };
                            match result {
                                Err(e) if asks_again(&e) && rounds < crate::front2::check::MOST_ROUNDS => {
                                    if !self.program.make_asked(c)? {
                                        return Err(e);
                                    }
                                    rounds += 1;
                                }
                                made => break made?,
                            }
                        };
                        self.reached.slot(instance, c, normalized)?;
                        with alloc = self.alloc { canonical.0.insert(key, normalized) };
                        normalized
                    }
                }
            };
            reloc.target = ImageTarget::Fn(reached_key);
        }
        Ok(())
    }

    #[inline(never)]
    fn seed_static_vtables(
        &mut self,
        caller_i: usize,
        eval_vtables: &Map<VtableKey, VtableRef>,
    ) -> Result<(), RunError> {
        // Each vtable a static points at (`ImageTarget::Vtable`): built into `tables` (reaching its
        // method and drop-glue instances into `reached`) so placement can write its address into the
        // static image.
        let mut keys_todo = guard(CapVec::new(), self.alloc);
        if let Some(image) = self.image.as_ref() {
            for reloc in &image.relocs {
                if let ImageTarget::Vtable(key) = reloc.target {
                    if !keys_todo.0.contains(&key) {
                        with alloc = self.alloc { keys_todo.0.push(key) };
                    }
                }
            }
        }
        keys_todo.0.sort_unstable();
        let checked = self.checked_bodies.checked;
        let clones = &self.clones;
        let alloc = self.alloc;
        let key_of = |program: &P, c: usize, instance: Instance, ground: &mut PortableTys<'_>, facts: &dyn LayoutFacts| {
            instance_key_with(program, checked, clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, instance, ground, facts, alloc)
        };
        for &key in keys_todo.0.iter() {
            let want = if self.program.evaluates_at_args() {
                self.program.const_vtable_ref(key, &mut self.ground, alloc)
            } else {
                eval_vtables.get(&key).copied()
            };
            let Some(want) = want else { continue };
            let mut rounds = 0u32;
            let table_idx = loop {
                let program = &*self.program;
                let adts = FrontAdts(program, caller_i, &self.consts, &self.langs, &self.checked_bodies);
                let facts_row = program.function(caller_i).ok_or_else(|| missing_row(caller_i))?;
                let caller_name = || facts_row.named();
                match build_vtable_in_tables(program, &adts, caller_i, &caller_name, List::EMPTY, want, &mut self.tables, &mut self.reached, &mut self.ground, &mut self.layouts, &key_of, alloc) {
                    Ok(idx) => break idx,
                    Err(e) if asks_again(&e) && rounds < crate::front2::check::MOST_ROUNDS => {
                        rounds += 1;
                        if !self.program.make_asked(caller_i)? {
                            return Err(e);
                        }
                    }
                    Err(RunError::Vtable { why: VtableFail::Shape(blaze_build::vtable::VtableError::NoTrait(t)), .. })
                        if rounds < crate::front2::check::MOST_ROUNDS =>
                    {
                        rounds += 1;
                        if !self.program.object_table(t)? {
                            return Err(RunError::Vtable {
                                function: self.program.function(caller_i).ok_or_else(|| missing_row(caller_i))?.named(),
                                principal: want.principal,
                                why: VtableFail::Shape(blaze_build::vtable::VtableError::NoTrait(t)),
                            });
                        }
                    }
                    Err(e) => return Err(e),
                }
            };
            with alloc = Alloc::global() { self.static_vtables.push((key, table_idx)) };
        }
        Ok(())
    }

    #[inline(never)]
    fn handle_step_refusal(&mut self, i: usize, e: RunError) -> Result<(), RunError> {
        let rounds = if self.asked_rounds.0 == self.at { self.asked_rounds.1 } else { 0 };
        if asks_again(&e) && rounds < crate::front2::check::MOST_ROUNDS {
            match self.program.make_asked(i) {
                Ok(true) => {
                    self.asked_rounds = (self.at, rounds + 1);
                    self.at -= 1;
                }
                Ok(false) => filed(&mut self.survey, e)?,
                Err(made) => filed(&mut self.survey, made)?,
            }
        } else {
            filed(&mut self.survey, e)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn compute_record_key(
        &mut self,
        i: usize,
        instance: Instance,
        done: Option<&Checked<'static>>,
        run: &crate::code_records::RecordRun<'_>,
    ) -> Result<(crate::code_records::KeyParts, crate::code_records::CodeKey), RunError> {
        let program = &*self.program;
        let keyer = FrontAdts(program, self.entry.unwrap_or(0), &self.consts, &self.langs, &self.checked_bodies);
        let function = program.function(i).ok_or_else(|| missing_row(i))?;
        let fail = |error| RunError::CodeRecord { function: function.named(), error };
        let symbol = crate::symbols::fn_symbol(instance.item, instance.args, self.ground.view(), self.alloc)
            .map_err(|e| fail(crate::code_records::CodeRecordError::Symbol(e)))?;
        if let Some(tag) = VwtEnumTag::of(instance, self.ground.view()) {
            let body = tag.key().0;
            let parts = crate::code_records::KeyParts { symbol, body, ground: body };
            return Ok((parts, crate::code_records::code_key(&parts, &run.builder)));
        }
        // A ctor row has no body, so no read list: its code is its fields' layout, which
        // the ground facts below key.
        let reads = match done {
            Some(done) => Some(program.body_reads(i, done).ok_or_else(|| fail(crate::code_records::CodeRecordError::NoReads { item: function.key }))?),
            None => None,
        };
        let body_digest = crate::code_records::body_digest(function.text, reads);
        let facts = instance_key_with(program, self.checked_bodies.checked, &self.clones, crate::symbols::item_identity(function.key), i, instance, &mut self.ground, &keyer, self.alloc)?;
        let parts = crate::code_records::KeyParts { symbol, body: body_digest, ground: facts.0 };
        Ok((parts, crate::code_records::code_key(&parts, &run.builder)))
    }

    #[inline(never)]
    fn pull_instance_constants(
        &mut self,
        i: usize,
        spec_i: Option<usize>,
        instance: Instance,
        is_own_instance: bool,
        has_body_and_done: bool,
    ) -> Result<bool, RunError> {
        // The constants and const blocks this instance reads, at its ground arguments, PULLED
        // from the front end before the walk (front2/const_at.rs): the walk's `Adts` only reads
        // them. A plain instance's body only: a closure's, a coroutine's or a shim's instance is
        // built at its owner's arguments, and the owner's instance, built first (it is what
        // reaches them), pulled them. A need the evaluator refuses is this instance's refusal.
        self.const_needs.clear();
        if is_own_instance && self.program.evaluates_at_args() && has_body_and_done {
            let program = &*self.program;
            let function = program.function(i).ok_or_else(|| missing_row(i))?;
            if let (Some((body, _)), Some(Some(done))) = (function.body, self.checked_bodies.checked.get(i)) {
                self.args.clear();
                if spec_i.is_none() {
                    self.args.extend_from_slice(
                        self.ground
                            .view()
                            .list(instance.args)
                            .map_err(|_| RunError::Build { function: function.named(), error: BuildError::Malformed { what: "an instance's arguments past the ground table" }, range: None })?,
                    );
                }
                let view = body.view(program.body_types(i));
                let facts = FrontAdts(program, i, &self.consts, &self.langs, &self.checked_bodies);
                if let Err(error) = crate::front2::const_at::needs_of(&view, done, &self.args, &mut self.ground, &facts, self.alloc, &mut self.const_needs) {
                    filed(&mut self.survey, RunError::Build { function: function.named(), error, range: None })?;
                    return Ok(true);
                }
            }
        }
        if !self.const_needs.is_empty() {
            let named = self.program.function(i).ok_or_else(|| missing_row(i))?.named();
            let mut need_tys = guard(CapVec::new(), self.alloc);
            with alloc = self.alloc {
                for (_, a) in self.const_needs.iter() {
                    need_tys.0.extend_from_slice(a);
                }
            }
            need_tys.0.sort_unstable();
            dedup_sorted(&mut need_tys.0);
            let mut laid_for_const = None;
            if !need_tys.0.is_empty() {
                let facts = FrontAdts(&*self.program, i, &self.consts, &self.langs, &self.checked_bodies);
                let coro_roots = match crate::front2::coroutine_needs::referenced_coroutines(&mut self.ground, &need_tys.0, &facts, self.alloc) {
                    Ok(roots) => roots,
                    Err(error) => {
                        filed(&mut self.survey, RunError::Build { function: named, error, range: None })?;
                        return Ok(true);
                    }
                };
                if !coro_roots.is_empty() {
                    match lay_states::lay_only(&*self.program, &self.consts, &self.langs, &mut self.checked_bodies, &self.query_cache, &mut self.ground, &mut self.layouts, i, &coro_roots, self.alloc) {
                        Ok(lay_states::LaidOnly::Done(recorded)) => laid_for_const = Some(recorded),
                        Ok(lay_states::LaidOnly::Unchecked(owner)) => {
                            filed(&mut self.survey, lay_states::unchecked_owner(&*self.program, i, owner))?;
                            return Ok(true);
                        }
                        Err(e) => {
                            filed(&mut self.survey, e)?;
                            return Ok(true);
                        }
                    }
                }
            }
            let pull_res = crate::front2::const_at::pull(
                &mut *self.program,
                &mut self.const_needs,
                self.ground.view(),
                &mut self.checked_bodies.const_at,
                crate::front2::const_at::BuildFacts::new(&self.checked_bodies.closures, &self.checked_bodies.coroutines),
            );
            if let Some(laid) = laid_for_const {
                lay_states::forget_laid_in(&self.checked_bodies.coroutines, &laid, self.ground.view());
            }
            if let Err(refusal) = pull_res {
                let item = refusal.need.item();
                let path = self.program.item_named(item);
                filed(&mut self.survey, RunError::ConstAt { function: named, refusal, path })?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    #[inline(never)]
    fn try_reuse_code_record(
        &mut self,
        i: usize,
        run: &mut crate::code_records::RecordRun<'_>,
        record_key: &mut Option<(crate::code_records::KeyParts, crate::code_records::CodeKey)>,
    ) -> Result<bool, RunError> {
        let Some((_, key)) = record_key.as_ref().map(|(_, k)| ((), *k)) else {
            return Ok(false);
        };
        let program = &*self.program;
        let facts_row = program.function(i).ok_or_else(|| missing_row(i))?;
        let name = || facts_row.named();
        let fail = |error| RunError::CodeRecord { function: name(), error };
        let found = crate::code_records::entry_under(&*run.store, key).map_err(|e| fail(CodeRecordError::Store(e)))?;
        let Some((under, bytes)) = found else {
            return Ok(false);
        };
        let entry = run.store.read_entry(under, bytes).map_err(|e| fail(CodeRecordError::Entry(e)))?;
        let world = FrontAdts(program, i, &self.consts, &self.langs, &self.checked_bodies);
        let mut resolve = |item: ItemKey, args: List, ground: &mut PortableTys<'_>| program.resolve(i, item, args, ground);
        match verify(&entry, &world, &mut resolve, &mut self.ground, self.alloc).map_err(|e| fail(CodeRecordError::Reads(e)))? {
            // The whole program holds every head it has: a row whose record is not made
            // reads an item gone today, and the entry is built again.
            Verdict::Stale { .. } | Verdict::Needs { .. } => {
                run.stale += 1;
                Ok(false)
            }
            Verdict::Holds => {
                let mut declared = guard(CapVec::new(), self.alloc);
                entry
                    .each_declared(
                        |d| {
                            let (item, args) = crate::symbols::decode_instance(d.name, &mut self.ground, self.alloc).map_err(CodeRecordError::Symbol)?;
                            with alloc = self.alloc { declared.0.push((d.tabled, Instance { item, args })) };
                            Ok(())
                        },
                        CodeRecordError::Entry,
                    )
                    .map_err(fail)?;
                for &(tabled, callee) in declared.0.iter() {
                    let c = program.fn_index(tabled).ok_or_else(|| fail(CodeRecordError::NoTabledFn { tabled }))?;
                    // A builtin clone's key holds its `Self: Copy`, asked in this fn's world.
                    if let Some(Err(e)) = self.clones.owner(program, &world, i, callee, &mut self.ground, self.alloc) {
                        return Err(note_refusal(program, &self.ground, name(), callee, e));
                    }
                    let k = instance_key_with(program, self.checked_bodies.checked, &self.clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, callee, &mut self.ground, &world, self.alloc)?;
                    self.reached.slot(callee, c, k)?;
                }
                if let Some((parts, key)) = record_key.take() {
                    run.met.push(crate::code_records::Met { symbol: parts.symbol, key, parts, function: format!("{}", name()).into_boxed_str(), found: true });
                }
                Ok(true)
            }
        }
    }

    #[inline(never)]
    fn classify_step_dispatch(
        &self,
        i: usize,
        spec_i: Option<usize>,
        is_own_instance: bool,
        instance: Instance,
    ) -> Result<StepDispatch, RunError> {
        let program = &*self.program;
        let adts = FrontAdts(program, i, &self.consts, &self.langs, &self.checked_bodies);
        let facts_row = program.function(i).ok_or_else(|| missing_row(i))?;
        let name = || facts_row.named();
        let malformed = |_| RunError::Build { function: name(), error: BuildError::Malformed { what: "an instance's arguments past the ground table" }, range: None };
        // A shim reader's `Err` (the instance's arguments past the ground table) is this step's
        // refusal, never "not this shim".
        let shim_refused = |error| RunError::Build { function: name(), error, range: None };
        if instance.item == VWT_ENUM_TAG_ITEM {
            let tag = VwtEnumTag::of(instance, self.ground.view())
                .ok_or_else(|| shim_refused(BuildError::Malformed { what: "invalid value witness enum tag instance" }))?;
            return Ok(StepDispatch {
                vwt_enum_tag: Some(tag), vtable_shim: None, reify: None, test_report: None,
                mono_outline: None, witness_body: None, coroutine: None, shim: None,
                closure: None, owner_args: List::EMPTY,
            });
        }
        // A closure's `Fn*` method instance (`[closure, (A..)]`, tabled as its owner): built
        // from the owner's body at the owner's arguments the closure's type holds.
        // A fn item's or fn pointer's `Fn*` method instance: a shim (fn_shim.rs).
        // One of a coroutine's three functions (`Future::poll`, the resume fn, `drop_in_place`,
        // each at `[coroutine]`; tabled as the block's owner): taken from the one build of that
        // coroutine instance (front2/coroutines.rs, `build_coroutines`).
        let vtable_shim = if is_own_instance {
            None
        } else {
            blaze_build::vtable_shim_of(instance, self.ground.view())
                .map(|target| vtable_shim_plan(&adts, target, &self.ground))
                .transpose()
                .map_err(shim_refused)?
        };
        let reify = if is_own_instance || vtable_shim.is_some() {
            None
        } else {
            blaze_build::reify_shim_of(instance, self.ground.view())
        };
        let test_report = if is_own_instance || vtable_shim.is_some() || reify.is_some() {
            None
        } else {
            blaze_build::test_report_shim_of(instance, self.ground.view())
        };
        let mono_outline = if is_own_instance || vtable_shim.is_some() || reify.is_some() || test_report.is_some() {
            None
        } else {
            blaze_build::mono_outline_of(instance, self.ground.view())
        };
        let witness_body = if is_own_instance || vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() {
            None
        } else {
            blaze_build::witness_body_of(instance, self.ground.view())
        };
        let coroutine = if is_own_instance || vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() || witness_body.is_some() {
            None
        } else {
            crate::front2::coroutines::part_of(&adts, instance, &self.ground)
        };
        let shim = if vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() || witness_body.is_some() || coroutine.is_some() {
            None
        } else {
            crate::fn_shim::fn_shim_for(&adts, instance, &self.ground, is_own_instance).map_err(shim_refused)?
        };
        let (closure, closure_owner_args) = if is_own_instance || vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() || witness_body.is_some() || shim.is_some() || coroutine.is_some() {
            (None, None)
        } else {
            let first = self.ground.view().list(instance.args).map_err(malformed)?.first().copied();
            let of = first.and_then(|t| blaze_build::closure_of(self.ground.view(), t));
            let which = [blaze_build::FnTrait::Fn, blaze_build::FnTrait::FnMut, blaze_build::FnTrait::FnOnce]
                .into_iter()
                .find(|&w| adts.fn_trait_method(w) == Some(instance.item));
            match (of, which) {
                (Some(of), Some(which)) => (Some((of.ordinal, which)), Some(of.owner_args)),
                (None, _) | (Some(_), None) => return Err(callee_refusal(program, name(), instance.args, instance, crate::callee_shown::CalleeGap::NotOwnInstance, self.ground.view())),
            }
        };
        let owner_args = if spec_i.is_some() {
            List::EMPTY
        } else if let Some(plan) = vtable_shim {
            plan.owner_args
        } else if let Some(target) = reify {
            target.args
        } else if test_report.is_some() || mono_outline.is_some() {
            List::EMPTY
        } else if let Some(target) = witness_body {
            target.erased_args
        } else {
            match shim {
                Some(s) => s.item.map_or(List::EMPTY, |(_, fn_args)| fn_args),
                None => match coroutine {
                    Some((of, _)) => of.owner_args,
                    None => closure_owner_args.unwrap_or(instance.args),
                },
            }
        };
        Ok(StepDispatch { vwt_enum_tag: None, vtable_shim, reify, test_report, mono_outline, witness_body, coroutine, shim, closure, owner_args })
    }

    #[inline(never)]
    fn pull_coro_constants(&mut self, missing: &[(ItemKey, List)]) -> Result<Option<ItemKey>, RunError> {
        let mut owner_args_buf = guard(CapVec::new(), self.alloc);
        for &(owner, owner_args_list) in missing {
            let Some(ci) = self.program.fn_index(owner) else {
                return Ok(Some(owner));
            };
            let owner_row = self.program.function(ci).ok_or_else(|| missing_row(ci))?;
            let (Some((obody, _)), Some(odone)) = (owner_row.body, self.checked_bodies.checked.get(ci).and_then(Option::as_ref)) else {
                continue;
            };
            owner_args_buf.0.clear();
            let args = self.ground
                .view()
                .list(owner_args_list)
                .map_err(|_| RunError::Build { function: owner_row.named(), error: BuildError::Malformed { what: "a coroutine owner's arguments past the ground table" }, range: None })?;
            with alloc = self.alloc { owner_args_buf.0.extend_from_slice(args) };
            let oview = obody.view(self.program.body_types(ci));
            let ofacts = FrontAdts(&*self.program, ci, &self.consts, &self.langs, &self.checked_bodies);
            crate::front2::const_at::needs_of(&oview, odone, &owner_args_buf.0, &mut self.ground, &ofacts, self.alloc, &mut self.const_needs)
                .map_err(|error| RunError::Build { function: owner_row.named(), error, range: None })?;
            if self.const_needs.is_empty() {
                continue;
            }
            let mut need_tys = guard(CapVec::new(), self.alloc);
            with alloc = self.alloc {
                for (_, a) in self.const_needs.iter() {
                    need_tys.0.extend_from_slice(a);
                }
            }
            need_tys.0.sort_unstable();
            dedup_sorted(&mut need_tys.0);
            let mut laid_for_const = None;
            if !need_tys.0.is_empty() {
                let ofacts = FrontAdts(&*self.program, ci, &self.consts, &self.langs, &self.checked_bodies);
                let coro_roots = crate::front2::coroutine_needs::referenced_coroutines(&mut self.ground, &need_tys.0, &ofacts, self.alloc)
                    .map_err(|error| RunError::Build { function: owner_row.named(), error, range: None })?;
                if !coro_roots.is_empty() {
                    match lay_states::lay_only(&*self.program, &self.consts, &self.langs, &mut self.checked_bodies, &self.query_cache, &mut self.ground, &mut self.layouts, ci, &coro_roots, self.alloc)? {
                        lay_states::LaidOnly::Done(recorded) => laid_for_const = Some(recorded),
                        lay_states::LaidOnly::Unchecked(u) => return Ok(Some(u)),
                    }
                }
            }
            let pull_res = crate::front2::const_at::pull(
                &mut *self.program,
                &mut self.const_needs,
                self.ground.view(),
                &mut self.checked_bodies.const_at,
                crate::front2::const_at::BuildFacts::new(&self.checked_bodies.closures, &self.checked_bodies.coroutines),
            );
            if let Some(laid) = laid_for_const {
                lay_states::forget_laid_in(&self.checked_bodies.coroutines, &laid, self.ground.view());
            }
            if let Err(refusal) = pull_res {
                let item = refusal.need.item();
                let path = self.program.item_named(item);
                let function = self.program.function(ci).ok_or_else(|| missing_row(ci))?.named();
                return Err(RunError::ConstAt { function, refusal, path });
            }
        }
        Ok(None)
    }

    #[inline(never)]
    fn lay_and_build_coro_roots(&mut self, i: usize, roots: &[blaze_build::CoroutineOf]) -> Result<Option<ItemKey>, RunError> {
        let mut rounds = 0usize;
        loop {
            let laid = lay_states::lay_and_build(&*self.program, &self.consts, &self.langs, &mut self.checked_bodies, &self.query_cache, &mut self.ground, &mut self.layouts, &mut self.coroutine_stash, i, roots, false, self.alloc, self.alloc);
            match laid {
                Ok(lay_states::Lay::Done) => return Ok(None),
                Ok(lay_states::Lay::Unchecked(owner)) => return Ok(Some(owner)),
                Ok(lay_states::Lay::PullConstants(missing)) => {
                    rounds += 1;
                    if rounds > crate::front2::coroutine_needs::MOST_HELD {
                        let error = BuildError::UnsupportedSig { what: "an instance whose coroutine states needed more than 4096 constant pull rounds" };
                        return Err(RunError::Build { function: self.program.function(i).ok_or_else(|| missing_row(i))?.named(), error, range: None });
                    }
                    if let Some(owner) = self.pull_coro_constants(&missing)? {
                        return Ok(Some(owner));
                    }
                }
                Err(e) => return Err(e),
            }
        }
    }

    #[inline(never)]
    fn prepare_step_coroutines(
        &mut self,
        i: usize,
        instance: Instance,
        dispatch: &StepDispatch,
        has_builtin_row: bool,
    ) -> Result<CoroPrep, RunError> {
        if dispatch.vwt_enum_tag.is_some() {
            return Ok(CoroPrep::Ready(None));
        }
        // A coroutine's function: its instance is built once for all three (here, when no
        // body asked for its state before), and this slot takes its own.
        if let Some((of, part)) = dispatch.coroutine {
            let has = self.coroutine_stash.iter().any(|b| b.owner == of.owner && b.ordinal == of.ordinal && b.args.as_slice() == self.args.as_slice());
            if !has {
                // Its state laid out from types, with every state it holds, and each built
                // into its state (run/lay_states.rs).
                match self.lay_and_build_coro_roots(i, &[of]) {
                    Ok(None) => {}
                    Ok(Some(owner)) => {
                        filed(&mut self.survey, lay_states::unchecked_owner(&*self.program, i, owner))?;
                        return Ok(CoroPrep::FiledContinue);
                    }
                    Err(e) => return Ok(CoroPrep::Refused(e)),
                }
            }
            let taken = self.coroutine_stash.iter_mut()
                .find(|b| b.owner == of.owner && b.ordinal == of.ordinal && b.args.as_slice() == self.args.as_slice())
                .and_then(|b| b.parts.get_mut(part.index()))
                .and_then(Option::take);
            let Some(taken) = taken else {
                let error = BuildError::Malformed { what: "a coroutine's function its instance's build did not leave (asked for twice, or never made)" };
                filed(&mut self.survey, RunError::Build { function: self.program.function(i).ok_or_else(|| missing_row(i))?.named(), error, range: None })?;
                return Ok(CoroPrep::FiledContinue);
            };
            return Ok(CoroPrep::Ready(Some(taken)));
        }
        // The states this instance's own types hold, laid out from types and each coroutine
        // built into its state BEFORE this build (run/lay_states.rs): the build never meets a
        // state not laid. A coroutine's own function was built with its coroutine; a shim has
        // no body of its own.
        let include_body = dispatch.shim.is_none() && dispatch.vtable_shim.is_none() && dispatch.test_report.is_none() && !has_builtin_row;
        let extra_args = (instance.args != dispatch.owner_args).then_some(instance.args);
        let roots = {
            let adts = FrontAdts(&*self.program, i, &self.consts, &self.langs, &self.checked_bodies);
            match lay_states::roots_of_instance(&*self.program, &self.checked_bodies, &adts, i, &self.args, extra_args, include_body, &mut self.ground, self.alloc) {
                Ok(roots) => roots,
                Err(e) => return Ok(CoroPrep::Refused(e)),
            }
        };
        if !roots.is_empty() {
            match self.lay_and_build_coro_roots(i, &roots) {
                Ok(None) => {}
                Ok(Some(owner)) => {
                    filed(&mut self.survey, lay_states::unchecked_owner(&*self.program, i, owner))?;
                    return Ok(CoroPrep::FiledContinue);
                }
                Err(e) => return Ok(CoroPrep::Refused(e)),
            }
        }
        Ok(CoroPrep::Ready(None))
    }

    #[inline(never)]
    fn build_step_body(
        &mut self,
        i: usize,
        from_coroutine: Option<BuiltLir>,
        dispatch: &StepDispatch,
        ctor_row: Option<u32>,
        clone_row: Option<(ItemKey, crate::clone_shim::ClonePlan, usize)>,
        from_row: Option<crate::clone_shim::LanguageFrom>,
        fn_ptr_row: Option<crate::clone_shim::LanguageFnPtr>,
        done: Option<&Checked<'static>>,
        records: Option<&crate::code_records::RecordRun<'_>>,
    ) -> Result<BuiltLir, RunError> {
        let program = &*self.program;
        let adts = FrontAdts(program, i, &self.consts, &self.langs, &self.checked_bodies);
        let recorded = records.map(|run| {
            run.reads.clear();
            crate::code_records::reads::Recorded::new(&adts, &run.reads)
        });
        let world: &dyn Adts = match &recorded {
            Some(it) => it,
            None => &adts,
        };
        let function = program.function(i).ok_or_else(|| missing_row(i))?;
        let signature = || program.sig(i).ok_or_else(|| missing_row(i));
        let mut subst = Subst { args: &self.args, ground: &mut self.ground, scratch: self.alloc };
        let g = Global;
        // `drop_in_place::<T>` is built as `T`'s drop glue, never from its written body.
        let res = if let Some(tag) = dispatch.vwt_enum_tag {
            tag.build(g)
        } else if let Some(taken) = from_coroutine {
            Ok(taken)
        } else if let Some(s) = dispatch.shim {
            match s.item {
                Some(_) => blaze_build::build_fn_shim(s.callee, s.tuple, s.which, Some(&signature()?), &mut subst, world, g),
                None => blaze_build::build_fn_shim(s.callee, s.tuple, s.which, None, &mut subst, world, g),
            }
        } else if dispatch.vtable_shim.is_some() || dispatch.reify.is_some() || dispatch.test_report.is_some() || clone_row.is_some() || from_row.is_some() || fn_ptr_row.is_some() {
            if let Some(plan) = dispatch.vtable_shim {
                let sig = if plan.needs_sig { Some(signature()?) } else { None };
                blaze_build::build_vtable_shim(plan.target, sig.as_ref(), &mut subst, world, g)
            } else if let Some(target) = dispatch.reify {
                blaze_build::build_reify_shim(target.item, &signature()?, &mut subst, world, g)
            } else if let Some(test_item) = dispatch.test_report {
                let report_fn = program.termination_report().ok_or(BuildError::NoLangFn { expr: None, name: "termination::report" });
                report_fn.and_then(|report_fn| {
                    let report_row = program.fn_index(report_fn).ok_or(BuildError::NoAbi { item: report_fn })?;
                    blaze_build::build_test_report_shim(test_item, &program.sig(i).ok_or(BuildError::NoAbi { item: test_item })?, report_fn, &program.sig(report_row).ok_or(BuildError::NoAbi { item: report_fn })?, &mut subst, world, g)
                })
            } else if let Some((clone, plan, _)) = clone_row {
                blaze_build::build_builtin_clone(clone, plan.bytes, &mut subst, world, g)
            } else if let Some(f) = from_row {
                blaze_build::build_builtin_from(f.from, &mut subst, world, g)
            } else if let Some(fp) = fn_ptr_row {
                blaze_build::build_builtin_fn_ptr(fp.item, &signature()?, &mut subst, world, g)
            } else {
                Err(BuildError::Malformed { what: "unreachable builtin row" })
            }
        } else if let Some(variant) = ctor_row {
            // The ctor's own instance (a shim of it was taken above): its fields in, its value out.
            blaze_build::build_ctor_fn(function.key, variant, &signature()?, &mut subst, world, g)
        } else if let Some(done) = done {
            let exec = published_exec(program, i, done)?;
            let view = &exec.body();
            let done = exec.checked();
            if let Some(target) = dispatch.mono_outline {
                blaze_build::build_mono_outline(view, done, &signature()?, target, &mut subst, world, g)
            } else if let Some(target) = dispatch.witness_body {
                blaze_build::build_witness_body(view, done, &signature()?, target.bounds(), &mut subst, world, g)
            } else if let Some((ordinal, which)) = dispatch.closure {
                blaze_build::build_closure(view, done, ordinal, which, &signature()?, &mut subst, world, g)
            } else if Some(function.key) == program.fn_lang(FnLang::DropInPlace) {
                blaze_build::build_drop_glue(view, done, &signature()?, &mut subst, world, g)
            } else {
                blaze_build::build(view, done, &signature()?, &mut subst, world, g)
            }
        } else {
            Err(BuildError::Malformed { what: "a row with no body built as other than a ctor or its shim" })
        };
        res.map_err(|error| map_step_build_error(program, i, error))
    }

    #[inline(never)]
    fn resolve_step_callees(
        &mut self,
        i: usize,
        world_of: usize,
        instance: Instance,
        refs: &[Instance],
        may_ask: bool,
        out: &mut StepTargets,
    ) -> Result<StepResolve, RunError> {
        let program = &*self.program;
        let adts = FrontAdts(program, i, &self.consts, &self.langs, &self.checked_bodies);
        let facts_row = program.function(i).ok_or_else(|| missing_row(i))?;
        let name = || facts_row.named();
        let mut broken = false;
        for &called in refs.iter() {
            // A fn item of a trait's method as an `Fn*` value: its Self resolved to the body
            // that runs, as a call is, before the shim is tabled (fn_item_resolve.rs).
            let called = match crate::fn_item_resolve::resolved_shim_self(program, &adts, i, called, &mut self.ground) {
                Ok(c) => c,
                Err(error) => {
                    let refusal = note_refusal(program, &self.ground, name(), called, error);
                    if may_ask && asks_again(&refusal) {
                        return Ok(StepResolve::AskAgain);
                    }
                    push_unresolved_target(&mut self.survey, &mut self.reached, called, i, refusal, out, &mut broken)?;
                    continue;
                }
            };
            // A closure's `Fn*` method: no impl to select; the instance is the closure's own,
            // tabled as its owner (the loop above builds it from the owner's body).
            // A fn item's or fn pointer's: the shim, tabled as fn_shim.rs says.
            // A coroutine's own function (its `Future::poll`, its resume fn, its drop): no impl
            // to select; tabled as the block's owner (front2/coroutines.rs).
            // A builtin `Clone::clone` (a tuple's, a closure's, a fn item's or pointer's): built,
            // tabled at the trait's `clone` row, its `Self: Copy` asked here (clone_shim.rs).
            // The language's owner of `called`, or the refusal of a shim reader (its arguments
            // past the ground table: a `NoteError::Build`).
            let owned = match self.clones.owner_non_adt(program, &adts, world_of, called, &mut self.ground, self.alloc) {
                Some(Ok(c)) => Ok(Some(c)),
                Some(Err(e)) => Err(e),
                None => language_owner(program, &adts, called, &mut self.ground).map_err(crate::clone_shim::NoteError::Build),
            };
            let tabled_as = match owned {
                Ok(c) => c,
                Err(e) => {
                    let refusal = note_refusal(program, &self.ground, name(), called, e);
                    if may_ask && asks_again(&refusal) {
                        return Ok(StepResolve::AskAgain);
                    }
                    push_unresolved_target(&mut self.survey, &mut self.reached, called, i, refusal, out, &mut broken)?;
                    continue;
                }
            };
            if let Some(c) = tabled_as {
                match instance_key_with(program, self.checked_bodies.checked, &self.clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, called, &mut self.ground, &adts, self.alloc) {
                    Ok(key) => {
                        out.via.push(Via::Slot);
                        out.targets.push(Target::Slot(self.reached.slot(called, c, key)?));
                    }
                    Err(e) if may_ask && asks_again(&e) => return Ok(StepResolve::AskAgain),
                    Err(e) => push_unresolved_target(&mut self.survey, &mut self.reached, called, i, e, out, &mut broken)?,
                }
                continue;
            }
            // A trait's fn runs as the selected impl's. A ctor is no trait's fn: it runs as
            // itself, and nothing is selected, so a caller with no body of its own (the `Fn*`
            // shim of a ctor's fn item, tabled at the ctor's bodiless row) asks no world.
            let is_ctor = program.fn_index(called.item).and_then(|c| program.function(c)).is_some_and(|f| f.kind == FnKind::Ctor);
            let is_lang_clone_from = match crate::clone_shim::language_clone_from_unconditional(program, called, &self.ground) {
                Ok(from) => from.is_some(),
                Err(error) => {
                    let refusal = RunError::Build { function: name(), error, range: None };
                    push_unresolved_target(&mut self.survey, &mut self.reached, called, i, refusal, out, &mut broken)?;
                    continue;
                }
            };
            let selected = match is_ctor || is_lang_clone_from {
                true => Ok((called.item, called.args)),
                false => program.resolve(world_of, called.item, called.args, &mut self.ground),
            };
            let (item, resolved) = match selected {
                Ok(r) => r,
                Err(blaze_typeck::ResolveError::Missing(_)) if may_ask => return Ok(StepResolve::AskAgain),
                Err(blaze_typeck::ResolveError::NoImpl { trait_, item: err_item }) => {
                    match self.clones.owner_adt(program, &adts, world_of, called, trait_, &mut self.ground, self.alloc) {
                        Some(Ok(c)) => {
                            match instance_key_with(program, self.checked_bodies.checked, &self.clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, called, &mut self.ground, &adts, self.alloc) {
                                Ok(key) => {
                                    out.via.push(Via::Slot);
                                    out.targets.push(Target::Slot(self.reached.slot(called, c, key)?));
                                }
                                Err(e) if may_ask && asks_again(&e) => return Ok(StepResolve::AskAgain),
                                Err(e) => push_unresolved_target(&mut self.survey, &mut self.reached, called, i, e, out, &mut broken)?,
                            }
                            continue;
                        }
                        Some(Err(e)) => {
                            let refusal = note_refusal(program, &self.ground, name(), called, e);
                            if may_ask && asks_again(&refusal) {
                                return Ok(StepResolve::AskAgain);
                            }
                            push_unresolved_target(&mut self.survey, &mut self.reached, called, i, refusal, out, &mut broken)?;
                            continue;
                        }
                        None => match crate::clone_shim::language_auto_struct_method_adt(program, world_of, called, trait_, &mut self.ground) {
                            Ok(Some((hook_item, hook_args))) => (hook_item, hook_args),
                            Ok(None) => {
                                let refusal = resolve_refusal(program, &adts, &mut self.ground, name(), called, blaze_typeck::ResolveError::NoImpl { trait_, item: err_item });
                                push_unresolved_target(&mut self.survey, &mut self.reached, called, i, refusal, out, &mut broken)?;
                                continue;
                            }
                            Err(blaze_typeck::ResolveError::Missing(_)) if may_ask => return Ok(StepResolve::AskAgain),
                            Err(error) => {
                                let refusal = resolve_refusal(program, &adts, &mut self.ground, name(), called, error);
                                push_unresolved_target(&mut self.survey, &mut self.reached, called, i, refusal, out, &mut broken)?;
                                continue;
                            }
                        },
                    }
                }
                Err(error) => {
                    let refusal = resolve_refusal(program, &adts, &mut self.ground, name(), called, error);
                    push_unresolved_target(&mut self.survey, &mut self.reached, called, i, refusal, out, &mut broken)?;
                    continue;
                }
            };
            let callee = Instance { item, args: resolved };
            let Some(c) = program.fn_index(callee.item) else {
                let refusal = callee_refusal(program, name(), instance.args, callee, crate::callee_shown::CalleeGap::NotTabled, self.ground.view());
                push_unresolved_target(&mut self.survey, &mut self.reached, callee, i, refusal, out, &mut broken)?;
                continue;
            };
            let target = program.function(c).ok_or_else(|| missing_row(c))?;
            // A ctor is built as its fn (blaze-build ctor_fn.rs), as a body is.
            if target.body.is_some() || target.kind == FnKind::Ctor {
                // A key the callee cannot have (a projection not normalized) refuses this caller.
                let key = match instance_key_with(program, self.checked_bodies.checked, &self.clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, callee, &mut self.ground, &adts, self.alloc) {
                    Ok(k) => k,
                    Err(e) if may_ask && asks_again(&e) => return Ok(StepResolve::AskAgain),
                    Err(e) => {
                        push_unresolved_target(&mut self.survey, &mut self.reached, callee, i, e, out, &mut broken)?;
                        continue;
                    }
                };
                out.via.push(Via::Slot);
                out.targets.push(Target::Slot(self.reached.slot(callee, c, key)?));
            } else if target.kind == FnKind::Foreign && target.symbol == UNWIND_RAISE && self.survey.stubs.is_some() {
                // D91: the raise is a stub of its own that stops the run (a survey, which runs
                // nothing, keeps the outside symbol below).
                let slot = self.reached.unresolved(callee, i, RunError::UnwindRaised { function: name() })?;
                out.via.push(Via::Slot);
                out.targets.push(Target::Slot(slot));
            } else if target.kind == FnKind::Foreign {
                out.via.push(Via::Address);
                out.targets.push(Target::Symbol(target.symbol.into()));
            } else {
                let refusal = callee_refusal(program, name(), instance.args, callee, crate::callee_shown::CalleeGap::NoBody, self.ground.view());
                push_unresolved_target(&mut self.survey, &mut self.reached, callee, i, refusal, out, &mut broken)?;
            }
        }
        Ok(if broken { StepResolve::Broken } else { StepResolve::Done })
    }

    #[inline(never)]
    fn resolve_step_vtables(
        &mut self,
        i: usize,
        caller_args: List,
        vtables: &[VtableRef],
        may_ask: bool,
        out: &mut StepTargets,
    ) -> Result<StepResolve, RunError> {
        let program = &*self.program;
        let adts = FrontAdts(program, i, &self.consts, &self.langs, &self.checked_bodies);
        let facts_row = program.function(i).ok_or_else(|| missing_row(i))?;
        let name = || facts_row.named();
        let checked = self.checked_bodies.checked;
        let clones = &self.clones;
        let alloc = self.alloc;
        let key_of = |program: &P, c: usize, instance: Instance, ground: &mut PortableTys<'_>, facts: &dyn LayoutFacts| {
            instance_key_with(program, checked, clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, instance, ground, facts, alloc)
        };
        let mut broken = false;
        for &want in vtables.iter() {
            let made = build_vtable_in_tables(program, &adts, i, &name, caller_args, want, &mut self.tables, &mut self.reached, &mut self.ground, &mut self.layouts, &key_of, alloc);
            match made {
                Ok(n) => out.table_of.push(n),
                Err(e) if may_ask && asks_again(&e) => return Ok(StepResolve::AskAgain),
                Err(e) => {
                    filed(&mut self.survey, e)?;
                    broken = true;
                }
            }
        }
        Ok(if broken { StepResolve::Broken } else { StepResolve::Done })
    }

    #[inline(never)]
    fn write_step_code_record(
        &mut self,
        i: usize,
        run: &mut crate::code_records::RecordRun<'_>,
        parts: crate::code_records::KeyParts,
        key: crate::code_records::CodeKey,
        built: &BuiltLir,
        out: &StepTargets,
    ) -> Result<(), RunError> {
        let program = &*self.program;
        let alloc = self.alloc;
        let facts_row = program.function(i).ok_or_else(|| missing_row(i))?;
        let name = || facts_row.named();
        let fail = |error| RunError::CodeRecord { function: name(), error };
        let sym = |e| fail(CodeRecordError::Symbol(e));
        // Each instance the record reaches by slot: its tabled fn and its name.
        let mut reaches = guard(CapVec::new(), alloc);
        let name_of = |n: u32, reaches: &mut CapVec<(ItemKey, Covariant<'static, CapVec<u8>>)>| -> Result<blaze_code::record::Symbol, RunError> {
            let slot = usize::try_from(n).map_err(|_| RunError::Place(PlaceError::NoEntry { slot: n }))?;
            let callee = self.reached.instances.get(slot).ok_or(RunError::Place(PlaceError::NoEntry { slot: n }))?;
            let row = self.reached.tabled_at(slot)?;
            let tabled = program.function(row).ok_or_else(|| missing_row(row))?.key;
            let mut bytes = Covariant::new(CapVec::new(), alloc);
            with alloc = alloc {
                encode_instance_into(callee.item, callee.args, self.ground.view(), &mut bytes)
            }.map_err(sym)?;
            let symbol = fn_symbol_of_name(&bytes);
            with alloc = alloc { reaches.push((tabled, bytes)) };
            Ok(symbol)
        };
        let mut funcs = with alloc = alloc { Covariant::new(CapVec::with_capacity(out.targets.len()), alloc) };
        for target in out.targets.iter() {
            let callee = match target {
                Target::Slot(n) => Callee::Symbol(name_of(*n, &mut reaches.0)?),
                Target::Symbol(c_name) => Callee::C(&**c_name),
                // A stub's words (crate::stub) are in a stub's own body only, never a built one's.
                Target::Stops | Target::Stop => {
                    return Err(RunError::Build { function: name(), error: BuildError::Malformed { what: "a stub's word among a built body's targets" }, range: None });
                }
            };
            with alloc = alloc { funcs.push(callee); }
        }
        // The methods and drop glue of each vtable the body names, and of the tables above
        // it, by a work list.
        let mut todo = guard(with alloc = alloc { CapVec::from_slice(&out.table_of) }, alloc);
        let mut seen = guard(Set::new(), alloc);
        while let Some(t) = todo.0.pop() {
            if !(with alloc = alloc { seen.0.insert(t) }) {
                continue;
            }
            let image = usize::try_from(t).ok().and_then(|index| self.tables.images.get(index))
                .ok_or(RunError::Place(PlaceError::NoVtable { table: t }))?;
            for &(_, word) in image.words.iter() {
                match word {
                    VtableWord::Slot(n) => {
                        name_of(n, &mut reaches.0)?;
                    }
                    VtableWord::Table(above) => with alloc = alloc { todo.0.push(above) },
                }
            }
        }
        let mut vtables = guard(with alloc = alloc { CapVec::with_capacity(built.vtables.len()) }, alloc);
        for &table in built.vtables.iter() {
            let symbol = vtable_symbol(table, self.ground.view(), alloc).map_err(sym)?;
            with alloc = alloc { vtables.0.push(symbol) };
        }
        // The soft-float routines after the instance's own references, as run/make_one.rs
        // binds them: `make_entry` declares those the emitter says the record calls.
        let routines = with alloc = alloc { self.bound.bind(&mut funcs) }.map_err(fail)?;
        let mut c_statics = guard(CapVec::new(), alloc);
        for &s in built.statics.iter() {
            if let Some(c) = program.foreign_static(s) {
                let weak = program.static_item(s).is_some_and(|st| st.extern_weak);
                with alloc = alloc { c_statics.0.push(crate::code_records::ForeignStatic { item: s, name: c, weak }) };
            }
        }
        if run.seen.is_none() {
            // The instance each call runs is part of what the entry read: a trait's fn selected
            // to an impl (the front end's `resolve`, asked again when the entry is found).
            for &called in built.refs.iter() {
                let resolved = program.resolve(i, called.item, called.args, &mut self.ground);
                run.reads.ask_resolve(called, resolved, self.ground.view(), alloc);
            }
        }
        let names = InstanceNames { funcs: &funcs, statics: &built.statics, c_statics: &c_statics.0, vtables: &vtables.0, tls: &built.thread_locals };
        finish_code_record(run, parts, key, &name, built.func.verified(), &names, routines, &reaches.0, &built.vtables, &mut self.ground, alloc)
    }

    #[inline(never)]
    fn emit_code_and_tls(
        &mut self,
        i: usize,
        func: blaze_lir::Verified<'_>,
        via: &[Via],
        places: &blaze_emit::RoutinePlaces,
        thread_locals: &[ItemKey],
    ) -> Result<Option<EmittedCode>, RunError> {
        let g = Global;
        let program = &*self.program;
        let facts_row = program.function(i).ok_or_else(|| missing_row(i))?;
        let function_name = || facts_row.named();
        let mut code = Code::new_in(g);
        if let Err(error) = blaze_emit::emit_with_routines(func, via, places, isa(), &mut code) {
            let refusal = match error {
                blaze_emit::EmitError::Legalize(blaze_lir::legalize::LegalizeError::NoRoutine(routine)) => RunError::CodeRecord {
                    function: function_name(),
                    error: crate::code_records::CodeRecordError::Routine(crate::front2::builtins_shim::BuiltinsRefused { routine, why: self.builtins.found(routine) }),
                },
                error => RunError::Emit { function: function_name(), error },
            };
            filed(&mut self.survey, refusal)?;
            return Ok(None);
        }
        let mut tls_at = Vec::with_capacity_in(thread_locals.len(), g);
        for &key in thread_locals.iter() {
            let index = match self.tls_vars.as_mut() {
                Some(vars) => vars.index_of(key)?,
                None => self.tls_rows,
            };
            if index >= self.tls_rows {
                return Err(RunError::Build {
                    function: function_name(),
                    error: BuildError::Malformed { what: "a thread-local the program's descriptor has no row for" },
                    range: None,
                });
            }
            tls_at.push(index);
        }
        Ok(Some(EmittedCode { code, tls_at }))
    }

    #[inline(never)]
    fn emit_step_body(&mut self, i: usize, built: &BuiltLir, mut out: StepTargets) -> Result<Option<Body>, RunError> {
        // The soft-float routines, bound as the record walk binds them (run/make_one.rs,
        // front2/builtins_shim.rs `Bound::bind`): a function that legalizes gets one reference
        // place per found routine after its own, each the routine's instance's slot; legalize
        // turns an `f128` operation into a call there. A routine whose fn no row tables (the
        // program reaches its exports beside the roots, program.rs `make_from`, unless a
        // survey's `Within` leaves its crate out) stays unbound, and its operation is refused
        // naming why.
        let mut places = blaze_emit::RoutinePlaces::NONE;
        if !matches!(blaze_lir::legalize::needed(&built.func.view()), Ok(false)) {
            let program = &*self.program;
            let adts = FrontAdts(program, i, &self.consts, &self.langs, &self.checked_bodies);
            for (index, r) in blaze_lir::legalize::SoftFloat::ALL.into_iter().enumerate() {
                let Some(k) = self.builtins.lib(r).map(crate::front2::keys::checker_of) else { continue };
                let cached = self.routine_slots.get_mut(index).ok_or(RunError::OneBody {
                    key: k,
                    why: "the soft-float routine has no slot in the routine table",
                })?;
                let slot = match *cached {
                    Some(s) => s,
                    None => {
                        let Some(c) = program.fn_index(k) else { continue };
                        let routine = Instance { item: k, args: List::EMPTY };
                        let key = instance_key_with(program, self.checked_bodies.checked, &self.clones, program.code_of(c).ok_or_else(|| missing_row(c))?, c, routine, &mut self.ground, &adts, self.alloc)?;
                        let s = self.reached.slot(routine, c, key)?;
                        *cached = Some(s);
                        s
                    }
                };
                let place = u32::try_from(out.via.len()).map_err(|_| RunError::TooManyInstances)?;
                places.bind(r, place);
                out.via.push(Via::Slot);
                out.targets.push(Target::Slot(slot));
            }
        }
        let Some(EmittedCode { code, tls_at }) = self.emit_code_and_tls(i, built.func.verified(), &out.via, &places, &built.thread_locals)? else {
            return Ok(None);
        };
        let positions = match place::resolve_positions(&code, &|item, site| self.program.source_position(ItemKey(item), site)) {
            Ok(positions) => positions,
            Err(error) => {
                filed(&mut self.survey, RunError::Place(PlaceError::Position(error)))?;
                return Ok(None);
            }
        };
        // A static an `extern` block declares is its C symbol's address (the seam's
        // `foreign_static`), any other the static image's.
        let mut statics_at = Vec::with_capacity_in(built.statics.len(), Global);
        for &s in built.statics.iter() {
            statics_at.push(match self.program.foreign_static(s) {
                Some(c) => crate::place::StaticAt::Symbol(c.into()),
                None => crate::place::StaticAt::Image(s),
            });
        }
        Ok(Some(Body { code, targets: out.targets, statics: statics_at, tls: tls_at, vtables: out.table_of, positions }))
    }

    #[inline(never)]
    fn emit_tls_helpers(&mut self, main: usize) -> Result<(Option<u32>, Option<u32>), RunError> {
        // The thread-locals' getter and ender (THREADS.md D2), once each, in the two slots after
        // every instance; each calls its imports directly. The ender is the key's destructor:
        // `ran_built` gives its thunk to `tls_index::create_key`.
        if self.tls_vars.is_none() {
            return Ok((None, None));
        }
        let g = Global;
        let program = &*self.program;
        let facts_row = program.function(main).ok_or_else(|| missing_row(main))?;
        let main_name = || facts_row.named();
        let getter = tls::index::getter(g)
            .map_err(|error| RunError::Build { function: main_name(), error: BuildError::Lir(error), range: None })?;
        let ender = tls::index::ender(g)
            .map_err(|error| RunError::Build { function: main_name(), error: BuildError::Lir(error), range: None })?;
        for (func, imports) in [(&getter, tls::index::GETTER_IMPORTS.as_slice()), (&ender, tls::index::ENDER_IMPORTS.as_slice())] {
            let mut via = Vec::with_capacity_in(imports.len(), g);
            let mut targets = Vec::with_capacity_in(imports.len(), g);
            for name in imports {
                via.push(Via::Address);
                targets.push(Target::Symbol((*name).into()));
            }
            let mut code = Code::new_in(g);
            blaze_emit::emit(func.verified(), &via, isa(), &mut code).map_err(|error| RunError::Emit { function: main_name(), error })?;
            self.bodies.push(Body {
                code,
                targets,
                statics: Vec::new_in(g),
                tls: Vec::new_in(g),
                vtables: Vec::new_in(g),
                positions: Vec::new_in(g),
            });
        }
        let ender = u32::try_from(self.bodies.len() - 1).map_err(|_| RunError::TooManyInstances)?;
        Ok((Some(ender - 1), Some(ender)))
    }

    #[inline(never)]
    fn finalize_built(mut self, start: Start, mut counts: Option<&mut SurveyCounts>) -> Result<Option<Built>, RunError> {
        // The stub build: the last slot's stub, as the loop's top makes each slot's before it; then
        // every slot has its body (the getter's slot comes after them).
        if let Some(stubs) = self.survey.stubs.as_ref() {
            let slots = self.reached.instances.len();
            if self.bodies.len() + 1 == slots {
                let tabled = self.reached.tabled_at(slots - 1)?;
                self.bodies.push(stubs.body(slots - 1).ok_or_else(|| with_name(&*self.program, tabled, unstubbed))?);
            }
            if self.bodies.len() != slots {
                let row = self.reached.tabled_at(self.bodies.len())?;
                return Err(unstubbed(self.program.function(row).ok_or_else(|| missing_row(row))?.named()));
            }
        }
        if let Some(counts) = counts.as_deref_mut() {
            counts.built = self.bodies.len();
            counts.tried = self.reached.instances.len();
            let mut met = guard(Set::new(), self.alloc);
            with alloc = self.alloc {
                for instance in &self.reached.instances {
                    met.0.insert(instance.item);
                }
            }
            for c in 0..self.program.fn_count() {
                let f = self.program.function(c).ok_or_else(|| missing_row(c))?;
                if f.body.is_some() && matches!(self.checked_bodies.checked.get(c), Some(Some(_))) && is_generic_fn(&*self.program, c)? && !met.0.contains(&f.key) {
                    counts.no_instance.push(format!("{}", f.named()).into_boxed_str());
                }
            }
            counts.no_instance.sort_unstable();
        }
        // A survey with no entry makes no image: its counts are the answer.
        let Some(main) = self.entry else { return Ok(None) };
        let g = Global;
        // A build that runs: each fn a static points at gets its slot (a stub's when the walk did
        // not reach it), before the getter's slot.
        let static_fns = match (self.image.as_ref(), self.survey.stubs.as_mut()) {
            (Some(image), Some(stubs)) => static_fn_slots(image, &self.reached.by_key, &self.foreign_static_fns, stubs, &mut self.bodies)?,
            (None, None) | (None, Some(_)) | (Some(_), None) => global_slots(),
        };
        let (getter, ender) = self.emit_tls_helpers(main)?;
        let main_name = self.program.function(main).ok_or_else(|| missing_row(main))?.named();
        // Each slot's function path, by slot, for a trap's line (crate::trap): a reached
        // instance's fn path (slot `n` is `reached.tabled[n]`'s); after them a static's fn stub
        // ([`static_fn_slots`]) and the thread-locals' getter.
        let mut paths = Vec::with_capacity_in(self.bodies.len(), g);
        for slot in 0..self.bodies.len() {
            paths.push(if slot < self.reached.instances.len() {
                let row = self.reached.tabled_at(slot)?;
                self.program.function(row).ok_or_else(|| missing_row(row))?.named().path
            } else if getter.is_some_and(|g| usize::try_from(g) == Ok(slot)) {
                "the thread-locals' getter (blaze's own)".into()
            } else if ender.is_some_and(|g| usize::try_from(g) == Ok(slot)) {
                "the thread-locals' ender (blaze's own)".into()
            } else {
                "a fn a static points to, reached by no call (its stub)".into()
            });
        }
        // `reached` counts every slot before the getter's, built or stubbed; only the stub build
        // has any refusal to list.
        let reached_count = u32::try_from(self.reached.instances.len()).map_err(|_| RunError::TooManyInstances)?;
        let refused = self.survey.stubs.map_or_else(|| Vec::new_in(g), |stubs| stubs.refused);
        Ok(Some(Built { bodies: self.bodies, vtables: self.tables.images, start, start_fn: main_name, image: self.image, getter, ender, refused, reached: reached_count, static_fns, static_vtables: self.static_vtables, paths }))
    }
}

fn build_from<P: FrontEnd>(
    program: &mut P,
    surveyed: Option<(&mut Vec<(Box<str>, Box<str>), Global>, &mut SurveyCounts)>,
    mut records: Option<&mut crate::code_records::RecordRun<'_>>,
    plan: BuildPlan,
    // The caller's, for the build's tables (ground types, layouts, closures, coroutines) and
    // each instance's scratch: none outlives the build.
    alloc: Alloc<'static>,
) -> Result<Option<Built>, RunError> {
    let BuildPlan { entry: entry_mode, stub_refusals, overflow, ub, panic } = plan;
    let (survey, counts) = match surveyed {
        Some((refused, counts)) => (Some(refused), Some(counts)),
        None => (None, None),
    };
    let g = Global;
    // Every build that runs has a stub table: a strict one for the raise's stop alone (D91). A
    // build runs when it is neither a survey nor a record walk (a record walk only writes
    // records and keeps no body, so it has no slots to stub).
    let stubs = (stub_refusals || (survey.is_none() && records.is_none())).then(|| Stubs { refused: Vec::new_in(g), slot: 0, last: None });
    let mut survey = Sink { survey, stubs, stub_refusals };
    let (entry, test_report_entry, start) = resolve_build_entry(&*program, entry_mode, survey.survey.is_some())?;
    let mut checked = program.check_all()?;
    let out = (|| -> Result<Option<Built>, RunError> {
        let program_mut = &mut *program;
        let program_ref = &*program_mut;
        let mut ground = PortableTys::new_in(alloc);
        let mut static_instances = guard(Map::new(), alloc);
        let mut eval_vtables = guard(Map::new(), alloc);
        // Validate every published pair before constant evaluation or coroutine
        // discovery can consume the same checked rows.
        let closures = ClosureTable::of(program_ref, &checked, alloc)?;
        let target = native_target(records.as_ref().map_or_else(isa, |run| run.builder.isa));
        let consts = with alloc = alloc {
            eval_consts(program_ref, target, &checked, &mut ground, &mut static_instances.0, &mut eval_vtables.0)
        }?;
        let langs = BackLangs::of(program_ref)?;
        // `Clone::clone` at a tuple, closure, fn item or fn pointer: built (clone_shim.rs).
        let clones = crate::clone_shim::Clones::of(program_ref, alloc).map_err(RunError::Lang)?;
        let (image, tls_vars) = static_image(program_ref, &consts, survey.survey.as_deref_mut())?;
        // The rows the descriptor holds: a thread-local first numbered past them has none.
        let tls_rows = tls_vars.as_ref().map_or(0, TlsVars::len);
        let builtins = program_ref.soft_float_routines(alloc);
        let bound = crate::front2::builtins_shim::Bound::new(builtins, &ground, alloc).map_err(|_| RunError::OneBody {
            // `Bound::new` fails only naming a found routine's instance, so one is found.
            key: blaze_lir::legalize::SoftFloat::ALL.into_iter().find_map(|r| builtins.lib(r).map(crate::front2::keys::checker_of)).unwrap_or(ItemKey(0)),
            why: "a compiler_builtins soft-float routine's instance name did not encode (front2/builtins_shim.rs `Bound::new`)",
        })?;
        let checked_bodies = Bodies {
            target,
            checked: &checked,
            closures,
            coroutines: crate::front2::coroutines::Coroutines::of(program_ref, &checked, alloc),
            const_at: crate::front2::const_at::ConstTable::new_in(Alloc::global()),
            overflow,
            ub,
            panic,
            alloc,
        };
        // Reserve at most one slot per materialized check row, even for a lazy front end.
        let fn_count = program_ref.fn_count().min(checked.len());
        let mut state = BuildState {
            program: program_mut,
            entry,
            consts,
            langs,
            clones,
            checked_bodies,
            ground,
            layouts: Layouts::with_target_layout_in(target, alloc),
            query_cache: core::cell::RefCell::new(make_one::QueryCache::new_in(alloc)),
            coroutine_stash: Vec::new_in(g),
            reached: Reached::new(fn_count, alloc),
            tables: Tables { refs: Vec::new_in(g), images: Vec::new_in(g) },
            builtins,
            bound,
            routine_slots: [None; blaze_lir::legalize::SoftFloat::ALL.len()],
            image,
            tls_vars,
            tls_rows,
            foreign_static_fns: Covariant::new(Map::new(), alloc),
            static_vtables: global_slots(),
            bodies: Vec::with_capacity_in(fn_count, g),
            args: Vec::new_in(g),
            const_needs: crate::front2::const_at::Needs::new_in(Alloc::global()),
            survey,
            at: 0,
            asked_rounds: (usize::MAX, 0),
            alloc,
        };
        if let Some(main) = entry {
            state.seed_entry_instance(main, test_report_entry)?;
        }
        if counts.is_some() {
            state.seed_survey_instances()?;
        }
        if state.survey.stubs.is_some() {
            state.seed_static_fns(&static_instances.0)?;
        }
        if let Some(caller_i) = entry {
            state.seed_static_vtables(caller_i, &eval_vtables.0)?;
        }
        while let Some(&instance) = state.reached.instances.get(state.at) {
            let orig_i = state.reached.tabled_at(state.at)?;
            state.at += 1;
            if let Some(stubs) = state.survey.stubs.as_mut() {
                if state.bodies.len() + 1 < state.at {
                    let prior = state.reached.tabled_at(state.at - 2)?;
                    state.bodies.push(stubs.body(state.at - 2).ok_or_else(|| with_name(&*state.program, prior, unstubbed))?);
                }
                if state.bodies.len() + 1 != state.at {
                    return Err(unstubbed(state.program.function(orig_i).ok_or_else(|| missing_row(orig_i))?.named()));
                }
                stubs.slot = state.at - 1;
                if let Some(refusal) = state.reached.refusal_of(state.at - 1) {
                    stubs.keep(refusal);
                    continue;
                }
            }
            let spec_i = if instance.args.len > 0 && instance.item == state.program.function(orig_i).ok_or_else(|| missing_row(orig_i))?.key {
                state.ground.view().list(instance.args).ok().and_then(|a| state.program.specialized_row(orig_i, a, state.ground.view()))
            } else {
                None
            };
            let i = spec_i.unwrap_or(orig_i);
            let is_own_instance = spec_i.is_some() || instance.item == state.program.function(i).ok_or_else(|| missing_row(i))?.key;
            let step_rows = (|| -> Result<_, RunError> {
                let program = &*state.program;
                let keyer = FrontAdts(program, entry.unwrap_or(0), &state.consts, &state.langs, &state.checked_bodies);
                let function = program.function(i).ok_or_else(|| missing_row(i))?;
                let ctor_row = match (function.kind, function.body) {
                    (FnKind::Ctor, None) => program.ctor_of(function.key).map(|(_, variant)| variant),
                    (FnKind::Ctor, Some(_))
                    | (FnKind::Free | FnKind::Impl(_) | FnKind::Trait(_) | FnKind::Foreign | FnKind::Const | FnKind::Static, _) => None,
                };
                // A shim reader's `Err` (the instance's arguments past the ground table) is this
                // step's refusal, never "not this shim".
                let shim_refused = |error| RunError::Build { function: function.named(), error, range: None };
                let clone_row = match function.body {
                    None => match state.clones.shim_of(instance, &state.ground).map_err(shim_refused)? {
                        Some(shim) => {
                            let (plan, caller) = state.clones.plan_of(shim).map_err(shim_refused)?;
                            Some((shim.clone, plan, caller))
                        }
                        None => None,
                    },
                    Some(_) => None,
                };
                let from_row = match function.body {
                    None if clone_row.is_none() => crate::clone_shim::language_from(program, instance, &state.ground).map_err(shim_refused)?,
                    None | Some(_) => None,
                };
                let fn_ptr_row = if is_own_instance && clone_row.is_none() && from_row.is_none() {
                    crate::clone_shim::language_fn_ptr(program, instance, &state.ground).map_err(shim_refused)?
                } else {
                    None
                };
                let is_test_report = blaze_build::test_report_shim_of(instance, state.ground.view()).is_some();
                let is_vtable_shim = !is_own_instance && blaze_build::vtable_shim_of(instance, state.ground.view()).is_some();
                let is_reify_shim = !is_own_instance && blaze_build::reify_shim_of(instance, state.ground.view()).is_some();
                let is_fn_shim = crate::fn_shim::fn_shim_for(&keyer, instance, &state.ground, is_own_instance).map_err(shim_refused)?.is_some();
                let has_builtin_row = clone_row.is_some() || from_row.is_some() || fn_ptr_row.is_some();
                let has_special_row = ctor_row.is_some() || has_builtin_row || is_test_report || is_vtable_shim || is_reify_shim || is_fn_shim || instance.item == VWT_ENUM_TAG_ITEM;
                let done = match (function.body, state.checked_bodies.checked.get(i).and_then(Option::as_ref)) {
                    (Some(_), Some(done)) => Some(done),
                    (None, _) | (Some(_), None) if has_special_row => None,
                    (None, _) | (Some(_), None) => {
                        return Ok(Err(callee_refusal(program, function.named(), instance.args, instance, crate::callee_shown::CalleeGap::NoBody, state.ground.view())));
                    }
                };
                Ok(Ok((ctor_row, clone_row, from_row, fn_ptr_row, has_builtin_row, has_special_row, done)))
            })();
            let (ctor_row, clone_row, from_row, fn_ptr_row, has_builtin_row, has_special_row, done) = match step_rows {
                Ok(Ok(rows)) => rows,
                Ok(Err(refusal)) => {
                    if state.survey.survey.is_some() {
                        filed(&mut state.survey, refusal)?;
                        continue;
                    }
                    return Err(refusal);
                }
                Err(e) => {
                    state.handle_step_refusal(i, e)?;
                    continue;
                }
            };
            let mut record_key = match records.as_deref() {
                None => None,
                Some(run) => Some(state.compute_record_key(i, instance, done, run)?),
            };
            if state.pull_instance_constants(i, spec_i, instance, is_own_instance, done.is_some())? {
                continue;
            }
            if state.program.function(i).ok_or_else(|| missing_row(i))?.body.is_none() && !has_special_row {
                return Err(callee_refusal(&*state.program, state.program.function(i).ok_or_else(|| missing_row(i))?.named(), instance.args, instance, crate::callee_shown::CalleeGap::NoBody, state.ground.view()));
            }
            if let Some(run) = records.as_deref_mut() {
                if state.try_reuse_code_record(i, run, &mut record_key)? {
                    continue;
                }
            }
            let dispatch = state.classify_step_dispatch(i, spec_i, is_own_instance, instance)?;
            state.args.clear();
            state.args.extend_from_slice(
                state.ground
                    .view()
                    .list(dispatch.owner_args)
                    .map_err(|_| with_name(&*state.program, i, |function| RunError::Build { function, error: BuildError::Malformed { what: "an instance's arguments past the ground table" }, range: None }))?,
            );
            let from_coroutine = match state.prepare_step_coroutines(i, instance, &dispatch, has_builtin_row)? {
                CoroPrep::Ready(taken) => taken,
                CoroPrep::FiledContinue => continue,
                CoroPrep::Refused(e) => {
                    state.handle_step_refusal(i, e)?;
                    continue;
                }
            };
            let built = match state.build_step_body(i, from_coroutine, &dispatch, ctor_row, clone_row, from_row, fn_ptr_row, done, records.as_deref()) {
                Ok(b) => b,
                Err(e) => {
                    state.handle_step_refusal(i, e)?;
                    continue;
                }
            };
            let mut step_out = StepTargets {
                via: Vec::with_capacity_in(built.refs.len(), g),
                targets: Vec::with_capacity_in(built.refs.len(), g),
                table_of: Vec::with_capacity_in(built.vtables.len(), g),
            };
            let world_of = clone_row.map_or(i, |(_, _, caller)| caller);
            let may_ask = state.asked_rounds.0 != state.at || state.asked_rounds.1 < crate::front2::check::MOST_ROUNDS;
            let resolved = match state.resolve_step_callees(i, world_of, instance, &built.refs, may_ask, &mut step_out)? {
                StepResolve::Done => state.resolve_step_vtables(i, instance.args, &built.vtables, may_ask, &mut step_out)?,
                StepResolve::AskAgain => StepResolve::AskAgain,
                StepResolve::Broken => StepResolve::Broken,
            };
            if resolved == StepResolve::AskAgain {
                // A coroutine's function was taken from its stash: put back for the step again.
                if let Some((of, part)) = dispatch.coroutine {
                    let saved = state.coroutine_stash.iter_mut()
                        .find(|b| b.owner == of.owner && b.ordinal == of.ordinal && b.args.as_slice() == state.args.as_slice())
                        .and_then(|b| b.parts.get_mut(part.index()))
                        .ok_or(RunError::OneBody { key: of.owner, why: "the coroutine part has no stash slot for retry" })?;
                    *saved = Some(built);
                }
                let rounds = if state.asked_rounds.0 == state.at { state.asked_rounds.1 } else { 0 };
                state.asked_rounds = match state.program.make_asked(i) {
                    Ok(true) => (state.at, rounds + 1),
                    // Nothing to make: the step once more, its `Missing` then filed as it is.
                    Ok(false) => (state.at, crate::front2::check::MOST_ROUNDS),
                    Err(made) => {
                        filed(&mut state.survey, made)?;
                        continue;
                    }
                };
                state.at -= 1;
                continue;
            }
            if resolved == StepResolve::Broken {
                continue;
            }
            if let (Some(run), Some((parts, key))) = (records.as_deref_mut(), record_key) {
                state.write_step_code_record(i, run, parts, key, &built, &step_out)?;
                continue;
            }
            if let Some(body) = state.emit_step_body(i, &built, step_out)? {
                state.bodies.push(body);
            }
        }
        if let Some(run) = records.as_deref_mut() {
            if let (Some(_), Some(main)) = (state.tls_vars.as_ref(), entry) {
                run.getter(alloc).map_err(|error| with_name(&*state.program, main, |function| RunError::CodeRecord { function, error }))?;
                run.ender(alloc).map_err(|error| with_name(&*state.program, main, |function| RunError::CodeRecord { function, error }))?;
            }
            return Ok(None);
        }
        state.finalize_built(start, counts)
    })();
    program.restore_checked(&mut checked);
    out
}

/// Each fn instance `image` points at (its `ImageTarget::Fn` words), sorted by key, with its
/// slot: the slot the walk built it in (`by_key`), else a slot of its own at the end of
/// `bodies` holding a stub with [`RunError::StaticFn`] (the image names it by key alone, so the
/// walk cannot build it: it stops the program only if called through the static).
fn static_fn_slots(
    image: &StaticImage<Global>,
    by_key: &Map<InstanceKey, u32>,
    foreign_fns: &Map<InstanceKey, Covariant<'_, CapString>>,
    stubs: &mut Stubs,
    bodies: &mut Vec<Body, Global>,
) -> Result<GlobalSlots<(InstanceKey, place::StaticFnPlace)>, RunError> {
    let mut out: GlobalSlots<(InstanceKey, place::StaticFnPlace)> = global_slots();
    let alloc = Alloc::global();
    let mut seen = guard(Set::new(), alloc);
    for r in image.relocs.iter() {
        let ImageTarget::Fn(key) = r.target else { continue };
        if !(with alloc = alloc { seen.0.insert(key) }) {
            continue;
        }
        let dest = if let Some(sym) = foreign_fns.get(&key) {
            place::StaticFnPlace::Symbol(sym.as_str().into())
        } else {
            let slot = match by_key.get(&key) {
                Some(&slot) => slot,
                None => {
                    let slot = bodies.len();
                    // StaticImage::new lays roots out in key order, so offsets are
                    // nondecreasing. Take the last equal offset past any empty roots.
                    let end = image.statics.partition_point(|s| s.1 <= r.at);
                    let static_ = end.checked_sub(1).and_then(|i| image.statics.get(i)).map(|s| s.0);
                    stubs.slot = slot;
                    stubs.keep(RunError::StaticFn { static_, key });
                    bodies.push(stubs.body(slot).ok_or(RunError::TooManyInstances)?);
                    u32::try_from(slot).map_err(|_| RunError::TooManyInstances)?
                }
            };
            place::StaticFnPlace::Slot(slot)
        };
        with alloc = alloc { out.push((key, dest)) };
    }
    // Assign stub slots in relocation order before sorting the lookup table.
    out.sort_unstable_by_key(|f| f.0);
    Ok(out)
}

#[cfg(test)]
#[test]
fn static_fn_slots_sort_unique_keys_after_assigning_stubs_in_relocation_order() {
    use blaze_build::data::ImageReloc;
    use crate::place::StaticFnPlace::{Slot, Symbol};

    let key = |n: u8| InstanceKey(ContentId([n; 32]));
    let word = |at, n| ImageReloc { at, target: ImageTarget::Fn(key(n)), addend: 0 };
    let image = StaticImage {
        bytes: [0u8; 40].to_vec_in(Global),
        align: 3,
        relocs: [word(0, 3), word(8, 2), word(16, 1), word(24, 3), word(32, 2)].to_vec_in(Global),
        statics: [(ItemKey(1), 0), (ItemKey(2), 16), (ItemKey(3), 16)].to_vec_in(Global),
    };
    let alloc = Alloc::global();
    let reached = guard(Map::new(), alloc);
    let mut foreign = guard(Map::new(), alloc);
    let name = with alloc = alloc { CapString::from_str("external") };
    let name = Covariant::new(name, alloc);
    with alloc = alloc { foreign.0.insert(key(2), name) };
    let mut stubs = Stubs { refused: Vec::new_in(Global), slot: 0, last: None };
    let mut bodies = Vec::new_in(Global);
    let slots = crate::must_ok(static_fn_slots(&image, &reached.0, &foreign.0, &mut stubs, &mut bodies), "static function slots");
    assert_eq!(slots.as_slice(), &[(key(1), Slot(1)), (key(2), Symbol("external".into())), (key(3), Slot(0))]);
    assert_eq!(bodies.len(), 2);
    assert!(matches!(stubs.refused.as_slice(), [
        RunError::StaticFn { static_: Some(ItemKey(1)), key: first },
        RunError::StaticFn { static_: Some(ItemKey(3)), key: second },
    ] if *first == key(3) && *second == key(1)));
}

#[cfg(test)]
mod missing_record_retry_tests {
    use core::cell::RefCell;

    use super::{
        Abi, Alloc, BuildError, CapVec, Checked, ContentId, Covariant, DataRecord, FnLang,
        Front2Program, Global, Inputs, Instance, NewFront, OverflowChecks, ProgramTexts,
        RunError, SourceFile, StaticItem, VtableKey, VtableRef, build_with, guard, infer_frame,
        isa, make_one,
    };
    use crate::seam::{CheckedBodies, FnFacts, FrontEnd, LangRefusal};
    use blaze_build::layout::{Missing, ReprAttrs, ValidRange};
    use blaze_typeck::{Adt, ExprId, FnSig, ItemKey, LangItem, List, PTy, PTys, PatId, PortableTys, ResolveError};

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum AskedKind {
        Repr,
        ValidRange,
        Discriminant,
    }

    /// The sample program behind a front end that withholds its repr, valid-range and
    /// discriminant answers until `make_asked` fills them; every other answer is the inner
    /// program's, asked through the seam (`FrontEnd::..`, never an inherent method).
    struct LazyMissingFront<'a> {
        inner: Front2Program<'a>,
        prechecked: Option<CheckedBodies>,
        withhold_repr: bool,
        withhold_valid_range: bool,
        withhold_discriminant: bool,
        can_fill: bool,
        left_out_why: Option<&'static str>,
        asked: RefCell<Covariant<'static, CapVec<(AskedKind, ItemKey)>>>,
        filled: Covariant<'static, CapVec<(AskedKind, ItemKey)>>,
        make_asked_calls: usize,
        alloc: Alloc<'static>,
    }

    impl<'a> LazyMissingFront<'a> {
        fn new(inner: Front2Program<'a>, alloc: Alloc<'static>) -> Self {
            Self {
                inner,
                prechecked: None,
                withhold_repr: false,
                withhold_valid_range: false,
                withhold_discriminant: false,
                can_fill: true,
                left_out_why: None,
                asked: RefCell::new(Covariant::new(CapVec::new(), alloc)),
                filled: Covariant::new(CapVec::new(), alloc),
                make_asked_calls: 0,
                alloc,
            }
        }

        fn note_missing(&self, kind: AskedKind, item: ItemKey) -> Missing {
            let mut asked = self.asked.borrow_mut();
            if !asked.contains(&(kind, item)) {
                with alloc = self.alloc { asked.push((kind, item)) };
            }
            Missing { item }
        }
    }

    impl FrontEnd for LazyMissingFront<'_> {
        fn call_arg_binding(&self, owner: ItemKey, call: ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
            self.inner.call_arg_binding(owner, call)
        }

        fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<blaze_build::ParamDefault> {
            self.inner.fn_param_default(item, slot)
        }

        fn fn_count(&self) -> usize { FrontEnd::fn_count(&self.inner) }
        fn function(&self, i: usize) -> Option<FnFacts<'_>> { FrontEnd::function(&self.inner, i) }
        fn const_eval_call_decision(&self, caller: ItemKey, callee: ItemKey) -> Result<blaze_driver::world_hooks::ConstCallDecision, ItemKey> {
            FrontEnd::const_eval_call_decision(&self.inner, caller, callee)
        }
        fn fn_sig_meta(&self, key: ItemKey) -> blaze_build::FnSigMeta<'_> { FrontEnd::fn_sig_meta(&self.inner, key) }
        fn fn_abi(&self, key: ItemKey) -> Option<Abi> { FrontEnd::fn_abi(&self.inner, key) }
        fn entry(&self) -> Option<usize> { FrontEnd::entry(&self.inner) }
        fn types(&self) -> PTys<'_> { FrontEnd::types(&self.inner) }
        fn body_types(&self, i: usize) -> PTys<'_> { FrontEnd::body_types(&self.inner, i) }
        fn resolve(&self, i: usize, item: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError> {
            FrontEnd::resolve(&self.inner, i, item, args, ground)
        }
        fn holds(&self, i: usize, trait_: ItemKey, ty: PTy, ground: &mut PortableTys<'_>) -> Result<bool, ResolveError> {
            FrontEnd::holds(&self.inner, i, trait_, ty, ground)
        }
        fn holds_args(&self, i: usize, trait_: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<bool, ResolveError> {
            FrontEnd::holds_args(&self.inner, i, trait_, args, ground)
        }
        fn adt_drop_impl(&self, i: usize, drop_trait: ItemKey, adt: ItemKey, alloc: Alloc<'_>) -> Result<Option<ItemKey>, ResolveError> {
            FrontEnd::adt_drop_impl(&self.inner, i, drop_trait, adt, alloc)
        }
        fn make_asked(&mut self, _i: usize) -> Result<bool, RunError> {
            self.make_asked_calls += 1;
            let pending = self.asked.get_mut();
            if !self.can_fill || pending.is_empty() {
                pending.clear();
                return Ok(false);
            }
            let mut added = false;
            for entry in pending.iter().copied() {
                if !self.filled.contains(&entry) {
                    with alloc = self.alloc { self.filled.push(entry) };
                    added = true;
                }
            }
            pending.clear();
            Ok(added)
        }
        fn sig(&self, i: usize) -> Option<FnSig<'_>> { FrontEnd::sig(&self.inner, i) }
        fn fn_index(&self, key: ItemKey) -> Option<usize> { FrontEnd::fn_index(&self.inner, key) }
        fn check_all(&mut self) -> Result<CheckedBodies, RunError> { FrontEnd::check_all(&mut self.inner) }
        fn restore_checked(&mut self, checked: &mut [Option<Checked<'static>>]) { FrontEnd::restore_checked(&mut self.inner, checked) }
        fn body_reads(&self, i: usize, checked: &Checked<'static>) -> Option<crate::front2::body_reads::ReadsDigest> {
            FrontEnd::body_reads(&self.inner, i, checked)
        }
        fn check_one(&mut self, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError> {
            if self.prechecked.is_none() {
                self.prechecked = Some(FrontEnd::check_all(&mut self.inner)?);
            }
            let Some(i) = FrontEnd::fn_index(&self.inner, key) else {
                return Ok(None);
            };
            let done = self.prechecked.as_mut().and_then(|v| v.get_mut(i)).and_then(Option::take);
            Ok(done.map(|c| (i, c)))
        }
        fn evaluates_at_args(&self) -> bool { self.prechecked.is_some() }
        fn fn_lang(&self, l: FnLang) -> Option<ItemKey> { FrontEnd::fn_lang(&self.inner, l) }
        fn drop_trait(&self) -> Option<(ItemKey, Option<ItemKey>)> { FrontEnd::drop_trait(&self.inner) }
        fn lang_item(&self, item: LangItem) -> Result<Option<ItemKey>, LangRefusal> { FrontEnd::lang_item(&self.inner, item) }
        fn lang_trait_fn(&self, trait_: LangItem, name: &str) -> Option<ItemKey> { FrontEnd::lang_trait_fn(&self.inner, trait_, name) }
        fn object_trait(&self, t: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> { FrontEnd::object_trait(&self.inner, t) }
        fn trait_of_method(&self, method: ItemKey) -> Option<ItemKey> { FrontEnd::trait_of_method(&self.inner, method) }
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { FrontEnd::adt(&self.inner, key) }
        fn item_named(&self, key: ItemKey) -> Option<crate::front2::by_origin::Shown> { FrontEnd::item_named(&self.inner, key) }
        fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> { FrontEnd::type_names(&self.inner) }
        fn left_out(&self, _key: ItemKey) -> Option<&str> { self.left_out_why }
        fn nounwind(&self, key: ItemKey) -> Option<bool> { FrontEnd::nounwind(&self.inner, key) }
        fn fn_attrs(&self, key: ItemKey) -> blaze_lir::func::FnAttrs { FrontEnd::fn_attrs(&self.inner, key) }
        fn track_caller(&self, key: ItemKey) -> Option<bool> { FrontEnd::track_caller(&self.inner, key) }
        fn rust_start(&self) -> Option<&crate::front2::start::RustStart> { FrontEnd::rust_start(&self.inner) }
        fn lang_named(&self, name: &str) -> Option<ItemKey> { FrontEnd::lang_named(&self.inner, name) }
        fn static_records(&self) -> &[(ItemKey, DataRecord<Global>)] { FrontEnd::static_records(&self.inner) }
        fn int_lit(&self, owner: ItemKey, e: ExprId) -> Option<u128> { FrontEnd::int_lit(&self.inner, owner, e) }
        fn int_pat(&self, owner: ItemKey, p: PatId) -> Option<u128> { FrontEnd::int_pat(&self.inner, owner, p) }
        fn string(&self, owner: ItemKey, e: ExprId) -> Option<&[u8]> { FrontEnd::string(&self.inner, owner, e) }
        fn normalize(&self, trait_: ItemKey, name: blaze_typeck::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<Option<PTy>, ResolveError> {
            FrontEnd::normalize(&self.inner, trait_, name, args, ground)
        }
        fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
            if self.withhold_repr && !self.filled.contains(&(AskedKind::Repr, key)) {
                return Err(self.note_missing(AskedKind::Repr, key));
            }
            FrontEnd::repr(&self.inner, key)
        }
        fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
            if self.withhold_valid_range && !self.filled.contains(&(AskedKind::ValidRange, key)) {
                return Err(self.note_missing(AskedKind::ValidRange, key));
            }
            FrontEnd::valid_range(&self.inner, key)
        }
        fn intrinsic(&self, item: ItemKey) -> Option<blaze_build::Intrinsic> { FrontEnd::intrinsic(&self.inner, item) }
        fn static_item(&self, key: ItemKey) -> Option<StaticItem> { FrontEnd::static_item(&self.inner, key) }
        fn foreign_static(&self, key: ItemKey) -> Option<&str> { FrontEnd::foreign_static(&self.inner, key) }
        fn discriminant(&self, adt: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
            if self.withhold_discriminant && !self.filled.contains(&(AskedKind::Discriminant, adt)) {
                return Err(self.note_missing(AskedKind::Discriminant, adt));
            }
            FrontEnd::discriminant(&self.inner, adt, variant)
        }
        fn ctor_of(&self, key: ItemKey) -> Option<(ItemKey, u32)> { FrontEnd::ctor_of(&self.inner, key) }
        fn verification_enabled(&self, key: ItemKey) -> Option<parser::VerificationEnabled> {
            FrontEnd::verification_enabled(&self.inner, key)
        }
        fn code_of(&self, i: usize) -> Option<ContentId> { FrontEnd::code_of(&self.inner, i) }
        // The rest forwarded to the inner program (the seam has no default answer to give: a
        // double answering "none" would be the fallback the defaults were removed for).
        fn specialized_row(&self, i: usize, args: &[PTy], ground: PTys<'_>) -> Option<usize> { FrontEnd::specialized_row(&self.inner, i, args, ground) }
        fn specialize_inline_for(&mut self, i: usize, args: &[PTy], ground: PTys<'_>) -> Result<Option<(usize, Option<Checked<'static>>)>, RunError> {
            FrontEnd::specialize_inline_for(&mut self.inner, i, args, ground)
        }
        fn soft_float_routines(&self, alloc: Alloc<'_>) -> crate::front2::builtins_shim::Builtins { FrontEnd::soft_float_routines(&self.inner, alloc) }
        fn termination_report(&self) -> Option<ItemKey> { FrontEnd::termination_report(&self.inner) }
        fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> { FrontEnd::caller_site(&self.inner, owner, expr) }
        fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> { FrontEnd::caller_site_at(&self.inner, owner, offset) }
        fn def_site(&self, item: ItemKey) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> { FrontEnd::def_site(&self.inner, item) }
        fn expr_site(&self, owner: ItemKey, expr: ExprId) -> Option<u32> { FrontEnd::expr_site(&self.inner, owner, expr) }
        fn source_position(&self, item: ItemKey, site: u32) -> Result<(u32, u32), crate::seam::PositionGap> { FrontEnd::source_position(&self.inner, item, site) }
        fn coroutine_recipe(&self, owner: ItemKey, ordinal: u32) -> Option<Result<&blaze_borrow::lower::state_recipe::StateRecipe<Global>, blaze_borrow::lower::Refusal>> {
            FrontEnd::coroutine_recipe(&self.inner, owner, ordinal)
        }
        fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> { FrontEnd::opaque_of(&self.inner, opaque) }
        fn opaque_filed(&self, opaque: ItemKey) -> ItemKey { FrontEnd::opaque_filed(&self.inner, opaque) }
        fn alias_definer(&self, alias: ItemKey) -> Result<ItemKey, crate::front2::tait::DefinerMiss> { FrontEnd::alias_definer(&self.inner, alias) }
        fn last_projection(&self) -> Option<Box<str>> { FrontEnd::last_projection(&self.inner) }
        fn const_record(&self, item: ItemKey) -> Option<&DataRecord<Global>> { FrontEnd::const_record(&self.inner, item) }
        fn const_at(&mut self, need: crate::front2::const_at::ConstNeed, from: PTys<'_>, args: &[PTy], build: crate::front2::const_at::BuildFacts<'_>) -> Result<DataRecord<Global>, crate::front2::const_at::ConstAtWhy> {
            FrontEnd::const_at(&mut self.inner, need, from, args, build)
        }
        fn const_fn_instance(&self, key: blaze_build::InstanceKey, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Option<Instance> {
            FrontEnd::const_fn_instance(&self.inner, key, ground, scratch)
        }
        fn const_vtable_ref(&self, key: VtableKey, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Option<VtableRef> {
            FrontEnd::const_vtable_ref(&self.inner, key, ground, scratch)
        }
        fn format_template(&self, owner: ItemKey, e: ExprId) -> Option<&[blaze_build::FmtPiece<'_>]> { FrontEnd::format_template(&self.inner, owner, e) }
        fn fmt_argument_new(&self, trait_: blaze_typeck::FmtTrait) -> Option<ItemKey> { FrontEnd::fmt_argument_new(&self.inner, trait_) }
        fn fmt_argument_adt(&self) -> Option<ItemKey> { FrontEnd::fmt_argument_adt(&self.inner) }
        fn float_lit(&self, owner: ItemKey, e: ExprId) -> Option<(u64, u32)> { FrontEnd::float_lit(&self.inner, owner, e) }
        fn float_pat(&self, owner: ItemKey, p: PatId) -> Option<(u64, u32)> { FrontEnd::float_pat(&self.inner, owner, p) }
        fn str_pat(&self, owner: ItemKey, p: PatId) -> Option<&[u8]> { FrontEnd::str_pat(&self.inner, owner, p) }
    }

    /// A `#![no_core]` program (no toolchain crate) with a tuple struct, whose layout asks its
    /// repr and valid range, and an enum matched on, whose layout asks its discriminants.
    const SAMPLE: &str = "#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

struct Wrap(i32);

enum Tag { A, B }

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let w = Wrap(1);
    let t = Tag::B;
    let x = match t {
        Tag::A => w.0,
        Tag::B => 2i32,
    };
    x
}
";

    const SAMPLE_ROOT: &str = "src/main.rs";

    const SAMPLE_FILES: [SourceFile<'static>; 1] = [SourceFile { path: SAMPLE_ROOT, text: SAMPLE }];

    /// The sample's package: a Rust edition over no toolchain crate.
    const SAMPLE_NEW: NewFront<'static> = NewFront { package: "sample", edition: "2024", shelf: None, overflow: OverflowChecks::Off };

    /// `f` over the sample's names (resolved as [`build_new`] resolves them), a frame for its
    /// programs and the test's allocator.
    fn with_sample(f: impl for<'n> FnOnce(&'n blaze_scope::resolve::Names<'n>, &'n blaze_mem::Frame, Alloc<'static>)) -> Result<(), RunError> {
        let alloc = blaze_own::testing::heap().alloc();
        let panic = blaze_build::Panic::Unwind;
        let tc = crate::library_set::toolchain_for(&SAMPLE_FILES, SAMPLE_ROOT, SAMPLE_NEW, panic, alloc)?;
        let texts = ProgramTexts::new(&SAMPLE_FILES, SAMPLE_ROOT, SAMPLE_NEW, &tc, panic)?;
        let user = texts.user();
        let frame = infer_frame()?;
        let erased = blaze_own::Erased::new(&frame);
        let inputs = Inputs::new(&user, &tc).map_err(RunError::Crates)?;
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, erased.bump()).map_err(|e| RunError::Names { shown: std::format!("{e}").into_boxed_str() })?;
        f(&names, &frame, alloc);
        Ok(())
    }

    /// The sample as front2's whole program over `names`.
    fn sample_front<'n>(names: &'n blaze_scope::resolve::Names<'n>, frame: &'n blaze_mem::Frame, alloc: Alloc<'static>) -> Front2Program<'n> {
        Front2Program::new(names, frame, &SAMPLE_FILES, alloc).unwrap_or_else(|refusal| panic!("the sample program: {refusal}"))
    }

    #[test]
    fn build_with_retries_missing_discriminant_repr_and_valid_range() {
        with_sample(|names, frame, alloc| {
            let mut lazy = LazyMissingFront::new(sample_front(names, frame, alloc), alloc);
            lazy.withhold_repr = true;
            lazy.withhold_valid_range = true;
            lazy.withhold_discriminant = true;

            crate::must_ok(build_with(&mut lazy, OverflowChecks::Off, alloc), "build_with retries MissingRecord/NoAdt and succeeds");
            assert!(lazy.make_asked_calls >= 3, "expected retries for repr, valid_range, and discriminant, got {}", lazy.make_asked_calls);
            assert!(lazy.filled.iter().any(|(k, _)| *k == AskedKind::Repr));
            assert!(lazy.filled.iter().any(|(k, _)| *k == AskedKind::ValidRange));
            assert!(lazy.filled.iter().any(|(k, _)| *k == AskedKind::Discriminant));
        })
        .unwrap_or_else(|e| panic!("the sample: {e}"));
    }

    #[test]
    fn build_with_stops_cleanly_when_missing_discriminant_cannot_be_filled() {
        with_sample(|names, frame, alloc| {
            let mut lazy = LazyMissingFront::new(sample_front(names, frame, alloc), alloc);
            lazy.withhold_discriminant = true;
            lazy.can_fill = false;

            let err = crate::must_some(build_with(&mut lazy, OverflowChecks::Off, alloc).err(), "unfillable MissingRecord must fail");
            assert_eq!(lazy.make_asked_calls, 1, "must stop after make_asked returns Ok(false) without looping");
            assert!(
                matches!(err, RunError::ItemRefused { error: BuildError::MissingRecord { .. }, .. }),
                "expected ItemRefused(MissingRecord), got {err}"
            );
        })
        .unwrap_or_else(|e| panic!("the sample: {e}"));
    }

    #[test]
    fn build_with_reports_left_out_for_missing_record_without_retrying() {
        with_sample(|names, frame, alloc| {
            let mut lazy = LazyMissingFront::new(sample_front(names, frame, alloc), alloc);
            lazy.withhold_discriminant = true;
            lazy.left_out_why = Some("adt head refused during survey");

            let err = crate::must_some(build_with(&mut lazy, OverflowChecks::Off, alloc).err(), "left_out ADT must report LeftOut");
            assert_eq!(lazy.make_asked_calls, 0, "left_out ADT must not invoke make_asked");
            assert!(
                matches!(err, RunError::LeftOut { ref why, .. } if why.as_ref() == "adt head refused during survey"),
                "expected LeftOut, got {err}"
            );
        })
        .unwrap_or_else(|e| panic!("the sample: {e}"));
    }

    #[test]
    fn make_one_retries_missing_discriminant_repr_and_valid_range_and_stops_when_unfillable() {
        with_sample(|names, frame, alloc| make_one_retries(names, frame, alloc)).unwrap_or_else(|e| panic!("the sample: {e}"));
    }

    fn make_one_retries<'n>(names: &'n blaze_scope::resolve::Names<'n>, frame: &'n blaze_mem::Frame, alloc: Alloc<'static>) {
        // Retry succeeds when make_asked fills withheld repr / valid_range / discriminant.
        let mut lazy = LazyMissingFront::new(sample_front(names, frame, alloc), alloc);
        lazy.prechecked = Some(crate::must_ok(FrontEnd::check_all(&mut lazy.inner), "check_all"));
        lazy.withhold_repr = true;
        lazy.withhold_valid_range = true;
        lazy.withhold_discriminant = true;
        let main_i = crate::must_some(lazy.entry(), "main entry");
        let main_key = crate::must_some(lazy.function(main_i), "main row").key;
        let mut name = guard(CapVec::new(), alloc);
        let ground = PortableTys::new_in(alloc);
        crate::must_ok(with alloc = alloc {
            crate::symbols::encode_instance_into(main_key, List::EMPTY, ground.view(), &mut name.0)
        }, "encode main");

        let mut state = crate::must_ok(
            make_one::MakerState::new(&lazy, main_key, isa(), OverflowChecks::Off, blaze_build::UbChecks::Off, blaze_build::Panic::Abort, alloc),
            "MakerState::new",
        );
        let mut checks = make_one::CheckCount::default();
        let mut entry = crate::body_ids::EntryBuffer::new(CapVec::new(), alloc);
        crate::must_ok(
            make_one::make_instance(&mut lazy, &mut make_one::SecondCheck, &mut state, &mut checks, main_key, &name.0, &mut entry),
            "make_instance retries MissingRecord/NoAdt and succeeds",
        );
        assert!(lazy.make_asked_calls >= 3, "expected make_one retries for repr, valid_range, and discriminant, got {}", lazy.make_asked_calls);
        assert!(lazy.filled.iter().any(|(k, _)| *k == AskedKind::Repr));
        assert!(lazy.filled.iter().any(|(k, _)| *k == AskedKind::ValidRange));
        assert!(lazy.filled.iter().any(|(k, _)| *k == AskedKind::Discriminant));
        assert!(!entry.is_empty());

        // Stops cleanly without looping when make_asked returns Ok(false).
        let mut unfillable = LazyMissingFront::new(sample_front(names, frame, alloc), alloc);
        unfillable.prechecked = Some(crate::must_ok(FrontEnd::check_all(&mut unfillable.inner), "check_all"));
        unfillable.withhold_discriminant = true;
        unfillable.can_fill = false;
        let main_i = crate::must_some(unfillable.entry(), "main entry");
        let main_key = crate::must_some(unfillable.function(main_i), "main row").key;
        name.0.clear();
        crate::must_ok(with alloc = alloc {
            crate::symbols::encode_instance_into(main_key, List::EMPTY, ground.view(), &mut name.0)
        }, "encode main");
        let mut state = crate::must_ok(
            make_one::MakerState::new(&unfillable, main_key, isa(), OverflowChecks::Off, blaze_build::UbChecks::Off, blaze_build::Panic::Abort, alloc),
            "MakerState::new",
        );
        let mut checks = make_one::CheckCount::default();
        entry.clear();
        let err = crate::must_err(
            make_one::make_instance(&mut unfillable, &mut make_one::SecondCheck, &mut state, &mut checks, main_key, &name.0, &mut entry),
            "unfillable MissingRecord must fail cleanly",
        );
        assert_eq!(unfillable.make_asked_calls, 1, "must stop after make_asked returns Ok(false)");
        assert!(
            matches!(err, RunError::ItemRefused { error: BuildError::MissingRecord { .. }, .. }),
            "expected ItemRefused(MissingRecord), got {err}"
        );

        // Left-out ADT short-circuits to RunError::LeftOut without calling make_asked.
        let mut left = LazyMissingFront::new(sample_front(names, frame, alloc), alloc);
        left.prechecked = Some(crate::must_ok(FrontEnd::check_all(&mut left.inner), "check_all"));
        left.withhold_discriminant = true;
        left.left_out_why = Some("adt head refused");
        let main_i = crate::must_some(left.entry(), "main entry");
        let main_key = crate::must_some(left.function(main_i), "main row").key;
        name.0.clear();
        crate::must_ok(with alloc = alloc {
            crate::symbols::encode_instance_into(main_key, List::EMPTY, ground.view(), &mut name.0)
        }, "encode main");
        let mut state = crate::must_ok(
            make_one::MakerState::new(&left, main_key, isa(), OverflowChecks::Off, blaze_build::UbChecks::Off, blaze_build::Panic::Abort, alloc),
            "MakerState::new",
        );
        let mut checks = make_one::CheckCount::default();
        entry.clear();
        let err = crate::must_err(
            make_one::make_instance(&mut left, &mut make_one::SecondCheck, &mut state, &mut checks, main_key, &name.0, &mut entry),
            "left_out ADT must report LeftOut",
        );
        assert_eq!(left.make_asked_calls, 0, "left_out ADT must not invoke make_asked");
        assert!(
            matches!(err, RunError::LeftOut { ref why, .. } if why.as_ref() == "adt head refused"),
            "expected LeftOut, got {err}"
        );
    }
}
