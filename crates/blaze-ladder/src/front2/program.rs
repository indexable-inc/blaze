//! The new front end as the second implementation of the runner's seam ([`crate::seam`]):
//! the program's `main` found by the names library, lowered and checked by front2, and the
//! back half's questions answered from front2's store.
//!
//! What front2 cannot answer the back half yet is a [`Front2Refusal`] naming it, raised before
//! the back half runs, so no answer below is a guess: the list of variants after `Check` is
//! the work list for the switch (crates/blaze-cli/tests/ladder/README.md, "The seam").

use core::cell::RefCell;
use std::alloc::Global;
use std::vec::Vec;

use blaze_build::data::DataRecord;
use blaze_build::layout::ReprAttrs;
use blaze_build::{Abi, Intrinsic, StaticItem};
use blaze_id::ItemKey as LibKey;
use blaze_ids::ContentId;
use blaze_scope::body_macros::Prepares;
use blaze_own::Alloc;
use blaze_scope::names::{self, Written};
use blaze_scope::resolve::Names;
use blaze_surface::{Namespace, PathKind};
use blaze_typeck as tc;
use blaze_typeck::{
    Adt, Checked, ExprId, FnSig, ItemKey, LangItem, List, PTy, PTys, PatId, PortableTys, ResolveError, resolve_instance,
};

use super::Front2;
use super::body::{Body, BodyError, lower_again};
use super::lower_made::{LowerTarget, lower_made};
use super::buckets::Buckets;
use super::check::{BuildOrder, CheckFail, Records, check_body};
use super::consts::Consts;
use super::heads::{CrateCfg, Store};
use super::keys::{MemberKind, checker_of};
use super::reach::{First, Reached, Start, fn_shown, reach_all};
use super::test_entry::{EntryShape, TestEntryRefusal};
use super::spell::Spelling;
use super::types::Why;
use super::world_items::BodyWorld;
use crate::front_words::{At, FnKind, FnLang, HOSTED_START, LitTexts, int_value, string_bytes};
use blaze_hash::{HashMap, cap::Set};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{Covariant, OwnedVec, dedup_sorted, format_scratch};
use blaze_zir::body::head;
use std::boxed::Box;
use std::format;
use std::string::String;
use crate::refusal::SourceFile;
use crate::seam::{FnFacts, FrontEnd};

mod float_text;
mod head_abi;
pub mod suite;
pub mod run_entry;
mod tabled;
mod left_out;
/// `symbols_of` and the link table on ring's in-body `prefixed_extern!`: one symbol.
#[cfg(test)]
mod ring_in_body_tests;
/// `#[linkage = ".."]` read once (`linkage_of`), honoured or refused by name, never absent.
#[cfg(test)]
mod linkage_tests;
pub use left_out::{LeftAt, LeftOut};
pub mod lazy;
pub use lazy::{IntoWorldBridge, WorldBridge, WorldImage};
pub mod walk_report;

/// Rebind after projection, including bodies loaded from checked records which
/// retain the callee but do not store CheckExtrasReport.
fn bind_exec(store: &Store<'_>, body: &mut Body<'_>, checked: &Checked<'_>) -> Result<(), CheckFail> {
    if body.lowered.view().has_call_arg_labels() {
        let view = body.typeck.view(PTys::EMPTY);
        let plans = super::borrows::call_arguments(store, body, view, checked, Some, store.tys.alloc())?;
        body.call_plans = Some(plans.into_source_ids(&view).boxed(body.owner)?);
    }
    Ok(())
}

/// The const interpreter still accepts only source-ordered calls.
pub(super) fn require_source_order(store: &Store<'_>, body: &Body<'_>, checked: &Checked<'_>) -> Result<(), CheckFail> {
    super::check::visit_labels(body, |call, input, spec, at| {
        let index = checked.callees.column::<0>().binary_search(&call)
            .map_err(|_| Why::Unsupported("missing executable call target", at))?;
        let &key = checked.callees.column::<1>().get(index)
            .ok_or(Why::Unsupported("missing executable call target", at))?;
        let param = store.fns.get(&key)
            .and_then(|head| head.input_names.as_slice().get(input))
            .ok_or(Why::Unsupported("missing executable call parameter metadata", at))?;
        if *param != spec.label {
            return Err(Why::Unsupported("execution of reordered named arguments", at));
        }
        Ok(())
    })
}

/// Publish the lowered nodes and their checked columns together. Keep the source
/// lowering for diagnostics and literal lookup, keyed by the original IDs.
pub(super) fn publish_exec(
    body: &mut Body<'_>,
    checked: &mut Checked<'static>,
    alloc: Alloc<'static>,
) -> Result<bool, CheckFail> {
    tc::project_owned(&mut body.typeck, PTys::EMPTY, checked, alloc)
        .map_err(|error| CheckFail::Check { owner: body.owner, error })
}

/// What the new front end refuses of a program, by name: each a stage it stopped at or a
/// question of the back half it cannot answer yet.
#[derive(Debug)]
pub enum Front2Refusal {
    /// The front end over the program's names could not start.
    Front(super::FrontError),
    /// Scope refused an item macro under the calling crate's edition.
    ItemMacro { call: LibKey, name: Box<str>, error: blaze_expand::ExpandError },
    /// A `mod` declaration in the program's crate names a file that does not exist (E0583).
    MissingModule {
        name: blaze_own::String<Alloc<'static>>,
        rs: blaze_own::String<Alloc<'static>>,
        mod_rs: Option<blaze_own::String<Alloc<'static>>>,
    },
    /// A `mod` declaration in the program's crate matches multiple conflicting `.bl`/`.rs` files.
    AmbiguousModule {
        name: blaze_own::String<Alloc<'static>>,
        first: blaze_own::String<Alloc<'static>>,
        second: blaze_own::String<Alloc<'static>>,
    },
    /// The crate root names no `main` in the value namespace.
    NoMain,
    /// The root's `fn main` is the input of an attribute call that wrote no `main` (Class P: a
    /// written `#[bstd::main]` whose path does not resolve, a refused call, or one that expanded
    /// and declares no `main`; [`blaze_scope::main_call::MainCall`]) (rule 19).
    MainTakenBy { call: LibKey, path: Box<str>, implicit: bool, why: blaze_scope::main_call::MainCallWhy },
    /// The root's `main` is missing because the macro call that would have written it failed:
    /// under D104 the implicit `#[::std::main]` whose input is the written `fn main` (or a
    /// written attribute macro on it). The parts of blaze-scope's
    /// [`blaze_scope::failed_call::FailedCall`]: the call and its module by key, the macro's
    /// path, whether it is the implicit call, and the matcher's typed reason (`diagnostic`, its
    /// texts ranges of `notes`; [`blaze_expand::Failed::from_parts`]) (rule 19).
    MainNotWritten { call: LibKey, module: LibKey, path: Box<str>, implicit: bool, diagnostic: blaze_expand::Diagnostic, notes: Box<[u8]> },
    /// `main`'s body did not lower.
    Lower(BodyError),
    /// `main`'s names could not be spelled back from its lowering.
    Spell(Why),
    /// `main` did not check clean: diagnostics, gaps or a typed failure.
    Check(CheckFail),
    /// What an instance of `function` asked of its world (the seam's `make_asked`) could not
    /// be made.
    Asked { function: Box<str>, error: CheckFail },
    /// A fn `main` reaches did not lower or check clean: never tabled, never built. `class`
    /// groups the cause; `first` is its first finding.
    Unchecked { function: Box<str>, class: Box<str>, first: Box<str> },
    /// A fn `main` reaches has no body and is no fn the back half calls by symbol.
    NoBody { function: Box<str> },
    /// Constant item `constant`, read by a checked body, was refused by front2's evaluator.
    Const { constant: Box<str>, why: Box<str> },
    /// Static item `static_`, named by a checked body or pointed at by another static's
    /// value, was not made: front2's evaluator refused its initializer, or its head or
    /// attributes did not read (statics.rs).
    Static { static_: Box<str>, why: Box<str> },
    /// The walk from `entry` (the program's start, named) met more fns than
    /// [`super::reach::MOST_FNS`]; `queued` were still waiting when it stopped.
    /// `cap` is the walk's ([`super::reach::Census::cap`]): sized by the `items` the names
    /// held, unless `forced` (the caller's); `report` is what the walk met
    /// ([`super::reach::capped_report`]: by crate, keys tabled twice, the fns still queued).
    Capped { entry: Box<str>, queued: usize, cap: usize, items: usize, forced: bool, report: Box<str> },
    /// A tabled fn has no head in front2's store.
    NoHead { function: Box<str> },
    /// A fn's attributes could not be read from its signature's lowering.
    Attrs { function: Box<str>, why: Box<str> },
    /// Fn `item`'s `#[linkage = ".."]` is one blaze does not build as Rust does, or no linkage
    /// ([`linkage_of`]): never read as absent.
    Linkage { item: Box<str>, refused: LinkageRefused },
    /// The names source did not list crate `krate`'s items (over records: its items record
    /// did not read; the error is in the source's log).
    Unlisted { krate: usize },
    /// The names source did not answer whether an `extern` block declares the fn (its error
    /// is in the source's log). Never over the solved names, which answer every key.
    Unplaced { function: Box<str> },
    /// A fn's ABI is neither Rust nor C.
    Abi { function: Box<str>, abi: tc::Abi },
    /// A literal whose value front2 cannot read (an escape, a form), at its range in the fn.
    Literal { function: Box<str>, what: &'static str, range: tc::Range },
    /// A `#[rustc_intrinsic]` fn the build's intrinsic table does not name and that its
    /// declaration gives no fallback body to build from (front2/intrinsic_rule.rs): which of
    /// the two reasons, and where the declaration stands (`file:line`, made when refused).
    Intrinsic { function: Box<str>, unbuilt: super::intrinsic_rule::Unbuilt, at: Box<str> },
    /// A declaration of an `extern "llvm-intrinsic"` block naming an LLVM intrinsic `symbol`
    /// (front2/llvm_intrinsic.rs) outside blaze-build's set (intrinsics/target.rs `named`).
    TargetIntrinsic { function: Box<str>, symbol: Box<str> },
    /// Two fns of the program's crate are exported under the process entry's symbol.
    TwoEntries { symbol: &'static str, first: Box<str>, second: Box<str> },
    /// An ADT a type of the program names whose row the store could not make.
    AdtRow { adt: Box<str>, why: Box<str> },
    /// A trait a type of the program names as `dyn` (or a supertrait under one) whose table as
    /// a trait object sees it (supertraits, methods, dispatchability) could not be made.
    ObjectTrait { trait_: Box<str>, why: Box<str> },
    /// A lang item the back half asks for that core marks and front2 finds nothing under (or
    /// cannot read): the item and why.
    Lang { item: LangItem, why: &'static str },
    /// A fn or item of the program's OWN crate that `main` reaches was left out by the survey
    /// front ([`Front2Program::own_left_out`]): the program's own finding, so a run stops
    /// before it starts (a library's left-out fn only stops a program that calls it).
    OwnLeftOut { item: Box<str>, why: Box<str> },
    /// A Rust program with std starts through the library's `#[lang = "start"]` (start.rs),
    /// and no crate declares one: `shelf` names the crates looked in, each with its root file.
    NoLangStart { shelf: Box<str> },
    /// The Rust start refuses `item` (the root's `main`, or two `#[lang = "start"]` items):
    /// `what` says which rule (start.rs [`super::start::rust_start`]).
    Start { item: Box<str>, what: &'static str },
    /// A blaze-edition program crate exports no hosted entry (run_entry.rs
    /// [`run_entry::HostedStartMissing`], the record walk's `EntryRefusal::NoHostedStart`):
    /// never started at its `main` directly.
    NoHostedStart,
    /// The names source did not answer a fact the start rule reads (over records: the error is
    /// in the source's log): `what` names the question, `krate` the crate it was asked of.
    StartFact { krate: usize, what: &'static str },
    /// The lazy program (program/lazy) refused one body, by name.
    Lazy(lazy::LazyRefusal),
    /// A reached fn's row path could not be built from the names the program declares (front2
    /// row_path.rs): refused by name, never a key's `Debug` in its place.
    NoRowPath(super::row_path::NoRowPath),
}

impl core::fmt::Display for Front2Refusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Front2Refusal::Front(e) => write!(f, "front2 could not start: {e}"),
            Front2Refusal::MissingModule { name, rs, mod_rs } => match mod_rs {
                Some(mod_rs) => {
                    f.write_str("front2: file not found for module `")?;
                    f.write_str(name.as_str())?;
                    f.write_str("` (looked for `")?;
                    f.write_str(rs.as_str())?;
                    f.write_str("` and `")?;
                    f.write_str(mod_rs.as_str())?;
                    f.write_str("`)")
                }
                None => {
                    f.write_str("front2: file not found for `#[path = \"")?;
                    f.write_str(rs.as_str())?;
                    f.write_str("\"]` module")
                }
            },
            Front2Refusal::AmbiguousModule { name, first, second } => {
                f.write_str("front2: ambiguous module `")?;
                f.write_str(name.as_str())?;
                f.write_str("`: both `")?;
                f.write_str(first.as_str())?;
                f.write_str("` and `")?;
                f.write_str(second.as_str())?;
                f.write_str("` exist")
            }
            Front2Refusal::Lazy(e) => write!(f, "{e}"),
            Front2Refusal::NoRowPath(e) => write!(f, "{e}"),
            Front2Refusal::ItemMacro { name, error, .. } => write!(f, "front2: item macro `{name}`: {error}"),
            Front2Refusal::NoMain => write!(f, "front2: the crate root has no `main`"),
            Front2Refusal::MainTakenBy { call, path, implicit, why } => {
                let taken = blaze_scope::main_call::MainCall { call: *call, path: &**path, implicit: *implicit, at: None, why: *why };
                write!(f, "front2: the crate root's {taken}")
            }
            Front2Refusal::MainNotWritten { call, module, path, implicit, diagnostic, notes } => {
                let failed = blaze_scope::failed_call::FailedCall {
                    name: "main",
                    call: *call,
                    module: *module,
                    path: &**path,
                    implicit: *implicit,
                    at: None,
                    failed: blaze_expand::Failed::from_parts(*diagnostic, &**notes),
                };
                write!(f, "front2: the crate root's {failed}")
            }
            Front2Refusal::Lower(e) => write!(f, "front2: `main` did not lower: {e:?}"),
            Front2Refusal::Spell(e) => write!(f, "front2: `main`'s names: {e:?}"),
            Front2Refusal::Check(e) => write!(f, "front2: `main` did not check: {e:?}"),
            Front2Refusal::Asked { function, error } => write!(f, "front2: an answer an instance of `{function}` asked was not made: {error:?}"),
            Front2Refusal::Unchecked { function, class, first } => {
                write!(f, "front2: `{function}`, reached from `main`, is not checked ({class}): {first}")
            }
            Front2Refusal::NoBody { function } => write!(f, "front2: `{function}`, reached from `main`, has no body (front2's)"),
            Front2Refusal::Const { constant, why } => write!(f, "front2: the constant `{constant}`, read by a body of the program, was not evaluated: {why}"),
            Front2Refusal::Static { static_, why } => write!(f, "front2: the static `{static_}`, reached by the program, was not made: {why}"),
            Front2Refusal::Capped { entry, queued, cap, items, forced: false, report } => write!(
                f,
                "front2: `{entry}` reaches more than {cap} fns, the cap: {} x the {items} items, members and variants the program's names hold (under {}); {queued} still queued: the walk tabled more fns than exist, so it does not end\n{report}",
                super::reach::NEED_FACTOR,
                super::reach::MOST_FNS_CEILING
            ),
            Front2Refusal::Capped { entry, queued, cap, items, forced: true, report } => {
                write!(f, "front2: `{entry}` reaches more than {cap} fns, the cap its caller set (the names hold {items} items, members and variants); {queued} still queued\n{report}")
            }
            Front2Refusal::NoHead { function } => write!(f, "front2: `{function}` has no head in the store (front2's)"),
            Front2Refusal::Attrs { function, why } => write!(f, "front2: `{function}`'s attributes: {why}"),
            Front2Refusal::Linkage { item, refused } => write!(f, "front2: `{item}`: {refused}"),
            Front2Refusal::Unlisted { krate } => write!(f, "front2: the items of crate {krate} were not listed by the names source"),
            Front2Refusal::Unplaced { function } => write!(f, "front2: whether an `extern` block declares `{function}` was not answered by the names source"),
            Front2Refusal::Abi { function, abi } => write!(f, "front2: `{function}`'s ABI {abi:?} is neither Rust nor C"),
            Front2Refusal::Literal { function, what, range } => {
                write!(f, "front2: `{function}` at {}..{}: {what} (front2's)", range.start, range.end)
            }
            Front2Refusal::Intrinsic { function, unbuilt, at } => write!(
                f,
                "front2: `{function}` is an intrinsic the build's table does not name (blaze-build intrinsics), and its declaration at {at} cannot be built from: {unbuilt} (front2/intrinsic_rule.rs)"
            ),
            Front2Refusal::TargetIntrinsic { function, symbol } => {
                write!(f, "front2: `{function}` is a target intrinsic (`{symbol}`) outside the set the builder builds (blaze-build intrinsics/target.rs)")
            }
            Front2Refusal::AdtRow { adt, why } => write!(f, "front2: the ADT `{adt}`'s row: {why}"),
            Front2Refusal::ObjectTrait { trait_, why } => write!(f, "front2: the trait `{trait_}` as a trait object sees it: {why}"),
            Front2Refusal::Lang { item, why } => write!(f, "front2: the lang item {item:?}: {why}"),
            Front2Refusal::OwnLeftOut { item, why } => write!(f, "front2: `{item}`, of the program's own crate and reached from `main`, is not checked: {why}"),
            Front2Refusal::TwoEntries { symbol, first, second } => {
                write!(f, "front2: `{first}) and `{second}) are both exported as `{symbol}`, the process's entry")
            }
            Front2Refusal::NoLangStart { shelf } => write!(f, "the shelf has no `#[lang = \"start\"]` item: {shelf}"),
            Front2Refusal::Start { item, what } => write!(f, "front2: the Rust start: `{item}` {what}"),
            Front2Refusal::NoHostedStart => write!(f, "front2: the program's start: {}", run_entry::HostedStartMissing),
            Front2Refusal::StartFact { krate, what } => {
                write!(f, "front2: the program's start: the names source did not answer {what} of crate {krate} (the start rule reads it: program.rs `start_of`)")
            }
        }
    }
}

/// One fn of the program's table: lowered, checked clean, its literals read.
struct Tabled<'n> {
    key: ItemKey,
    /// `None` for a foreign fn: called by `symbol`.
    body: Option<Body<'n>>,
    /// Taken by [`FrontEnd::check_all`].
    checked: Option<Checked<'static>>,
    kind: FnKind,
    path: Box<str>,
    at: At,
    abi: Abi,
    /// Whether the fn is nounwind ([`FrontEnd::nounwind`]; program/head_abi.rs `BuildAbi`):
    /// `abi` is one calling convention for "C" and "C-unwind", this keeps which.
    nounwind: bool,
    /// Whether the fn's own signature says `#[track_caller]` ([`FrontEnd::track_caller`] adds
    /// what a trait impl's method inherits from the trait's declaration).
    track_caller: bool,
    /// Function code-generation attributes (`#[inline]`, `#[inline(always)]`, `#[inline(never)]`, `#[cold]`).
    fn_attrs: blaze_lir::func::FnAttrs,
    symbol: Box<str>,
    export: Option<Box<str>>,
    lits: Literals,
    /// A `#[rustc_intrinsic]` fn's entry in the build's intrinsic table: built by the build.
    intrinsic: Option<Intrinsic>,
}

/// A body's literals as the back half reads them: each value by its id, sorted, and their
/// texts (as the old front's `BodyRow`). The values are in the allocator the program keeps
/// them in for as long as it holds the body ([`Literals::new`]: the store's `tys.alloc()`).
struct Literals {
    texts: LitTexts,
    ints: Vec<(ExprId, u128), Alloc<'static>>,
    int_pats: Vec<(PatId, u128), Alloc<'static>>,
    strings: Vec<(ExprId, Box<[u8], Alloc<'static>>), Alloc<'static>>,
    /// Each float literal: its text rounded to the nearest `f64` and `f32` ([`float_bits`]).
    floats: Vec<(ExprId, (u64, u32)), Alloc<'static>>,
    /// Each float literal pattern's magnitude (the `-` of a `NegLit` dropped), as `floats`.
    float_pats: Vec<(PatId, (u64, u32)), Alloc<'static>>,
    /// Each string or byte string literal pattern's bytes, unescaped.
    str_pats: Vec<(PatId, Box<[u8], Alloc<'static>>), Alloc<'static>>,
    /// Each `format_args!` template the builder reads (fmt_template.rs), by expression, sorted.
    templates: Vec<(ExprId, super::fmt_template::Template), Alloc<'static>>,
}

impl Literals {
    /// No literal, its tables in `alloc`.
    fn new(alloc: Alloc<'static>) -> Literals {
        Literals {
            texts: LitTexts::default(),
            ints: Vec::new_in(alloc),
            int_pats: Vec::new_in(alloc),
            strings: Vec::new_in(alloc),
            floats: Vec::new_in(alloc),
            float_pats: Vec::new_in(alloc),
            str_pats: Vec::new_in(alloc),
            templates: Vec::new_in(alloc),
        }
    }
}

/// A float literal's text (`1.5`, `2e-3_f32`, `1_000.0`) rounded once to the nearest `f64`
/// and once to the nearest `f32` (the Reference, "Floating-point literal expressions"): the
/// underscores and a suffix dropped, then core's correctly rounded parse; `None` for a text
/// the parse refuses.
fn float_bits(text: &str) -> Option<(u64, u32)> {
    let t = text.strip_suffix("f32").or_else(|| text.strip_suffix("f64")).unwrap_or(text);
    let mut digits = blaze_own::String::new_in(Alloc::global());
    for ch in t.chars().filter(|&ch| ch != '_') {
        digits.push(ch);
    }
    let wide: f64 = digits.parse().ok()?;
    let narrow: f32 = digits.parse().ok()?;
    Some((wide.to_bits(), narrow.to_bits()))
}

/// The program as front2 made it for the back half: `main` at index 0, then every fn the walk
/// from it checked, in the order checked.
pub struct Front2Program<'n> {
    front: Front2<'n>,
    store: Store<'n>,
    /// The records' table, then every tabled body's own types: what the back half reads.
    tys: PortableTys<'static>,
    buckets: Option<Buckets>,
    fns: Vec<Tabled<'n>, Global>,
    by_key: HashMap<ItemKey, usize, Global>,
    /// `Some(0)`, or `None` in a survey whose `main` did not check (never tabled then).
    entry: Option<usize>,
    /// Each trait a type of the program names as a `dyn` principal, and every supertrait under
    /// it, as a trait object sees it ([`object_tables`]): what the seam's `object_trait` lends.
    objects: HashMap<ItemKey, ObjectTable, Global>,
    /// [`SEAM_LANGS`]' answers.
    langs: [(LangItem, Option<ItemKey>); SEAM_LANGS.len()],
    /// In a survey, each fn or ADT left out of the program, by key, with the cause filed in
    /// `left_out` (the seam's `left_out`); empty in a run.
    left: HashMap<ItemKey, Box<str>, Global>,
    /// Each constant a checked body reads, by key (sorted), as front2's evaluator made it
    /// ([`const_values`]): the seam's `const_record`.
    const_values: Vec<(ItemKey, DataRecord<Global>), Global>,
    /// Every static the program reaches, each evaluated once ([`super::statics`]): the
    /// seam's `static_item` and `static_records`.
    statics: super::statics::Statics,
    /// The cause of the last `normalize` with no answer (the seam's `last_projection`).
    projection_why: core::cell::RefCell<Option<Box<str>>>,
    /// What the instance questions' worlds asked and found unmade (the seam's `make_asked`).
    asked: RefCell<Vec<super::world_items::Fill, Global>>,
    /// What the instance questions' worlds could not answer and no fill makes (a refused
    /// candidate impl, by name): `make_asked`'s refusal when no fill is left (rule 19).
    asked_gaps: RefCell<Vec<super::world_items::Gap, Global>>,
    /// Each crate's `#[define_opaque]` definers, read once per crate (tait.rs `Definers`).
    definers: super::tait::Definers<'static>,
    /// The walk's steps ([`super::reach::Census::edges`]), sorted, once each: a root's static
    /// reach is read from them (program/suite.rs `Suite::reach_of`).
    edges: Vec<(ItemKey, ItemKey), Global>,
    /// front2's constant evaluator, KEPT after the program is made (its checked constant
    /// bodies, its records, its unit's tables) with the build's prepared macros: the seam's
    /// `const_at` evaluates a constant or a const block at an instance's ground arguments
    /// with it, checking a body or making an impl row it has not made yet (const_at.rs).
    consts: Consts<'n>,
    prepared: &'n Prepares<'n>,
    /// Where the process starts (start.rs); `None` for a test unit's suite.
    start: Option<super::start::Entry2>,
    /// Every checked body's async blocks' state recipes, sorted by (owner, ordinal)
    /// (coroutine_recipes.rs): the seam's `coroutine_recipe`.
    recipes: Vec<super::coroutine_recipes::RecipeRow, Global>,
    /// The walk's fns by crate (crate index, fns tabled), most first ([`super::reach::by_crate`]).
    reached_by_crate: Vec<(usize, usize), Global>,
    /// Monomorphized specializations of generic `inline for` functions (`FrontEnd::specialized_row`).
    inline_for_specs: OwnedVec<'static, super::inline_for::SpecRow>,
}

/// Where a program's walk starts.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Starts<'a> {
    /// The process's entry: `main`, or the fn exported as the entry ([`exported_entry`]).
    Main,
    /// Every test fn of a test unit, by its tests record's row order (program/suite.rs).
    Tests(&'a [LibKey]),
    /// A survey's roots, the walk limited by `within` ([`Front2Program::survey_within`]): a
    /// root that does not lower is a left-out row, not the survey's stop.
    Within { roots: &'a [LibKey], within: super::reach::Within<'a> },
}

/// What [`Front2Program::make_from`] made beside the program.
struct Made<'n> {
    program: Front2Program<'n>,
    /// Each root in the order given: its checker key and its row of the table (`None` for one
    /// left out in a survey, or one that did not check).
    roots: Vec<(ItemKey, Option<usize>), Global>,
    /// A suite's roots' entries, in the same order (test_entry.rs); empty for `main`.
    shapes: Vec<Result<EntryShape, TestEntryRefusal>, Global>,
}

/// The lang traits the seam's own `Option` answers name (`drop_trait`, `lang_trait_fn`):
/// each looked up once in [`Front2Program::make`], a refusal stopping the program by the item's
/// name there, so those answers never meet a lookup that fails. `Clone`: its `clone`, the
/// builtin clone's (blaze-ladder clone_shim.rs).
const SEAM_LANGS: [LangItem; 17] = [
    LangItem::Drop,
    LangItem::DropWith,
    LangItem::Provide,
    LangItem::Deref,
    LangItem::DerefMut,
    LangItem::Fn,
    LangItem::FnMut,
    LangItem::FnOnce,
    LangItem::Index,
    LangItem::IndexMut,
    LangItem::Clone,
    LangItem::From,
    LangItem::FnPtrTrait,
    LangItem::PartialEq,
    LangItem::Eq,
    LangItem::Hash,
    LangItem::FmtDebug,
];

fn lang_of(front: &Front2<'_>, item: LangItem) -> Result<Option<ItemKey>, crate::seam::LangRefusal> {
    match super::langs::find(&front.index, front.resolver, item) {
        // A `#[lang]` member (`Future::poll`) is asked by its member key, filing its origin so
        // `resolve_instance` / `assoc_parent` always sees its trait container.
        Ok(found) => found.map(|lib| front.keys.file_asked_key(front.names, lib)).transpose()
            .map_err(|error| crate::seam::LangRefusal { item, why: error.reason() }),
        Err(why) => Err(crate::seam::LangRefusal { item, why }),
    }
}

impl Front2Program<'_> {
    /// A lang item of [`SEAM_LANGS`], as looked up at the start.
    fn made_lang(&self, item: LangItem) -> Option<ItemKey> {
        self.langs.iter().find(|(i, _)| *i == item).and_then(|(_, k)| *k)
    }
}

/// One trait as a trait object sees it (blaze-build's `vtable::ObjectTrait`, owned).
/// Its rows live in the program's type table's allocator (`store.tys.alloc()`), as `super_tys`.
struct ObjectTable {
    supers: OwnedVec<'static, blaze_build::vtable::ObjectSuper>,
    /// The portable type table holding `supers`' argument trees (`None` when no supertrait
    /// carries generic arguments).
    super_tys: Option<PortableTys<'static>>,
    methods: OwnedVec<'static, blaze_build::vtable::ObjectMethod>,
    shape: ContentId,
}

/// How a trait's method is dispatched in its vtables (the builder's `ObjectMethod::dispatch`):
/// also the rule the reach walk reaches each table's slots by (reach/instances/slots.rs).
///
/// `allow_by_value_self`: true for `#[lang = "fn_once"]` (and `#[lang = "async_fn_once"]`),
/// whose `call_once(self, args)` / `async_call_once(self, args)` is dispatched through a
/// `VTableShim` taking `*mut Self` (`Box<dyn FnOnce<Args>>::call_once` via `unsized_fn_params`).
pub(super) fn method_dispatch(
    m: &tc::dyn_compat::MemberFacts,
    f: &tc::dyn_compat::FnFacts,
    allow_by_value_self: bool,
) -> blaze_build::vtable::MethodDispatch {
    use blaze_build::vtable::MethodDispatch;
    if f.where_self_sized || tc::dyn_compat::member_verdict(m) != tc::dyn_compat::MemberVerdict::Compatible {
        return MethodDispatch::None;
    }
    if f.receiver == tc::dyn_compat::Receiver::Value {
        if allow_by_value_self && f.own_non_lifetime_params == 0 && !f.self_outside_receiver && !f.is_async && !f.opaque_return {
            return MethodDispatch::ByValueShim;
        }
        return MethodDispatch::None;
    }
    MethodDispatch::Direct
}

/// The most traits one program's objects reach, supertraits included (rule 18).
const MOST_OBJECT_TRAITS: usize = 1024;

/// The constants one ADT head may name before its row is given up on (reach.rs's
/// `MOST_LENS`): a pattern type's ends, an array length, or explicit enum discriminants
/// (e.g. `nix::errno::consts::Errno` has >100 `= libc::E*` variants).
const MOST_ADT_LENS: u32 = 1024;

/// File static refusals in survey mode. A run stops on the first.
fn made_statics(
    r: &mut Records<'_, '_>,
    keys: impl IntoIterator<Item = ItemKey>,
    mut left_out: Option<&mut Vec<(Box<str>, LeftOut), Global>>,
    left: &mut HashMap<ItemKey, Box<str>, Global>,
) -> Result<super::statics::Statics, Front2Refusal> {
    let (statics, refused) = super::statics::static_values_by_key(r, keys);
    for (k, why) in refused {
        // A static declared in a body (bstd `main!`'s `MANIFEST`) has no path: its written
        // head and the item declaring it name it (front2/static_shown.rs). The class carries
        // the name too: a run's own-left-out line shows the left map's text, not `static_`.
        let static_ = super::static_shown::static_shown(r, k).into_boxed_str();
        match left_out.as_deref_mut() {
            Some(out) => {
                let class = format!("the static {static_}: {why}").into_boxed_str();
                left.insert(k, class.clone());
                out.push((static_.clone(), LeftOut::named(class, Front2Refusal::Static { static_, why })));
            }
            None => return Err(Front2Refusal::Static { static_, why }),
        }
    }
    Ok(statics)
}

/// Discover value references for both eager and lazy bodies without world edges.
fn body_references(
    checked: &Checked<'static>,
    mut function: impl FnMut(ItemKey),
    consts: &mut Vec<ItemKey, Alloc<'_>>,
    statics: &mut Vec<ItemKey, Alloc<'_>>,
) {
    let args = checked.const_args.column::<0>();
    for (e, &def) in checked.expr_defs.column::<0>().iter().zip(checked.expr_defs.column::<1>()) {
        match def {
            tc::Def::Fn(k) => function(k),
            tc::Def::Const(k) if args.binary_search(e).is_err() => consts.push(k),
            tc::Def::Static(k, _) => statics.push(k),
            tc::Def::Const(_) | tc::Def::Ctor { .. } | tc::Def::Adt(_) | tc::Def::Trait(_)
            | tc::Def::TyParam(_) | tc::Def::Prim(_) | tc::Def::SelfTy | tc::Def::Alias(_) => {}
        }
    }
    let pat_args = checked.pat_const_args.column::<0>();
    for (p, &def) in checked.pat_defs.column::<0>().iter().zip(checked.pat_defs.column::<1>()) {
        if let tc::Def::Const(k) = def {
            if pat_args.binary_search(p).is_err() {
                consts.push(k);
            }
        }
    }
}

fn eval_const<'n, S: super::source::NamesSource<'n>>(r: &mut Records<'_, 'n, S>, key: ItemKey) -> Result<DataRecord<Global>, Box<str>> {
    let Some((consts, prepared)) = r.consts.take() else {
        return Err(Box::from("no evaluator: the program's records hold none"));
    };
    let result = consts.value(r, prepared, key).map(super::const_at::data_record);
    r.consts = Some((consts, prepared));
    result.map_err(|error| format!("{error}").replace('\n', " ").into_boxed_str())
}

/// Generic constants (including patterns) wait for ground arguments in `const_at`.
fn const_values<'c, 'n, S: super::source::NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    bodies: impl Iterator<Item = &'c Checked<'static>>,
    statics: &mut Vec<ItemKey, Alloc<'static>>,
) -> (Vec<(ItemKey, DataRecord<Global>), Global>, Vec<(ItemKey, Box<str>), Global>) {
    let mut asked = Vec::new_in(r.store.tys.alloc());
    for c in bodies {
        body_references(c, |_| {}, &mut asked, statics);
    }
    asked.sort_unstable();
    asked.dedup();
    let mut values = Vec::with_capacity_in(asked.len(), Global);
    let mut refused = Vec::new_in(Global);
    for k in asked {
        match eval_const(r, k) {
            Ok(record) => values.push((k, record)),
            Err(why) => refused.push((k, why)),
        }
    }
    (values, refused)
}

/// The table of every trait a type in `views` names as a `dyn` principal, and of every
/// supertrait under it (each after its supertraits, by a work list: its shape hashes theirs).
/// A trait whose table cannot be made is refused by name: in a survey filed in `left_out`
/// (a vtable of it is then the builder's `NoTrait`), in a run the program's refusal.
fn dyn_principals<'v>(views: impl Iterator<Item = PTys<'v>>) -> Vec<ItemKey, Global> {
    let mut asked: Vec<ItemKey, Global> = Vec::new_in(Global);
    for v in views {
        for n in v.nodes() {
            if let tc::PNode::Dynamic(l) = *n {
                if let Some(k) = tc::object_principal(v, l) {
                    asked.push(k);
                }
            }
        }
    }
    asked.sort_unstable();
    asked.dedup();
    // Reversed so the least key is made first (deterministic, rule 25).
    asked.reverse();
    asked
}

/// Why ensuring a head [`super::heads::Want`] failed.
pub(super) enum WantError {
    Const { key: LibKey, error: super::consts::ConstFail },
    Head(super::heads::HeadError),
}

impl core::fmt::Display for WantError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            WantError::Const { key, error } => write!(f, "the constant {key:x} its head names: {error:?}"),
            WantError::Head(e) => write!(f, "{e:?}"),
        }
    }
}

/// Ensures `want` in `r.store`, evaluating any constants its signature types name
/// (`Why::NeedConst`, e.g. array lengths or const generic arguments) up to [`MOST_ADT_LENS`]
/// times: the ONE shared want-ensuring loop across object tables, lazy head loading, and statics.
pub(super) fn ensure_want<'n, S: super::source::NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    want: super::heads::Want,
) -> Result<(), WantError> {
    let mut lens = 0;
    loop {
        match r.store.ensure(r.names, r.keys, want) {
            Err(error) if lens < MOST_ADT_LENS => {
                let Some(c) = error.need_const() else { return Err(WantError::Head(error)) };
                lens += 1;
                if let Err(error) = super::check::eval_len(r, c) {
                    return Err(WantError::Const { key: c, error });
                }
            }
            Err(e) => return Err(WantError::Head(e)),
            Ok(()) => return Ok(()),
        }
    }
}

/// Add each missing trait in `asked` and its supertraits to
/// `tables` (the whole program passes an empty map once; the lazy program its own map, per
/// body, so a trait is made once per command). `asked` and `tables` are in their owner's
/// allocator (`A`, `M`); the tables' rows in `store.tys.alloc()`, the walk's scratch in
/// `store.work_alloc()`.
fn object_tables<'n, S: super::source::NamesSource<'n>, A: core::alloc::Allocator, M: core::alloc::Allocator + Clone>(
    r: &mut Records<'_, 'n, S>,
    mut asked: Vec<ItemKey, A>,
    tables: &mut HashMap<ItemKey, ObjectTable, M>,
    mut left_out: Option<&mut Vec<(Box<str>, LeftOut), Global>>,
) -> Result<(), Front2Refusal> {
    let work_alloc = r.store.work_alloc();
    let mut refused = Covariant::new(Set::new(), work_alloc);
    let mut steps = 0;
    while let Some(&k) = asked.last() {
        steps += 1;
        if tables.contains_key(&k) || refused.contains(&k) {
            asked.pop();
            continue;
        }
        let why: Result<Option<ObjectTable>, String> = (|| {
            if steps > 4 * MOST_OBJECT_TRAITS {
                return Err(String::from("more traits under its objects than the most one program's objects reach"));
            }
            let lib = r.keys.library_in(r.names, k).ok_or_else(|| String::from("no library key"))?;
            if let Err(e) = ensure_want(r, super::heads::Want::Head(lib)) {
                let s = format_scratch(r.store.work_alloc(), format_args!("its head: {e}"));
                return Err(s.0.as_str().into());
            }
            if let Err(e) = ensure_want(r, super::heads::Want::Members(lib)) {
                let s = format_scratch(r.store.work_alloc(), format_args!("its members: {e}"));
                return Err(s.0.as_str().into());
            }
            let head = r.store.maps.traits.get(&lib).ok_or_else(|| String::from("made, but no head filed under its key"))?;
            let supers_written = r.store.maps.supers.get(&lib).ok_or_else(|| String::from("made, but no supertraits filed under its key"))?;
            let view = r.store.tys.view();
            let err_super = |sk: ItemKey, detail: core::fmt::Arguments<'_>| format!("its supertrait {}: {detail}", fn_shown(r, sk));
            let mut supers = OwnedVec::with_capacity_in(supers_written.len(), r.store.tys.alloc());
            let mut super_tys: Option<PortableTys<'static>> = None;
            let mut copied: OwnedVec<'static, PTy> = OwnedVec::new_in(r.store.work_alloc());
            let mut waiting = false;
            for &(s, args) in supers_written.iter() {
                let sk = checker_of(s);
                let written = view.list(args).map_err(|e| err_super(sk, format_args!("arguments: {e:?}")))?;
                // `Self` is the first argument (always the trait's own `Self`); each one after
                // it is copied as a portable type tree parameterized over this trait's own
                // parameters (`Self` 0, its parameters from 1): both bare parameters
                // (`FnMut<Args>: FnOnce<Args>`) and concrete/compound types
                // (`Buffer: AsRef<[u8]>`, `Sub<T>: Super<Option<T>>`). The builder composes
                // them down the tree (blaze-build vtable.rs `Shape::of`).
                let span = if written.len() > 1 {
                    let tys = super_tys.get_or_insert_with(|| PortableTys::new_in(r.store.tys.alloc()));
                    copied.clear();
                    for &a in written.iter().skip(1) {
                        let c = tys.copy_from(view, a, None).map_err(|e| err_super(sk, format_args!("argument: {e:?}")))?;
                        copied.push_in(c);
                    }
                    if tys.view().nodes().any(|n| matches!(n, tc::PNode::Infer | tc::PNode::Error | tc::PNode::Future(..))) {
                        return Err(err_super(sk, format_args!("non-portable argument type")));
                    }
                    tys.intern_list(&copied).map_err(|e| err_super(sk, format_args!("arguments: {e:?}")))?
                } else {
                    List::EMPTY
                };
                if refused.contains(&sk) {
                    return Err(err_super(sk, format_args!("has no table")));
                }
                if !tables.contains_key(&sk) {
                    asked.push(sk);
                    waiting = true;
                }
                supers.push_in(blaze_build::vtable::ObjectSuper { trait_: sk, args: span });
            }
            if waiting {
                return Ok(None);
            }
            let allow_by_value_self = r.index.lang("fn_once").is_some_and(|l| checker_of(l) == k)
                || r.index.lang("async_fn_once").is_some_and(|l| checker_of(l) == k);
            let mut methods = OwnedVec::with_capacity_in(head.members.len(), r.store.tys.alloc());
            for m in head.members.iter() {
                let dispatch = match &m.shape {
                    tc::dyn_compat::MemberShape::Fn(f) => method_dispatch(m, f, allow_by_value_self),
                    tc::dyn_compat::MemberShape::Unread(u) => return Err(format!("a member the front end could not read ({u:?})")),
                    tc::dyn_compat::MemberShape::Const | tc::dyn_compat::MemberShape::Type { .. } => continue,
                };
                let item = head.fns.iter().find(|(n, _)| *n == m.name).map(|(_, f)| *f).ok_or_else(|| String::from("a method with no fn filed under its name"))?;
                methods.push_in(blaze_build::vtable::ObjectMethod { item, dispatch });
            }
            // Version 5 hashes supertrait arguments with the canonical DAG stream of
            // code entry read answer 3. This raw hasher does not inherit its domain.
            let mut h = blaze_ids::Hasher::new("blaze-ladder front2 object trait 5");
            h.update(&k.0.to_le_bytes());
            for m in methods.iter() {
                let tag: u8 = match m.dispatch {
                    blaze_build::vtable::MethodDispatch::None => 0,
                    blaze_build::vtable::MethodDispatch::Direct => 1,
                    blaze_build::vtable::MethodDispatch::ByValueShim => 2,
                };
                h.update(&m.item.0.to_le_bytes()).update(&[tag]);
            }
            let super_view = super_tys.as_ref().map_or(PTys::EMPTY, PortableTys::view);
            for s in supers.iter() {
                let below = tables.get(&s.trait_).map_or([0; 32], |t| t.shape.0);
                h.update(&s.trait_.0.to_le_bytes()).update(&below).update(&s.args.len.to_le_bytes());
                let list = super_view.list(s.args).map_err(|e| err_super(s.trait_, format_args!("arguments: {e:?}")))?;
                for &a in list {
                    crate::code_records::reads::term(&mut h, a, super_view, r.store.work_alloc())
                        .map_err(|e| err_super(s.trait_, format_args!("argument digest: {e:?}")))?;
                }
            }
            Ok(Some(ObjectTable { supers, super_tys, methods, shape: h.finish() }))
        })();
        match why {
            Ok(None) => {}
            Ok(Some(t)) => {
                asked.pop();
                tables.insert(k, t);
            }
            Err(why) => {
                asked.retain(|a| *a != k);
                with alloc = work_alloc { refused.insert(k); }
                let (trait_, why) = (fn_shown(r, k).into_boxed_str(), why.into_boxed_str());
                match left_out.as_deref_mut() {
                    Some(out) => {
                        let class = format!("object trait: {why}").into_boxed_str();
                        out.push((trait_, LeftOut::named(class, Front2Refusal::ObjectTrait { trait_: super::item_shown::refused(r, k), why })));
                    }
                    None => return Err(Front2Refusal::ObjectTrait { trait_: super::item_shown::refused(r, k), why }),
                }
            }
        }
    }
    Ok(())
}

type RowPathEntry = (ItemKey, Result<super::row_path::RowPath, super::row_path::NoRowPath>);

struct ProgramAssets {
    values: Vec<(ItemKey, DataRecord<Global>), Global>,
    statics: super::statics::Statics,
    objects: HashMap<ItemKey, ObjectTable, Global>,
}

struct ReloweredBodies<'n> {
    tys: PortableTys<'static>,
    main: OwnedVec<'static, (Body<'n>, Checked<'static>, super::row_path::RowPath)>,
    bodies: OwnedVec<'static, (Body<'n>, Checked<'static>, super::row_path::RowPath)>,
    spec_lowered: OwnedVec<
        'static,
        (ItemKey, OwnedVec<'static, PTy>, Body<'n>, Checked<'static>, super::row_path::RowPath),
    >,
}

struct TabledProgram<'n> {
    fns: Vec<Tabled<'n>, Global>,
    by_key: HashMap<ItemKey, usize, Global>,
    entry: Option<usize>,
    inline_for_specs: OwnedVec<'static, super::inline_for::SpecRow>,
    langs: [(LangItem, Option<ItemKey>); SEAM_LANGS.len()],
}

struct MakeState<'a, 'n> {
    prepared: &'n Prepares<'n>,
    left_out: Option<&'a mut Vec<(Box<str>, LeftOut), Global>>,
    alloc: Alloc<'static>,
    roots: OwnedVec<'static, LibKey>,
    start2: Option<super::start::Entry2>,
    tests: bool,
    mains: OwnedVec<'static, Body<'n>>,
    checked: OwnedVec<'static, Option<Checked<'static>>>,
    recipes: Vec<super::coroutine_recipes::RecipeRow, Global>,
    shapes: Vec<Result<EntryShape, TestEntryRefusal>, Global>,
    also: OwnedVec<'static, ItemKey>,
    termination_report_fn: Option<ItemKey>,
    inline_specs: OwnedVec<'static, super::inline_for::SpecializedBody<'n>>,
    reached_by_crate: Vec<(usize, usize), Global>,
    edges: Vec<(ItemKey, ItemKey), Global>,
    bodiless: OwnedVec<'static, RowPathEntry>,
    ctors: OwnedVec<'static, RowPathEntry>,
    declared: OwnedVec<'static, RowPathEntry>,
    left: HashMap<ItemKey, Box<str>, Global>,
}

impl<'a, 'n> MakeState<'a, 'n> {
    #[inline(never)]
    fn resolve_start_roots(
        &mut self,
        names: &'n Names<'n>,
        starts: Starts<'_>,
        store: &mut Store<'n>,
        keys: &mut super::keys::Keys,
    ) -> Result<(), Front2Refusal> {
        let alloc = self.alloc;
        self.tests = match starts {
            Starts::Main => {
                let written = Written { kind: PathKind::Plain, segments: &["main"] };
                // A miss behind a failed call (D104's implicit `::std::main` that took no arm)
                // names that call and why (blaze-scope failed_call.rs), never "no `main`"; one
                // behind an attribute call that wrote no `main` names that call (main_call.rs).
                let root = names.try_root(0).ok_or(Front2Refusal::StartFact { krate: 0, what: "its root module" })?;
                let found = names::path(names, root, Namespace::Values, written, alloc).map_err(|error| {
                    match blaze_scope::failed_call::FailedCall::of(names, &error, "main") {
                        Some(failed) => Front2Refusal::MainNotWritten {
                            call: failed.call,
                            module: failed.module,
                            path: failed.path.into(),
                            implicit: failed.implicit,
                            diagnostic: failed.failed.diagnostic,
                            notes: failed.failed.notes().into(),
                        },
                        None => match blaze_scope::main_call::MainCall::of(names, 0) {
                            Some(taken) => Front2Refusal::MainTakenBy { call: taken.call, path: taken.path.into(), implicit: taken.implicit, why: taken.why },
                            None => Front2Refusal::NoMain,
                        },
                    }
                })?;
                let rust_main: LibKey = found.whole(1).ok_or(Front2Refusal::NoMain)?.key;
                // The process's entry: an exported one ([`exported_entry`]); else the root's
                // start by THE rule the record walk takes too (run_entry.rs `RootStart`, decided
                // once from crate 0's `Implicit::std` and root attributes): a blaze-edition root
                // that exports nothing is refused by name, never started at its `main`
                // directly; a Rust root starts through the `#[lang = "start"]` the program links
                // (start.rs `linked_lang_start`, Rust's rule), else at its `fn main` directly (a
                // program that links no std). The walk and `entry()` start at its root.
                // The rule is [`start_of`], which `blaze run` asks too before anything is built
                // (run.rs `entry_start`): one home.
                let entry = match start_of(names, alloc)? {
                    StartOf::Exported(e) => e,
                    StartOf::LangStart(lang_start) => super::start::Entry2::Rust(super::start::rust_start(names, lang_start, rust_main, store, keys)?),
                    StartOf::Direct => super::start::Entry2::Direct(rust_main),
                };
                self.roots.push_in(entry.root());
                self.start2 = Some(entry);
                false
            }
            Starts::Tests(list) | Starts::Within { roots: list, .. } => {
                self.roots.extend_from_slice_in(list);
                true
            }
        };
        Ok(())
    }

    #[inline(never)]
    fn lower_root_bodies(&mut self, records: &mut Records<'_, 'n>, within_survey: bool) -> Result<(), Front2Refusal> {
        let alloc = self.alloc;
        let mut mains = OwnedVec::with_capacity_in(self.roots.len(), alloc);
        let mut kept = OwnedVec::with_capacity_in(self.roots.len(), alloc);
        for &lib in self.roots.iter() {
            // An entry declared in a block (super::nested_exports): the bodies around it are
            // lowered first, outermost first, so each keeps its local items (locals.rs
            // `Locals::keep`, which runs before the body's check) and the entry's head and text
            // are known. An enclosing body's refusal stops the run, named (no quiet pass;
            // coordinator's ruling 19:1x).
            let mut lowered = Ok(());
            for &outer in super::nested_exports::enclosing_bodies(records.names, alloc, lib)?.iter() {
                if let Err(e) = lower_made(records, self.prepared, LowerTarget::Free(outer)) {
                    lowered = Err(e);
                    break;
                }
            }
            let lowered = lowered.and_then(|()| lower_made(records, self.prepared, LowerTarget::Free(lib)));
            match (lowered, self.left_out.as_deref_mut()) {
                (Ok(m), _) => {
                    mains.push_in(m);
                    kept.push_in(lib);
                }
                // A survey limited by `Within` (its roots are every fn of some crates, no suite's
                // rows): a root that does not lower is filed and left out, as a reached fn is.
                (Err(e), Some(out)) if within_survey => {
                    // By its path, as every reached fn's row is (`fn_shown`), so a census files
                    // it by its crate; its key only when the names hold no path.
                    let item = super::item_shown::ItemShown::of_lib(records.names, lib);
                    let shown: Box<str> = item.path().map_or_else(|| item.boxed(), Into::into);
                    out.push((shown, LeftOut::named("lower: root".into(), Front2Refusal::Lower(e))));
                }
                (Err(e), _) => return Err(Front2Refusal::Lower(e)),
            }
        }
        self.roots = kept;
        self.mains = mains;
        Ok(())
    }

    #[inline(never)]
    fn check_root_bodies(&mut self, records: &mut Records<'_, 'n>) -> Result<(), Front2Refusal> {
        // In a survey a root that does not check is filed and left out, and the walk goes on
        // from what it calls by name: what is reachable is surveyed whatever the root is.
        let mut checked = OwnedVec::with_capacity_in(self.mains.len(), self.alloc);
        for m in self.mains.iter_mut() {
            let checked_res = if m.typeck.inline_fors.is_empty() {
                let s = Spelling::of_body(m).map_err(Front2Refusal::Spell)?;
                let scope = m.scope(&s);
                check_body(records, m, &scope)
            } else {
                super::inline_for::unroll_concrete_body(records, self.prepared, m)
            };
            let done = checked_res.and_then(|mut c| {
                if !publish_exec(m, &mut c, self.alloc)? {
                    return Ok(None);
                }
                super::coroutine_recipes::recipes_of(records, m, &c, &mut self.recipes, self.alloc)
                    .map_err(|error| CheckFail::Check { owner: m.owner, error })?;
                Ok(Some(c))
            });
            checked.push_in(match done {
                Ok(c) => c,
                Err(e) => match self.left_out.as_deref_mut() {
                    Some(out) => {
                        let d = format!("{e:?}");
                        let class = format!("check: {}", d.split(['(', ' ', '{']).next().unwrap_or(&d));
                        let whole = format!("{e}").into_boxed_str();
                        let row = LeftOut::reached(records, class.into_boxed_str(), whole, Front2Refusal::Check(e));
                        out.push((fn_shown(records, m.owner).into_boxed_str(), row));
                        None
                    }
                    None => return Err(Front2Refusal::Check(e)),
                },
            });
        }
        self.checked = checked;
        Ok(())
    }

    #[inline(never)]
    fn collect_extra_roots(&mut self, records: &mut Records<'_, 'n>, linked: &super::linked::Linked) -> Result<(), Front2Refusal> {
        // A test's entry, from its head alone (test_entry.rs): a refusal is that test's own (the
        // runner fails it by name; the rest of the suite goes on). A `Report` entry's `report`
        // fn is a root of the walk, so it is tabled and in the test's reach.
        if self.tests {
            let mut has_report = false;
            for (m, &lib) in self.mains.iter().zip(self.roots.iter()) {
                let shape = super::test_entry::entry_shape(records, lib, m.owner);
                if let Ok(EntryShape::Report { report, .. }) = shape {
                    self.also.push_in(report);
                    has_report = true;
                }
                self.shapes.push(shape);
            }
            if has_report {
                if let Some(term_lib) = records.index.lang(super::test_entry::TERMINATION_LANG) {
                    if records.store.ensure(records.names, records.keys, super::heads::Want::Members(term_lib)).is_ok() {
                        if let Ok(term_key) = records.keys.item(term_lib) {
                            self.termination_report_fn = records.keys.filed_member(term_key, MemberKind::Fn, "report");
                        }
                    }
                }
            }
            self.also.sort_unstable();
            self.also.dedup();
        }
        // A Rust program's start: `lang_start` is reached beside `main` like any fn it calls;
        // its instance at `T` is the builder's (LADDER.md L1b).
        if let Some(super::start::Entry2::Rust(s)) = self.start2 {
            let k = records.keys.item(s.lang_start).map_err(|clash| Front2Refusal::Unchecked {
                function: "lang_start".into(),
                class: "key clash".into(),
                first: format!("{clash}").into_boxed_str(),
            })?;
            self.also.push_in(k);
        }
        // The program's compiler_builtins soft-float routines (builtins_shim.rs): an `f128`
        // operation is a call of one, made by the emitter's legalize, so no body names them;
        // each found one is reached beside the roots, so its row and body are the build's
        // (run.rs `build_from` binds them as the record walk does, run/make_one.rs).
        let builtins = super::builtins_shim::find(records.names, linked.roots(), self.alloc);
        for r in blaze_lir::legalize::SoftFloat::ALL {
            let Some(lib) = builtins.lib(r) else { continue };
            let k = records.keys.item(lib).map_err(|clash| Front2Refusal::Unchecked {
                function: r.symbol().into(),
                class: "key clash".into(),
                first: format!("{clash}").into_boxed_str(),
            })?;
            self.also.push_in(k);
        }
        Ok(())
    }

    #[inline(never)]
    fn reach_and_specialize(
        &mut self,
        records: &mut Records<'_, 'n>,
        starts: Starts<'_>,
    ) -> Result<super::reach::Census<'n>, Front2Refusal> {
        let mut spells = OwnedVec::with_capacity_in(self.mains.len(), self.alloc);
        for m in self.mains.iter() {
            spells.push_in(Spelling::of_body(m).map_err(Front2Refusal::Spell)?);
        }
        let mut scopes = OwnedVec::with_capacity_in(self.mains.len(), self.alloc);
        for (m, s) in self.mains.iter().zip(spells.iter()) {
            scopes.push_in(m.scope(s));
        }
        let mut walk_from = Vec::with_capacity_in(self.mains.len(), Global);
        for ((m, c), scope) in self.mains.iter().zip(self.checked.iter_mut()).zip(scopes.iter()) {
            let first = match c {
                Some(c) => First::CheckedBody(m, c),
                None => First::Unchecked(m),
            };
            if m.typeck.fn_mode == tc::FnMode::Exec {
                walk_from.push(Start { owner: m.owner, first, scope });
            }
        }
        let within = match starts {
            Starts::Within { within, .. } => within,
            Starts::Main | Starts::Tests(_) => super::reach::Within::ALL,
        };
        let mut census = reach_all(records, self.prepared, walk_from, &self.also, within);
        if census.capped {
            let entry = self.mains.first().map_or_else(|| "the suite's tests".into(), |m| fn_shown(records, m.owner).into_boxed_str());
            let report = super::reach::capped_report(records, &census).into_boxed_str();
            return Err(Front2Refusal::Capped { entry, queued: census.queued, cap: census.cap, items: census.items, forced: census.forced, report });
        }
        // Specialize any reached generic `inline for` functions at every concrete call site and
        // merge newly discovered callees into `census`.
        self.inline_specs = super::inline_for::specialize_generic_inline_fors(records, self.prepared, &self.mains, &mut self.checked, &mut census)
            .map_err(Front2Refusal::Check)?;
        self.reached_by_crate = super::reach::by_crate(records, &census.fns);
        Ok(census)
    }

    #[inline(never)]
    fn classify_reached_fns(&mut self, records: &Records<'_, 'n>, census: &mut super::reach::Census<'n>) -> Result<(), Front2Refusal> {
        // Every fn the walk met is checked clean, or the program is refused by its first one
        // that is not: a fn with any diagnostic or gap is never built.
        // Each row's path, or why none is built: decided per fn by `tabled::left_out_or_stop`
        // in the table loop below (a survey files it and goes on), never returned from here.
        for (k, outcome) in census.fns.iter_mut() {
            match outcome {
                Reached::Failed { class, detail, refusal } if let Some(out) = self.left_out.as_deref_mut() => {
                    // The cause a caller's build names ([`RunError::LeftOut`]'s `why`): the class
                    // and its WHOLE detail, on one line (rule 19: an error names the thing; a cut
                    // at 160 characters hid the failing goal of Class O, 2026-11-16).
                    let mut why = blaze_own::String::with_capacity_in(class.len() + 2 + detail.len(), self.alloc);
                    why.push_str(class);
                    why.push_str(": ");
                    for c in detail.chars() {
                        why.push(if c == '\n' { ' ' } else { c });
                    }
                    self.left.insert(*k, why.as_str().into());
                    // The row keeps the walk's typed refusal (program/left_out.rs); a site that
                    // named its cause by text only keeps the refusal a run stops with.
                    let refusal = match refusal.take() {
                        Some(r) => *r,
                        None => Front2Refusal::Unchecked { function: super::item_shown::refused(records, *k), class: (&**class).into(), first: (&**detail).into() },
                    };
                    let row = LeftOut::reached(records, core::mem::take(class), core::mem::take(detail), refusal);
                    out.push((fn_shown(records, *k).into_boxed_str(), row));
                }
                Reached::Failed { class, detail, .. } => {
                    return Err(Front2Refusal::Unchecked {
                        function: super::item_shown::refused(records, *k),
                        class: core::mem::take(class),
                        first: core::mem::take(detail),
                    });
                }
                Reached::NoBody => self.bodiless.push_in((*k, super::row_path::row_path_of(records, *k))),
                // A ctor is the language's: tabled as one, the build makes its value.
                Reached::Ctor => self.ctors.push_in((*k, super::row_path::row_path_of(records, *k))),
                // A call on a parameter or `dyn` is resolved by the back half at the instance,
                // to an impl fn the walk tabled (reach.rs `Instances`); the trait's fn itself is
                // tabled as declared: the build reads its ABI at the call before resolving it.
                Reached::AtInstance | Reached::AtObject => self.declared.push_in((*k, super::row_path::row_path_of(records, *k))),
                Reached::Checked => {}
            }
        }
        // A trait's fn called on a concrete type (`?`'s `Try::branch` on a `Result`, a path
        // call `Tr::f(&x)`) is named by the call as the trait's: the back half reads its ABI at
        // the call, then resolves it to the impl's fn the walk reached. Tabled as declared.
        let mut met = Covariant::new(Set::new(), self.alloc);
        for &(key, _) in census.fns.iter() {
            with alloc = self.alloc { met.insert(key); }
        }
        for m in self.mains.iter() {
            with alloc = self.alloc { met.insert(m.owner); }
        }
        for c in self.checked.iter().flatten().chain(census.bodies.iter().map(|(_, c)| c)).chain(self.inline_specs.iter().map(|s| &s.checked)) {
            for &item in c.callees.column::<1>() {
                let of_trait = matches!(records.keys.origin(item), Some(super::keys::Origin::Member { container, kind: MemberKind::Fn, .. }) if !records.store.impls.contains_key(container));
                if of_trait && (with alloc = self.alloc { met.insert(item) }) {
                    self.declared.push_in((item, super::row_path::row_path_of(records, item)));
                }
            }
        }
        // If any test of a suite is entered through the report shim, table `Termination::report`
        // as a declared trait fn so whole-program builds can read its signature and ABI.
        if let Some(report_fn) = self.termination_report_fn {
            let inserted = with alloc = self.alloc { met.insert(report_fn) };
            if inserted {
                self.declared.push_in((report_fn, super::row_path::row_path_of(records, report_fn)));
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn ensure_program_adts(
        &mut self,
        records: &mut Records<'_, 'n>,
        census_bodies: &[(Body<'n>, Checked<'static>)],
    ) -> Result<(), Front2Refusal> {
        // Every ADT a type of the program names has its row before the build: the back half
        // lays out each type it meets (an impl's signature's `ControlFlow<..>` too, which no
        // body's check needed the row of). Rounds, as a row's fields name more ADTs.
        // In a survey a row that cannot be made is filed in `left_out` and given up on: the
        // builder then refuses each type naming it, by name.
        let mut given_up = Covariant::new(Set::new(), self.alloc);
        for round in 0.. {
            let mut missing = Covariant::new(CapVec::new(), self.alloc);
            let views = core::iter::once(records.store.tys.view())
                .chain(self.checked.iter().flatten().map(|c| c.types.view()))
                .chain(census_bodies.iter().map(|(_, c)| c.types.view()))
                .chain(self.inline_specs.iter().map(|s| s.checked.types.view()));
            for v in views {
                for n in v.nodes() {
                    if let tc::PNode::Adt(k, _) = n {
                        if !records.store.adts.contains_key(k) && !given_up.contains(k) {
                            with alloc = self.alloc { missing.push(*k); }
                        }
                    }
                }
            }
            if let Some(lib) = records.index.lang("panic_location") {
                let k = super::keys::asked_key(records.names, lib);
                if !records.store.adts.contains_key(&k) && !given_up.contains(&k) {
                    with alloc = self.alloc { missing.push(k); }
                }
            }
            missing.sort_unstable();
            dedup_sorted(&mut missing);
            let Some(&first) = missing.first() else { break };
            if round == super::reach::MOST_FNS {
                return Err(Front2Refusal::AdtRow { adt: super::item_shown::refused(records, first), why: "rows still missing after the most rounds".into() });
            }
            for &k in missing.iter() {
                let why: Option<Box<str>> = match records.keys.library_in(records.names, k) {
                    None => Some("no library key".into()),
                    Some(lib) => match ensure_want(records, super::heads::Want::Adt(lib)) {
                        Err(e) => Some(format!("{e}").into_boxed_str()),
                        Ok(()) if !records.store.adts.contains_key(&k) => Some("made, but no row filed under its key".into()),
                        Ok(()) => None,
                    },
                };
                let Some(why) = why else { continue };
                let adt = fn_shown(records, k).into_boxed_str();
                match self.left_out.as_deref_mut() {
                    Some(out) => {
                        let cut = why.char_indices().nth(160).and_then(|(i, _)| why.get(..i)).unwrap_or(&why);
                        let class = format!("ADT row: {cut}").into_boxed_str();
                        self.left.insert(k, (&*class).into());
                        out.push((adt, LeftOut::named(class, Front2Refusal::AdtRow { adt: super::item_shown::refused(records, k), why })));
                        with alloc = self.alloc { given_up.insert(k); }
                    }
                    None => return Err(Front2Refusal::AdtRow { adt: super::item_shown::refused(records, k), why }),
                }
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn populate_consts_statics_objects(
        &mut self,
        records: &mut Records<'_, 'n>,
        census_bodies: &[(Body<'n>, Checked<'static>)],
    ) -> Result<ProgramAssets, Front2Refusal> {
        let bodies = self.checked.iter().flatten()
            .chain(census_bodies.iter().map(|(_, c)| c))
            .chain(self.inline_specs.iter().map(|s| &s.checked));
        let mut static_keys = Vec::new_in(self.alloc);
        let (values, refused) = const_values(records, bodies.clone(), &mut static_keys);
        for (k, why) in refused {
            let constant = fn_shown(records, k).into_boxed_str();
            match self.left_out.as_deref_mut() {
                Some(out) => {
                    let class = format!("constant: {why}").into_boxed_str();
                    self.left.insert(k, (&*class).into());
                    out.push((constant, LeftOut::named(class, Front2Refusal::Const { constant: super::item_shown::refused(records, k), why })));
                }
                None => return Err(Front2Refusal::Const { constant: super::item_shown::refused(records, k), why }),
            }
        }
        let statics = made_statics(records, static_keys, self.left_out.as_deref_mut(), &mut self.left)?;
        let views = core::iter::once(records.store.tys.view()).chain(bodies.map(|c| c.types.view()));
        let asked = dyn_principals(views);
        let mut objects: HashMap<ItemKey, ObjectTable, Global> = HashMap::new_in(Global);
        object_tables(records, asked, &mut objects, self.left_out.as_deref_mut())?;
        Ok(ProgramAssets { values, statics, objects })
    }

    #[inline(never)]
    fn relower_program_bodies(
        &mut self,
        records: &mut Records<'_, 'n>,
        census: super::reach::Census<'n>,
    ) -> Result<ReloweredBodies<'n>, Front2Refusal> {
        self.recipes.extend(census.recipes);
        super::coroutine_recipes::sort(&mut self.recipes);
        // The walk's steps, sorted and once each: what a test's reach is read from.
        let mut edges = census.edges;
        edges.sort_unstable();
        edges.dedup();
        self.edges = edges;

        let alloc = self.alloc;
        let checked = core::mem::replace(&mut self.checked, OwnedVec::new_in(alloc));
        let inline_specs = core::mem::replace(&mut self.inline_specs, OwnedVec::new_in(alloc));
        let census_bodies = census.bodies;
        // Each checked root's and each reached body's row path, or why none is built, in the
        // order they are lowered again below; `None`: a root that did not check.
        let mut main_paths = OwnedVec::with_capacity_in(self.mains.len(), alloc);
        for (m, c) in self.mains.iter().zip(checked.iter()) {
            main_paths.push_in(c.as_ref().map(|_| super::row_path::row_path_of(records, m.owner)));
        }
        let mut body_paths = OwnedVec::with_capacity_in(census_bodies.len(), alloc);
        for (b, _) in census_bodies.iter() {
            body_paths.push_in(super::row_path::row_path_of(records, b.owner));
        }
        let mut spec_paths = OwnedVec::with_capacity_in(inline_specs.len(), alloc);
        for s in inline_specs.iter() {
            spec_paths.push_in(super::row_path::row_path_of(records, s.orig));
        }
        // One table for the back half, which reads every body and record from one: the
        // records' table, then each body lowered again into it in the order tabled. (A checked
        // body's own table is a copy of the records' at its lowering, so two bodies' own types
        // would share indices; the records' table never holds a body's type.)
        // A table error names the first root (the crate's root module when a suite has none).
        let table_item = self.roots.first().copied().or_else(|| records.names.try_root(0))
            .ok_or(Front2Refusal::StartFact { krate: 0, what: "its root module" })?;
        let mut tys = records.store.tys.fork_in(alloc).map_err(|error| Front2Refusal::Lower(BodyError::Table { item: table_item, error }))?;
        // A bodied fn is lowered again only when its row path is built; no path, or a body that
        // does not lower again, is that ONE fn's refusal (tabled.rs `lowered_row`), decided
        // where every fn's is (`left_out_or_stop`): a survey files it and goes on, a run stops.
        let mut main = OwnedVec::with_capacity_in(self.mains.len(), alloc);
        for ((m, c), path) in self.mains.iter().zip(checked.into_items()).zip(main_paths.into_items()) {
            let (Some(c), Some(path)) = (c, path) else { continue };
            match tabled::lowered_row(records.names, self.prepared, records.keys, records.store, m, &mut tys, path) {
                Ok((body, path)) => main.push_in((body, c, path)),
                Err((shown, refusal)) => tabled::left_out_or_stop(m.owner, shown, refusal, &mut self.left, self.left_out.as_deref_mut())?,
            }
        }
        let mut bodies = OwnedVec::with_capacity_in(census_bodies.len(), alloc);
        for ((b, c), path) in census_bodies.into_iter().zip(body_paths.into_items()) {
            match tabled::lowered_row(records.names, self.prepared, records.keys, records.store, &b, &mut tys, path) {
                Ok((body, path)) => bodies.push_in((body, c, path)),
                Err((shown, refusal)) => tabled::left_out_or_stop(b.owner, shown, refusal, &mut self.left, self.left_out.as_deref_mut())?,
            }
        }
        let mut spec_lowered = OwnedVec::with_capacity_in(inline_specs.len(), alloc);
        for (s, path) in inline_specs.into_items().zip(spec_paths.into_items()) {
            match tabled::lowered_row(records.names, self.prepared, records.keys, records.store, &s.body, &mut tys, path) {
                Ok((body, path)) => spec_lowered.push_in((s.orig, s.args, body, s.checked, path)),
                Err((shown, refusal)) => tabled::left_out_or_stop(s.spec_key, shown, refusal, &mut self.left, self.left_out.as_deref_mut())?,
            }
        }
        Ok(ReloweredBodies { tys, main, bodies, spec_lowered })
    }

    #[inline(never)]
    fn table_program_fns(
        &mut self,
        names: &'n Names<'n>,
        front: &Front2<'n>,
        store: &Store<'n>,
        relowered: ReloweredBodies<'n>,
    ) -> Result<(PortableTys<'static>, TabledProgram<'n>), Front2Refusal> {
        let ReloweredBodies { tys, main, bodies, spec_lowered } = relowered;
        let alloc = self.alloc;
        let bodiless = core::mem::replace(&mut self.bodiless, OwnedVec::new_in(alloc));
        let ctors = core::mem::replace(&mut self.ctors, OwnedVec::new_in(alloc));
        let declared = core::mem::replace(&mut self.declared, OwnedVec::new_in(alloc));
        // `main`'s program enters at row 0 (none when a survey left `main` out above); a
        // suite's rows are entered by the launcher, each by its test's row (program/suite.rs),
        // so it has no one entry.
        let mut entry = if self.tests { None } else { main.first().map(|_| 0) };
        let g = Global;
        let mut fns = Vec::with_capacity_in(main.len() + bodies.len() + bodiless.len(), g);
        let mut by_key = HashMap::new_in(g);
        let all = main.into_items().chain(bodies.into_items());
        let mut inline_for_specs = OwnedVec::with_capacity_in(spec_lowered.len(), alloc);
        let bodied = all.map(|(body, checked, path)| (body.owner, Some((body, checked)), Ok(path), false, None));
        let bodiless = bodiless.into_items().map(|(k, path)| (k, None, path, false, None));
        let declared = declared.into_items().map(|(k, path)| (k, None, path, true, None));
        let specs = spec_lowered.into_items().map(|(orig, args, body, checked, path)| {
            (body.owner, Some((body, checked)), Ok(path), false, Some((orig, args)))
        });
        let rows = bodied.chain(bodiless).chain(declared).chain(specs);
        for (index, (key, body, path, of_trait, spec)) in rows.enumerate() {
            match tabled::table_one(names, &front.keys, store, front.index.scope(), key, body, path, of_trait) {
                tabled::Verdict::Tabled(row) => {
                    if let Some((orig, args)) = spec {
                        inline_for_specs.push_in(super::inline_for::SpecRow { orig, args, row: fns.len() });
                    }
                    by_key.insert(key, fns.len());
                    fns.push(row);
                }
                tabled::Verdict::LeftOut { path, refusal } => {
                    tabled::left_out_or_stop(key, path, refusal, &mut self.left, self.left_out.as_deref_mut())?;
                    // If the survey left out main, row zero belongs to some other function.
                    if index == 0 {
                        entry = None;
                    }
                }
            }
        }
        for (key, path) in ctors.into_items() {
            let path = match path {
                Ok(path) => path,
                Err(no) => {
                    tabled::left_out_or_stop(key, no.item.boxed(), Front2Refusal::NoRowPath(no), &mut self.left, self.left_out.as_deref_mut())?;
                    continue;
                }
            };
            // A ctor with no row in the store is that ONE ctor's refusal: a survey files it and
            // goes on (a call of it is then a refused callee), a run stops, named.
            if !store.ctors.contains_key(&key) {
                let function = path.into_text();
                tabled::left_out_or_stop(key, (&*function).into(), Front2Refusal::NoHead { function }, &mut self.left, self.left_out.as_deref_mut())?;
                continue;
            }
            by_key.insert(key, fns.len());
            let at = head_abi::placed_ctor(names, front.keys.library_in(names, key));
            let none = "".into();
            fns.push(Tabled { key, body: None, checked: None, kind: FnKind::Ctor, path: path.into_text(), at, abi: Abi::Rust, nounwind: false, track_caller: false, fn_attrs: blaze_lir::func::FnAttrs::default(), symbol: none, export: None, lits: Literals::new(alloc), intrinsic: None });
        }
        let mut langs = [(LangItem::Drop, None); SEAM_LANGS.len()];
        for (slot, item) in langs.iter_mut().zip(SEAM_LANGS) {
            *slot = (item, lang_of(front, item).map_err(|l| Front2Refusal::Lang { item: l.item, why: l.why })?);
        }
        Ok((tys, TabledProgram { fns, by_key, entry, inline_for_specs, langs }))
    }
}

impl<'n> Front2Program<'n> {
    /// `main` of the program's crate (index 0 of `names`), lowered and checked; refused by name
    /// where the back half would ask what front2 cannot answer yet.
    /// `frame` is the caller's, alive for the command (`Front2::new`); `alloc` is the check's,
    /// handed down from the program's entry (`'static`, as the head store's tables are).
    pub fn new(names: &'n Names<'n>, frame: &'n blaze_mem::Frame, user: &[SourceFile<'_>], alloc: Alloc<'static>) -> Result<Front2Program<'n>, Front2Refusal> {
        Self::make(names, frame, user, None, alloc)
    }

    /// Where the process starts ([`super::start::Entry2`]): what the builder makes the C entry
    /// from (LADDER.md L1b); `None` for a test unit's suite.
    pub fn start(&self) -> Option<super::start::Entry2> {
        self.start
    }
    /// The program with every fn that checks clean tabled and every other one LEFT OUT (each
    /// named in `left_out` with its cause), for a survey of what the back half builds
    /// ([`crate::run::build_survey`]); never run: a left-out fn's caller cannot be built.
    pub fn survey(names: &'n Names<'n>, frame: &'n blaze_mem::Frame, user: &[SourceFile<'_>], left_out: &mut Vec<(Box<str>, LeftOut), Global>, alloc: Alloc<'static>) -> Result<Front2Program<'n>, Front2Refusal> {
        Self::make(names, frame, user, Some(left_out), alloc)
    }

    /// [`Front2Program::survey`] from given ROOTS (each a fn's library key, of any crate): one
    /// walk from all of them, every fn reached that checks clean tabled and every other one left
    /// out. For a census of what the back half builds of a program whose `main` is not crate
    /// 0's (blaze-real's `tempo_build` example: a workspace's binary). Never run: the program has
    /// no entry, so [`crate::run::build_survey`] builds every clean non-generic fn and each
    /// generic one at the instances the built bodies call it at.
    /// `body_sources` is what a body's macro calls expand with (the crates' environment, texts
    /// and proc-macro runner: [`super::body_host::BodySources`], the item-level expansion's), as
    /// the command's program has it (`set_body_sources`); `None` refuses each body `env!`,
    /// include and proc macro by name.
    pub fn survey_from(
        names: &'n Names<'n>,
        frame: &'n blaze_mem::Frame,
        user: &[SourceFile<'_>],
        roots: &[LibKey],
        left_out: &mut Vec<(Box<str>, LeftOut), Global>,
        body_sources: Option<&'n dyn super::body_host::BodySources>,
        alloc: Alloc<'static>,
    ) -> Result<Front2Program<'n>, Front2Refusal> {
        Self::make_from(names, frame, user, Some(left_out), Starts::Tests(roots), body_sources, alloc).map(|made| made.program)
    }

    /// [`Front2Program::survey_from`] limited by `within` (reach.rs [`super::reach::Within`]):
    /// only fns of its crates are lowered, checked and walked (another crate's fn is a left-out
    /// row of class [`super::reach::OUTSIDE`], so the builds survey builds none of it), and a
    /// root that does not lower is a left-out row (`lower: root`), not the survey's stop.
    #[expect(clippy::too_many_arguments, reason = "survey_from's inputs and the limit, each read once")]
    pub fn survey_within(
        names: &'n Names<'n>,
        frame: &'n blaze_mem::Frame,
        user: &[SourceFile<'_>],
        roots: &[LibKey],
        within: super::reach::Within<'_>,
        left_out: &mut Vec<(Box<str>, LeftOut), Global>,
        body_sources: Option<&'n dyn super::body_host::BodySources>,
        alloc: Alloc<'static>,
    ) -> Result<Front2Program<'n>, Front2Refusal> {
        Self::make_from(names, frame, user, Some(left_out), Starts::Within { roots, within }, body_sources, alloc).map(|made| made.program)
    }

    /// The walk's fns by crate: (crate index, fns tabled), most first, then by crate
    /// (`usize::MAX`: a key no crate holds).
    pub fn reached_by_crate(&self) -> &[(usize, usize)] {
        &self.reached_by_crate
    }

    /// Of a program made by [`Front2Program::survey`]: the left-out fn or item of the
    /// program's OWN crate (index 0 of the names) with the smallest key, named, and its cause;
    /// `None` when every left-out key is a library's. A run refuses such a program before it
    /// starts ([`crate::run::build_stubbed`]): a finding in the program's own text is its
    /// writer's to fix, while a library fn blaze cannot check yet stops only the program that
    /// calls it. A member's crate is its container's (an impl's or a trait's).
    pub fn own_left_out(&self) -> Option<(Box<str>, Box<str>)> {
        use super::keys::Origin;
        let names = self.front.names;
        let mut found: Option<(ItemKey, &str)> = None;
        for (&key, why) in self.left.iter() {
            // A member's container is an item: two steps at most; a longer chain is no item's.
            let mut at = key;
            let mut lib = None;
            for _ in 0..4 {
                match self.front.keys.origin(at) {
                    Some(Origin::Item(k)) => {
                        lib = Some(*k);
                        break;
                    }
                    Some(Origin::Member { container, .. }) => at = *container,
                    None => break,
                }
            }
            let own = lib.and_then(|lib| names.crate_of(lib)) == Some(0);
            if own && found.map_or(true, |(least, _)| key < least) {
                found = Some((key, &**why));
            }
        }
        let (key, why) = found?;
        let shown = match self.front.keys.origin(key) {
            Some(Origin::Member { container, name, .. }) => match self.item_named(*container) {
                Some(of) => format!("{of}::{name}").into_boxed_str(),
                None => Box::from(&**name),
            },
            Some(Origin::Item(_)) | None => self.item_named(key).unwrap_or_else(|| format!("{:#x}", key.0).into_boxed_str()),
        };
        Some((shown, Box::from(why)))
    }

    fn make(names: &'n Names<'n>, frame: &'n blaze_mem::Frame, user: &[SourceFile<'_>], left_out: Option<&mut Vec<(Box<str>, LeftOut), Global>>, alloc: Alloc<'static>) -> Result<Front2Program<'n>, Front2Refusal> {
        // A program of given files (a hello world, a fixture): no package, no proc-macro
        // runner, so no body sources.
        Self::make_from(names, frame, user, left_out, Starts::Main, None, alloc).map(|made| made.program)
    }

    /// The program from its ROOTS ([`Starts`]): `main` (the process's entry), or every test fn
    /// of a test unit (program/suite.rs). One walk from all roots ([`super::reach::reach_all`]),
    /// so a fn two roots reach is checked and tabled once; each root keeps its row.
    /// `body_sources` is the store's `sources` (what a body's `env!`, includes and proc macros
    /// are answered from), set before any body is lowered.
    fn make_from(
        names: &'n Names<'n>,
        frame: &'n blaze_mem::Frame,
        user: &[SourceFile<'_>],
        left_out: Option<&mut Vec<(Box<str>, LeftOut), Global>>,
        starts: Starts<'_>,
        body_sources: Option<&'n dyn super::body_host::BodySources>,
        alloc: Alloc<'static>,
    ) -> Result<Made<'n>, Front2Refusal> {
        if matches!(starts, Starts::Main) {
            let own_str = |s: &str| {
                let mut out = blaze_own::String::new_in(alloc);
                out.push_str(s);
                out
            };
            let krate = names.try_krate(0).ok_or(Front2Refusal::StartFact { krate: 0, what: "its crate names" })?;
            for note in krate.tree.notes.iter() {
                match note {
                    blaze_scope::task::WalkNote::AmbiguousFiles { name, first, second, .. } => {
                        return Err(Front2Refusal::AmbiguousModule {
                            name: own_str(name),
                            first: own_str(first.as_str()),
                            second: own_str(second.as_str()),
                        });
                    }
                    blaze_scope::task::WalkNote::NeitherFile { name, rs, mod_rs, .. } => {
                        return Err(Front2Refusal::MissingModule {
                            name: own_str(name),
                            rs: own_str(rs.as_str()),
                            mod_rs: Some(own_str(mod_rs.as_str())),
                        });
                    }
                    blaze_scope::task::WalkNote::PathFileNotFound { path, .. } => {
                        return Err(Front2Refusal::MissingModule {
                            name: blaze_own::String::new_in(alloc),
                            rs: own_str(path.as_str()),
                            mod_rs: None,
                        });
                    }
                    blaze_scope::task::WalkNote::BothFiles { .. }
                    | blaze_scope::task::WalkNote::TooManyModules { .. }
                    | blaze_scope::task::WalkNote::PathValueRefused { .. }
                    | blaze_scope::task::WalkNote::UnstableCfgVersion { .. } => {}
                }
            }
        }
        // The program's lang rows are its link closure's (linked.rs): `main`'s program is
        // crate 0's; given roots (a workspace's binary in `survey_from`, a test unit's tests,
        // a walk's roots) are the program of their crates.
        let linked = match starts {
            Starts::Main => super::linked::Linked::of(names, &[0], alloc),
            Starts::Tests(keys) | Starts::Within { roots: keys, .. } => super::linked::Linked::of_keys(names, keys, alloc),
        }
        .map_err(|e| Front2Refusal::Front(super::FrontError::Roots(e)))?;
        // A rejected item expansion leaves no invocation for reachability to visit.
        // Include test roots and dependencies, but exclude unrelated workspace crates.
        use blaze_scope::resolve::{ExpandNote, NamesNote};
        for krate in linked.crates() {
            for note in names.notes(krate) {
                if let NamesNote::Expand {
                    call,
                    note: ExpandNote::Expand {
                        macro_name,
                        error: error @ blaze_expand::ExpandError::MacrosForbiddenInBlazeEdition { .. },
                    },
                    ..
                } = note {
                    return Err(Front2Refusal::ItemMacro { call: *call, name: (*macro_name).into(), error: *error });
                }
            }
        }
        let mut front = Front2::for_program_in(names, frame, user, &linked, alloc).map_err(Front2Refusal::Front)?;
        // Made before the roots: a Rust program's start reads `main`'s head (start.rs).
        let mut store = Store::new(front.index.lang("sized"), front.frame, alloc);
        store.pointers = super::receiver::Pointers::find(&front.index, front.resolver);
        store.sources = body_sources;
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        let prepared = Prepares::new_in(bump);
        store.prepared = Some(prepared);
        let g = Global;
        let mut state = MakeState {
            prepared,
            left_out,
            alloc,
            roots: OwnedVec::new_in(alloc),
            start2: None,
            tests: false,
            mains: OwnedVec::new_in(alloc),
            checked: OwnedVec::new_in(alloc),
            recipes: Vec::new_in(g),
            shapes: Vec::new_in(g),
            also: OwnedVec::new_in(alloc),
            termination_report_fn: None,
            inline_specs: OwnedVec::new_in(alloc),
            reached_by_crate: Vec::new_in(g),
            edges: Vec::new_in(g),
            bodiless: OwnedVec::new_in(alloc),
            ctors: OwnedVec::new_in(alloc),
            declared: OwnedVec::new_in(alloc),
            left: HashMap::new_in(g),
        };
        state.resolve_start_roots(names, starts, &mut store, &mut front.keys)?;
        let mut buckets = None;
        // The records, with the program's one constant evaluator, are made BEFORE the roots
        // are lowered: a root's written type may name a constant (`size_of::<[u32;
        // BUFFER_SIZE]>()` in `main`: the Reference, "Array types": the length is a constant
        // expression, a const context), which its lowering asks for as `Why::NeedConst`. A
        // root is lowered by the one loop that evaluates what a lowering needs and lowers
        // again (front2/lower_made.rs), as every reached fn is (reach.rs); a bare `lower_fn`
        // here returned the need as `main`'s refusal.
        let mut consts = Consts::new_in(store.tys.alloc());
        let mut records = Records {
            names,
            keys: &mut front.keys,
            index: &front.index,
            store: &mut store,
            buckets: &mut buckets,
            order: BuildOrder::AsAsked,
            consts: Some((&mut consts, prepared)),
        };
        let within_survey = matches!(starts, Starts::Within { .. });
        state.lower_root_bodies(&mut records, within_survey)?;
        state.check_root_bodies(&mut records)?;
        state.collect_extra_roots(&mut records, &linked)?;
        let mut census = state.reach_and_specialize(&mut records, starts)?;
        state.classify_reached_fns(&records, &mut census)?;
        state.ensure_program_adts(&mut records, &census.bodies)?;
        let ProgramAssets { values, statics, objects } = state.populate_consts_statics_objects(&mut records, &census.bodies)?;
        let relowered = state.relower_program_bodies(&mut records, census)?;
        drop(records);
        let (tys, TabledProgram { fns, by_key, entry, inline_for_specs, langs }) = state.table_program_fns(names, &front, &store, relowered)?;
        let g = Global;
        // Each root's row: `None` for one left out (a survey) or that did not check.
        let mut rows = Vec::with_capacity_in(state.mains.len(), g);
        rows.extend(state.mains.iter().map(|m| (m.owner, by_key.get(&m.owner).copied())));
        // The evaluator is kept, not dropped: the build pulls constants at instances' ground
        // arguments from it (`FrontEnd::const_at`, const_at.rs).
        let program = Front2Program { front, store, tys, buckets, fns, by_key, entry, objects, langs, left: state.left, const_values: values, statics, projection_why: core::cell::RefCell::new(None), asked: RefCell::new(Vec::new_in(g)), asked_gaps: RefCell::new(Vec::new_in(g)), definers: super::tait::Definers::new_in(alloc), edges: state.edges, consts, prepared, start: state.start2, recipes: state.recipes, reached_by_crate: state.reached_by_crate, inline_for_specs };
        Ok(Made { program, roots: rows, shapes: state.shapes })
    }

    /// `f` over the checker's world of fn `i`: its body's, or for a ctor (a fn row with no body,
    /// built as a fn by blaze-build's `build_ctor_fn`) its ADT's (`ctor_world`). Any other row
    /// with no body, or a body whose spelling cannot be made, has no world: the question is the
    /// world's own refusal naming the fn, and only the instance that asked it is refused.
    fn in_world<T>(&self, i: usize, f: impl FnOnce(&BodyWorld<'_, 'n>) -> T) -> Result<T, ResolveError> {
        let row = self.fns.get(i).ok_or(ResolveError::Check(tc::CheckError::Malformed(tc::Malformed::List {
            column: "front2 function rows", start: u32::try_from(i).unwrap_or(u32::MAX), len: 1,
        })))?;
        let key = row.key;
        let Some(body) = row.body.as_ref() else {
            return super::world_items::ctor_world(self.front.names, &self.front.keys, &self.front.index, &self.store, self.buckets.as_ref(), key, &self.asked, &self.asked_gaps, f);
        };
        let view = body.lowered.view();
        // A function of the lowering alone, made once when the body was checked.
        let Ok(spell) = Spelling::of(&view) else {
            return Err(ResolveError::Missing(tc::Question::FnSig(key)));
        };
        let scope = body.scope(&spell);
        let world = BodyWorld {
            names: self.front.names,
            keys: &self.front.keys,
            index: &self.front.index,
            store: &self.store,
            buckets: self.buckets.as_ref(),
            owner: scope.owner,
            module: scope.module,
            params: scope.params,
            self_: scope.self_,
            spell: scope.spell,
            traits: scope.traits,
            blocks: scope.blocks,
            path_marks: scope.path_marks,
            path_ns: scope.path_ns,
            fills: RefCell::new(Vec::new_in(Global)),
            gaps: RefCell::new(Vec::new_in(Global)),
            // Every question here is at an instance's ground arguments, after the body checked
            // (rustc's post-analysis mode): an opaque is its hidden type, so `Iterator::next`
            // on a `FlatMap` whose fn returns `impl Iterator` finds the impl.
            reveal: super::opaque_auto::Reveal::All,
        };
        let out = f(&world);
        // What the question found unmade, for the build's `make_asked`; what it found refused
        // (a candidate impl's header, by name), for `make_asked`'s refusal when nothing is
        // left to make: never the bare `Missing` (rule 19).
        self.asked.borrow_mut().extend(world.fills.into_inner());
        self.asked_gaps.borrow_mut().extend(world.gaps.into_inner());
        Ok(out)
    }
}

/// How the process of the program in `names` starts, decided from its names before any head or
/// body is read: what [`start_of`] answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StartOf {
    /// An entry crate 0 exports ([`exported_entry`]): `Entry2::Hosted` or `Entry2::CMain`.
    Exported(super::start::Entry2),
    /// A Rust program with std: its root's `fn main` through this `#[lang = "start"]` item
    /// (start.rs [`super::start::rust_start`] then reads `main`'s head).
    LangStart(LibKey),
    /// The root's `fn main`, called directly: a program that links no `#[lang = "start"]`.
    Direct,
}

/// THE START RULE (one home): an exported entry ([`exported_entry`]); else the root's start
/// ([`run_entry::RootStart`], from crate 0's `Implicit::std` and root attributes: a
/// blaze-edition root with no export is refused, [`Front2Refusal::NoHostedStart`]), refined by
/// what is linked (start.rs `linked_lang_start`: a `#![no_std]` root's `extern crate std`, a
/// shelf-less program), which `RootStart` does not read. Reads crate 0's items and the linked
/// crates' lang rows; no head, no body. [`Front2Program`]'s walk and `blaze run`'s choice of
/// process (run.rs `entry_start`) both take it, so the two cannot disagree. `alloc` holds the
/// link walk's and the entry rule's lists for the call (`'n`: the block exports' walk,
/// nested_exports.rs `nested_entries`, reads the names in it).
///
/// Generic over the names source (D124): over the solved names as the solved front asks it,
/// and over the names RECORDS as `blaze run` asks it before anything is solved. The two give
/// one answer by construction (tests/run_special.rs asserts it). A fact the source does not
/// answer is [`Front2Refusal::StartFact`] naming it.
pub fn start_of<'n, S: super::source::NamesSource<'n>>(names: S, alloc: Alloc<'n>) -> Result<StartOf, Front2Refusal> {
    if let Some(e) = exported_entry(names, alloc)? {
        return Ok(StartOf::Exported(e));
    }
    if names.crate_count() == 0 {
        return Err(Front2Refusal::NoMain);
    }
    let start = run_entry::RootStart::of_names(names).ok_or(Front2Refusal::StartFact { krate: 0, what: "its `Implicit::std` and its root's `#![no_core]`/`#![no_std]`" })?;
    match start.unexported().map_err(|run_entry::HostedStartMissing| Front2Refusal::NoHostedStart)? {
        run_entry::Unhosted::LangStart | run_entry::Unhosted::Direct => match super::start::linked_lang_start(names, alloc)? {
            Some(lang_start) => Ok(StartOf::LangStart(lang_start)),
            None => Ok(StartOf::Direct),
        },
    }
}

/// THE ENTRY RULE (one place): the process starts at the free fn of the program's crate
/// (crate 0) exported as [`HOSTED_START`] (bstd's hosted entry, given the host's table), else
/// the one exported as `main` (the C entry the platform calls), else at the crate root's
/// `fn main` (`None` here). Exported means `#[no_mangle]` or `#[export_name = ".."]`, read from
/// each fn's attribute rows through its signature's lowering ([`symbols_of`]), the fns listed by
/// the names library ([`Names::items`]); two fns under one symbol is [`Front2Refusal::TwoEntries`].
/// The answer is a function of the program: candidates are ordered by key, never by the map.
/// `alloc` holds the candidate lists and each signature's lowering for the call.
fn exported_entry<'n, S: super::source::NamesSource<'n>>(names: S, alloc: Alloc<'n>) -> Result<Option<super::start::Entry2>, Front2Refusal> {
    // Crate 0's fn rows, in key order (both sources list by key).
    let mut fns: OwnedVec<'n, LibKey> = OwnedVec::new_in(alloc);
    let listed = names.each_item(0, &mut |key, _module| {
        if names.kind_of_item(key) == Some(blaze_surface::ItemKind::Function) {
            fns.push_in(key);
        }
    });
    if !listed {
        return Err(Front2Refusal::Unlisted { krate: 0 });
    }
    let mut found: Vec<(u8, LibKey, Box<str>), Alloc<'n>> = Vec::new_in(alloc);
    for &key in fns.iter() {
        // A free fn: never a member of a trait or an impl.
        if names.member_owner(key).is_some() {
            continue;
        }
        let Some(it) = names.text_of(key) else { continue };
        let name = it.name.unwrap_or("_");
        // `symbols_of` reads a `#[no_mangle]` fn's export from the NAME it is given: the bare
        // name here, never `shown` (which appends the place for the TwoEntries message).
        // A module-level free fn: its own key holds its value rows.
        let export = symbols_of(names, key, key, it.text, name, alloc)?.export;
        let rank = match export.as_deref() {
            Some(HOSTED_START) => 0,
            Some("main") => 1,
            Some(_) | None => continue,
        };
        // Never a foreign fn (an `extern` block's): asked only of an exported candidate, so
        // the program's other fns ask nothing more of the record.
        match names.extern_abi(key) {
            Some(None) => {}
            Some(Some(_)) => continue,
            None => return Err(Front2Refusal::Unplaced { function: Box::from(name) }),
        }
        let at = item_at(names, key);
        let shown = format!("{name}` (file {}, byte {}", at.file, at.place);
        found.push((rank, key, shown.into_boxed_str()));
    }
    // Exports declared inside bodies (super::nested_exports; the Reference, "Items": "Items
    // may be declared in a block", and `no_mangle` exports one wherever it is written): D104's
    // `bstd::main` expansion declares `bstd_hosted_start` in the process's `main` body.
    super::nested_exports::nested_entries(names, alloc, &mut found)?;
    found.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
    match found.as_slice() {
        [] => Ok(None),
        [(r, _, first), (s, _, second), ..] if r == s => Err(Front2Refusal::TwoEntries {
            symbol: if *r == 0 { HOSTED_START } else { "main" },
            first: first.clone(),
            second: second.clone(),
        }),
        [(0, key, _), ..] => Ok(Some(super::start::Entry2::Hosted(*key))),
        [(_, key, _), ..] => Ok(Some(super::start::Entry2::CMain(*key))),
    }
}

/// The symbols of a fn, from its signature's attribute rows (as the old front's `read_attrs`).
struct Symbols {
    /// `#[export_name = ".."]`, or `#[no_mangle]` (its own name).
    export: Option<Box<str>>,
    /// A foreign fn's `#[link_name = ".."]`.
    link_name: Option<Box<str>>,
    /// `#[rustc_intrinsic]`: built by the rule of front2/intrinsic_rule.rs (the table's row,
    /// else its fallback body, else refused).
    intrinsic: bool,
    /// What the declaration says for that rule: a body, and `#[rustc_intrinsic_must_be_overridden]`.
    intrinsic_declared: super::intrinsic_rule::Declared,
    /// `#[rustc_nounwind]`: the fn never unwinds whatever its ABI (program/head_abi.rs).
    nounwind: bool,
    /// `#[track_caller]`: the fn takes its caller's `Location` as a hidden last parameter
    /// (the Reference, "The `track_caller` attribute").
    track_caller: bool,
    /// `#[inline]`, `#[inline(always)]`, `#[inline(never)]`, `#[cold]`.
    fn_attrs: blaze_lir::func::FnAttrs,
    /// `#[linkage = "extern_weak"]`: only supported on foreign statics (refused on functions).
    extern_weak: bool,
}

/// A `#[linkage = ".."]` value: the nine LLVM linkages the pinned nightly reads
/// (`feature(linkage)`; rustc_attr_parsing link_attrs.rs `LinkageParser`; any other string is
/// "invalid linkage specified"). Read once by [`linkage_of`], for fns ([`symbols_of`]) and
/// statics (statics.rs `static_attrs_of`) alike.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Linkage {
    AvailableExternally,
    Common,
    ExternWeak,
    External,
    Internal,
    LinkOnce,
    LinkOnceOdr,
    Weak,
    WeakOdr,
}

impl Linkage {
    /// Every value, in rustc's order.
    pub const ALL: [Linkage; 9] = [
        Linkage::AvailableExternally,
        Linkage::Common,
        Linkage::ExternWeak,
        Linkage::External,
        Linkage::Internal,
        Linkage::LinkOnce,
        Linkage::LinkOnceOdr,
        Linkage::Weak,
        Linkage::WeakOdr,
    ];

    /// The string the attribute writes.
    pub const fn written(self) -> &'static str {
        match self {
            Linkage::AvailableExternally => "available_externally",
            Linkage::Common => "common",
            Linkage::ExternWeak => "extern_weak",
            Linkage::External => "external",
            Linkage::Internal => "internal",
            Linkage::LinkOnce => "linkonce",
            Linkage::LinkOnceOdr => "linkonce_odr",
            Linkage::Weak => "weak",
            Linkage::WeakOdr => "weak_odr",
        }
    }

    /// Whether blaze's code and link model carries this linkage, so an item
    /// that writes it is built as Rust builds it. blaze-code's records carry two bindings: a
    /// strong external definition (every fn and static blaze makes) and a weak UNDEFINED
    /// reference (`Space::WeakOutside`, null when nothing defines it). `external` is the first
    /// (what an item without the attribute already is: visible by its symbol); `extern_weak`
    /// the second (a foreign static's only; the item forms refuse it elsewhere). The seven
    /// others bind a DEFINITION weakly, once per program, locally or not at all (`weak`,
    /// `weak_odr`, `linkonce`, `linkonce_odr`, `common`, `internal`, `available_externally`):
    /// no record carries that (blaze-export writes every definition `STB_GLOBAL`/`N_EXT`),
    /// so building one would be a different program (a `weak` definition that must
    /// lose to a strong one would clash or win instead).
    pub const fn carried(self) -> bool {
        matches!(self, Linkage::External | Linkage::ExternWeak)
    }
}

/// Why a `#[linkage]` attribute is refused: never read as absent (rule 3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkageRefused {
    /// A value Rust reads that blaze's records cannot carry yet ([`Linkage::carried`]).
    Unsupported { value: Linkage },
    /// A string that is none of the nine values: Rust refuses it too ("invalid linkage
    /// specified").
    Unknown { written: Box<str> },
    /// The attribute is not `#[linkage = "<string>"]`: its arguments as written.
    Malformed { written: Box<str> },
}

impl core::fmt::Display for LinkageRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            LinkageRefused::Unsupported { value } => write!(
                f,
                "`#[linkage = \"{}\"]` is not supported yet: blaze's code records carry a strong external definition and a weak undefined reference only (program.rs `Linkage::carried`)",
                value.written()
            ),
            LinkageRefused::Unknown { written } => write!(f, "`#[linkage = \"{written}\"]`: invalid linkage specified (not one of the nine values Rust reads)"),
            LinkageRefused::Malformed { written } => write!(f, "`#[linkage{written}]`: the attribute takes one string, `#[linkage = \"..\"]`"),
        }
    }
}

/// Parses a `#[linkage]` attribute's lowering (`meta` and `args`, where `blaze_zir::body` stores
/// `AttrMeta::KeyValue` with `args` already stripped of the leading `=`) into one of the nine
/// [`Linkage`] values Rust reads, or refuses an unknown or malformed attribute.
pub fn parse_linkage(meta: blaze_zir::body::AttrMeta, args: &str) -> Result<Linkage, LinkageRefused> {
    if meta != blaze_zir::body::AttrMeta::KeyValue {
        return Err(LinkageRefused::Malformed { written: args.into() });
    }
    let lit = args.trim();
    let malformed = || LinkageRefused::Malformed { written: format!(" = {lit}").into_boxed_str() };
    let match_name = |decoded: &str| {
        Linkage::ALL
            .into_iter()
            .find(|l| l.written() == decoded)
            .ok_or_else(|| LinkageRefused::Unknown { written: decoded.into() })
    };
    // Fast zero-allocation path for plain unescaped string literals (`"external"`, `"weak"`, ..).
    if let Some(inner) = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
        .filter(|inner| !inner.contains('\\') && !inner.contains('"'))
    {
        return match_name(inner);
    }
    // Raw strings (`r#"weak"#`) and escaped string literals (`"\x77eak"`, `"\u{65}xtern_weak"`):
    // decoded through `blaze_expand::attr_literal`, the single attribute-literal reader (Rule 30).
    let Ok(frame) = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer) else {
        return Err(malformed());
    };
    let erased = blaze_own::Erased::new(&frame);
    let decoded = blaze_expand::attr_literal(lit, blaze_surface::Edition::E2021, erased.bump()).map_err(|_| malformed())?;
    match_name(decoded)
}

/// Reads a `#[linkage]` attribute (`meta`, `args`) into a value blaze builds as Rust does, or
/// refuses it: an unknown or malformed value, or one blaze's records cannot carry
/// ([`Linkage::carried`]).
pub fn linkage_of(meta: blaze_zir::body::AttrMeta, args: &str) -> Result<Linkage, LinkageRefused> {
    let value = parse_linkage(meta, args)?;
    if value.carried() { Ok(value) } else { Err(LinkageRefused::Unsupported { value }) }
}

/// The identifier a signature's lowering declares, `r#` dropped: the symbol `#[no_mangle]`
/// gives a fn (the Reference, [abi.no_mangle]: "the symbol name for the function ... will be
/// the same as the item's name"), wherever the fn is declared, in a block too.
fn declared_identifier<'b>(v: &blaze_zir::body::ZirBodyView<'b>) -> Option<&'b str> {
    let n = v.head_opt(head::NAME)?;
    let name = v.name_text(blaze_zir::body::NameIdx(n)).ok()?;
    Some(name.strip_prefix("r#").unwrap_or(name))
}

/// `values_at`: the key whose value rows a `link_name`/`export_name` written as a macro call
/// reads (links.rs `values_key`: `lib` itself, or a body's foreign declaration's library twin).
/// `scratch` holds the signature's lowering for the call.
fn symbols_of<'n, S: super::source::NamesSource<'n>>(names: S, lib: LibKey, values_at: LibKey, text: &str, path: &str, scratch: Alloc<'_>) -> Result<Symbols, Front2Refusal> {
    let refuse = |why: String| Front2Refusal::Attrs { function: path.into(), why: why.into_boxed_str() };
    let krate = names.crate_of(lib).ok_or_else(|| refuse(format!("no crate holds {:x}", lib)))?;
    let atoms = names.cfg_atoms(krate).ok_or_else(|| refuse(format!("crate {krate}'s cfg atoms are not read")))?;
    let edition = names.edition_of(krate).ok_or_else(|| refuse(format!("crate {krate}'s edition is not read")))?;
    let extensions = names.blaze_extensions(krate);
    let sig = blaze_zir::body::lower_signature_with_extensions(text, edition, extensions, &mut CrateCfg::of(names, krate, atoms), scratch)
        .map_err(|need| refuse(format!("its signature needs a `cfg` the crate does not answer: {need:?}")))?;
    let v = sig.view();
    // A body (`{ .. }`, not `;`) is the signature lowering's own flag (blaze-zir machine.rs
    // `sig::HAS_BODY`), as the frozen fn head's qualifiers read by const_fn_fact.rs.
    let has_body = *v.head.get(head::FLAGS).ok_or_else(|| refuse(String::from("missing signature flags")))? & blaze_zir::body::machine::sig::HAS_BODY != 0;
    let intrinsic_declared = super::intrinsic_rule::Declared { has_body, must_be_overridden: false };
    let mut out = Symbols { export: None, link_name: None, intrinsic: false, intrinsic_declared, nounwind: false, track_caller: false, fn_attrs: blaze_lir::func::FnAttrs::default(), extern_weak: false };
    for &n in v.rows(v.list(head::ATTRS)).map_err(|e| refuse(format!("{e:?}")))? {
        let a = v.attr(n).map_err(|e| refuse(format!("{e:?}")))?;
        // The cooked string, as the native image reads it (links.rs `symbol_of`): escapes
        // applied, a leading `\u{1}` kept as the exact-symbol mark, and a value written as a
        // macro call (ring's `concat!(prefix!(), stringify!(f))`) the names' row of the item,
        // expanded once by its crate's solve: the link table's symbol, over records too.
        let value = |attr: &'static str| {
            let t = v.text_at(a.args).map_err(|e| refuse(format!("{e:?}")))?;
            super::links::with_symbol_of(t, Some(values_at), |item| names.attr_value(item, attr), edition, |res| {
                res.map(Box::<str>::from).map_err(|why| refuse(format!("`#[{attr} = {t}]`: {why:?}")))
            })
        };
        match v.text_at(a.path).map_err(|e| refuse(format!("{e:?}")))?.trim() {
            // The fn's own identifier, from its signature; never the shown `path`, which for a
            // fn declared in a block is no name (check.rs `item_shown` prints its key):
            // hello-entry-shape, runner 9's "`ItemKey(..)`: it takes parameters".
            "no_mangle" if out.export.is_none() => {
                let name = declared_identifier(&v).ok_or_else(|| refuse(String::from("a `#[no_mangle]` fn whose signature's lowering holds no name")))?;
                out.export = Some(name.into());
            }
            "export_name" => out.export = Some(value("export_name")?),
            "link_name" => out.link_name = Some(value("link_name")?),
            "rustc_intrinsic" => out.intrinsic = true,
            super::intrinsic_rule::MUST_BE_OVERRIDDEN => out.intrinsic_declared.must_be_overridden = true,
            "rustc_nounwind" => out.nounwind = true,
            "track_caller" => out.track_caller = true,
            "cold" => out.fn_attrs.0 |= blaze_lir::func::FnAttrs::COLD,
            "naked" => out.fn_attrs.0 |= blaze_lir::func::FnAttrs::NAKED,
            // Every value read, none taken as absent: `external` is what the fn already is,
            // `extern_weak` is refused on a fn by its callers (tabled.rs, lazy/fill.rs),
            // `compiler_builtins`'s `#[linkage = "weak"]` intrinsic wrappers are carried (bound
            // internally by `export_shim` / `builtins_shim` with strong definitions winning), and
            // the rest are refused here ([`Linkage::carried`]).
            "linkage" => {
                let t = v.text_at(a.args).map_err(|e| refuse(format!("{e:?}")))?;
                match parse_linkage(a.meta, t).map_err(|refused| Front2Refusal::Linkage { item: path.into(), refused })? {
                    Linkage::ExternWeak => out.extern_weak = true,
                    Linkage::External => {}
                    Linkage::Weak if super::builtins_shim::is_compiler_builtins_crate(names, krate) => {}
                    other => return Err(Front2Refusal::Linkage { item: path.into(), refused: LinkageRefused::Unsupported { value: other } }),
                }
            }
            "inline" => {
                let args = v.text_at(a.args).map_err(|e| refuse(format!("{e:?}")))?.trim();
                let inner = args.strip_prefix('(').and_then(|s| s.strip_suffix(')')).unwrap_or(args).trim();
                let mode = match inner {
                    "always" => blaze_lir::func::Inline::Always,
                    "never" => blaze_lir::func::Inline::Never,
                    _ => blaze_lir::func::Inline::Hint,
                };
                out.fn_attrs = out.fn_attrs.with_inline(mode);
            }
            _ => {}
        }
    }
    Ok(out)
}

/// Where `lib`'s text begins, as a row's `At`: an item with no text is at `{0, 0}` (owed, as
/// a struct's ctor is), and an expansion's text has no file of its own: its call's file is
/// owed (file 0).
pub(super) fn item_at<'n, S: super::source::NamesSource<'n>>(names: S, lib: LibKey) -> At {
    match names.item_start(lib) {
        Some((blaze_scope::resolve::At::File(file), place)) => At { file, place },
        Some((blaze_scope::resolve::At::Expansion(_), place)) => At { file: 0, place },
        None => At { file: 0, place: 0 },
    }
}

/// Qualify only after resolving link_name, including macro-expanded aliases.
fn foreign_symbol<'n, S: super::source::NamesSource<'n>>(
    names: S, store: &Store<'n>, key: ItemKey, lib: LibKey, symbol: &str,
) -> Result<Box<str>, Front2Refusal> {
    let dll = super::links::raw_dylib(names, store, key, lib)
        .map_err(|why| Front2Refusal::Attrs { function: symbol.into(), why: why.into() })?;
    Ok(match dll {
        Some(dll) => format!("{dll}!{symbol}").into_boxed_str(),
        None => symbol.into(),
    })
}

/// Static `k`'s C symbol when an `extern` block declares it, the ONE rule the eager program
/// and the lazy one name a foreign static by (statics.rs `static_values`): a module-level
/// block's by its names row's `extern_abi` ([`head_abi::placed_fn`]), a block in a body's by
/// `Locals::foreign`; the symbol its `#[link_name]`, else its name, as a foreign fn's row takes
/// it (lazy/fill.rs `row`). The Reference, "External blocks", "Statics": it is declared with
/// no initializer, so it has no value to evaluate; its storage is the foreign object's.
/// `Ok(None)`: no block declares it. `Err`: why it could not be told, in words.
pub(super) fn foreign_static_symbol<'n, S: super::source::NamesSource<'n>>(names: S, keys: &super::keys::Keys, store: &Store<'n>, k: ItemKey) -> Result<Option<Box<str>>, Box<str>> {
    let said = |e: Front2Refusal| Box::<str>::from(format!("{e}"));
    // Whether an `extern` block declares it is asked BEFORE its head is read: a Rust static's
    // head is made by its evaluation (statics.rs `one_static`: "made by the path's resolution
    // or by the evaluation's check"), which runs after this, so a program that reads its
    // bodies (make_one.rs `FromRecord`) holds no head yet. Before (d106_records
    // `a_run_from_typed_records_makes_the_entries_a_second_check_makes`, 19:41): every Rust
    // static was refused here, "no static head in the store". A body's own block is its local
    // head's (`Locals::foreign`); any other is the names' answer of the item's library key.
    let foreign = match store.locals.foreign(k) {
        Some(_) => true,
        None if store.locals.head(k).is_some() => false,
        None => {
            let lib = keys.library_in(names, k).ok_or_else(|| Box::<str>::from("no library key: the static is no item the names hold"))?;
            let (_, block) = placed(names, lib).map_err(|missing| {
                format!("the names source did not answer whether an `extern` block declares it (`extern_abi`): {:x}", missing.key).into_boxed_str()
            })?;
            block.is_some()
        }
    };
    if !foreign {
        return Ok(None);
    }
    let Some(head) = store.fns.get(&k) else {
        return Err(Box::from("no head of the foreign static in the store (heads.rs `Store::fns`)"));
    };
    let (lib, text) = (head.lib, head.text);
    let row_path = super::row_path::RowPath::of(names, keys, store, k).map_err(|no| said(Front2Refusal::NoRowPath(no)))?;
    let values_at = super::links::values_key(names, store, lib);
    let symbols = symbols_of(names, lib, values_at, text, row_path.text(), store.work_alloc()).map_err(said)?;
    let declared = super::panic_entry::local_name(store, k).map_err(|why| Box::<str>::from(why.form()))?;
    let name = symbols.link_name.as_deref().or(declared).unwrap_or(row_path.ident());
    foreign_symbol(names, store, k, lib, name).map(Some).map_err(said)
}

/// Where `lib`'s text begins ([`item_at`]) and the abi of the `extern` block declaring it
/// (`None`: none does). `Err`: the source did not answer whether a block declares it (its
/// error is in the source's log): a fn is never taken for a Rust fn by a missing answer.
pub(super) fn placed<'n, S: super::source::NamesSource<'n>>(names: S, lib: LibKey) -> Result<(At, Option<&'n str>), Unplaced> {
    let abi = names.extern_abi(lib).ok_or(Unplaced { key: lib })?;
    Ok((item_at(names, lib), abi))
}

/// Why `normalize` of `trait_`'s associated type `name` at `args` gave no type (`out`), for the
/// seam's `last_projection`, the one printer of the eager and the lazy program: the trait,
/// `Self`'s form (an ADT by its path, else the node's kind: `FnDef`, `Opaque`, `Coroutine`..),
/// and the solver's whole error (at most 300 bytes), or that its step gave none.
pub(super) fn projection_why<P: crate::seam::FrontEnd>(program: &P, trait_: ItemKey, name: tc::Name, args: &[PTy], ground: &PortableTys<'_>, out: &Result<Option<PTy>, ResolveError>) -> Box<str> {
    let trait_shown = program.item_named(trait_).unwrap_or_else(|| format!("{:#x}", trait_.0).into_boxed_str());
    let self_shown = match args.first().map(|&a| ground.view().node(a)) {
        Some(Ok(tc::PNode::Adt(k, _))) => program.item_named(k).map_or_else(|| format!("ADT {:#x}", k.0), |p| format!("`{p}`")),
        Some(Ok(n)) => {
            let d = format!("{n:?}");
            String::from(d.split(['(', ' ', '{']).next().unwrap_or(&d))
        }
        Some(Err(_)) | None => String::from("(no Self)"),
    };
    let why = match out {
        Err(e) => {
            let mut d = format!("{e:?}");
            if d.len() > 300 {
                let mut end = 300;
                while !d.is_char_boundary(end) {
                    end -= 1;
                }
                d.truncate(end);
                d.push_str("..");
            }
            d
        }
        Ok(_) => String::from("the solver's step gave no type"),
    };
    format!("`{trait_shown}`'s associated type {:#x} at Self = {self_shown}: {why}", name.0).into_boxed_str()
}

/// The names source did not answer whether an `extern` block declares the item `key`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unplaced {
    pub key: LibKey,
}

/// Every literal's text and value of `body`, read through its lowering's view (the checker's
/// ids are the view's), as the old front's `bodies` reads them. The values are in `alloc`,
/// which the program keeps them in while it holds the body (the store's `tys.alloc()`).
fn literals(body: &Body<'_>, path: &str, alloc: Alloc<'static>) -> Result<Literals, Front2Refusal> {
    let view = body.lowered.view();
    let t = body.typeck.view(PTys::EMPTY);
    let templates = super::fmt_template::templates(body, alloc).map_err(|u| Front2Refusal::Literal {
        function: path.into(),
        what: "a `format_args!` whose lowering's rows (expression, `FormatArgs`, pieces or their text) the view does not hold",
        // `u.expr` is an index of `t.exprs`, which `expr_ranges` parallels (as below).
        range: t.expr_ranges.get(u.expr.ix()).copied().unwrap_or(tc::Range { start: 0, end: 0 }),
    })?;
    let mut out = Literals { templates, ..Literals::new(alloc) };
    for (e, x) in t.exprs.iter().enumerate() {
        let tc::Expr::Lit(lit) = x else { continue };
        let range = *t.expr_ranges.get(e).ok_or_else(|| Front2Refusal::Literal {
            function: path.into(), what: "a missing literal expr range", range: tc::Range { start: 0, end: 0 },
        })?;
        let refuse = |what| Front2Refusal::Literal { function: path.into(), what, range };
        let id = t.source_expr(ExprId(u32::try_from(e).map_err(|_| refuse("a literal expr index exceeding u32"))?));
        let text = view.expr_range(id).ok().and_then(|r| view.text_at(r).ok()).ok_or_else(|| refuse("a literal whose text the lowering does not hold"))?;
        let start = u32::try_from(out.texts.text.len()).map_err(|_| refuse("literal text exceeding u32"))?;
        let end = start.checked_add(u32::try_from(text.len()).map_err(|_| refuse("literal text exceeding u32"))?)
            .ok_or_else(|| refuse("literal text exceeding u32"))?;
        out.texts.text.push_str(text);
        out.texts.exprs.push(id);
        out.texts.expr_ranges.push(tc::Range { start, end });
        match lit {
            tc::Lit::Str | tc::Lit::ByteStr(_) => {
                let bytes = string_bytes(text, alloc).ok_or_else(|| refuse("this escape in a string literal"))?;
                out.strings.push((id, bytes.into_boxed_slice()));
            }
            // `c".."` / `cr".."`: the bytes without the nul the builder adds (its `byte_str`).
            tc::Lit::CStr => {
                let bytes = string_bytes(text, alloc).ok_or_else(|| refuse("this escape in a C string literal"))?;
                out.strings.push((id, bytes.into_boxed_slice()));
            }
            tc::Lit::Int(_) | tc::Lit::Char => out.ints.push((id, int_value(text).ok_or_else(|| refuse("this integer or char literal"))?)),
            tc::Lit::Float(_) => match float_text::float_text(text) {
                float_text::FloatText::Bits { wide, narrow } => out.floats.push((id, (wide, narrow))),
                // An `f16` or `f128` literal: the seam carries no value for it and the builder
                // refuses its type by name before asking one (walk/numbers.rs `float_repr`).
                float_text::FloatText::NoSeamForm(_) => {}
                float_text::FloatText::Unread => return Err(refuse("this float literal")),
            },
            tc::Lit::Bool(_) => {}
        }
    }
    for (p, x) in t.pats.iter().enumerate() {
        let (tc::Pat::Lit(lit) | tc::Pat::NegLit(lit)) = x else { continue };
        let range = *t.pat_ranges.get(p).ok_or_else(|| Front2Refusal::Literal {
            function: path.into(), what: "a missing literal pat range", range: tc::Range { start: 0, end: 0 },
        })?;
        let refuse = |what| Front2Refusal::Literal { function: path.into(), what, range };
        let id = t.source_pat(PatId(u32::try_from(p).map_err(|_| refuse("a literal pat index exceeding u32"))?));
        let text = view.pat_range(id).ok().and_then(|r| view.text_at(r).ok()).ok_or_else(|| refuse("a literal pattern whose text the lowering does not hold"))?;
        let start = u32::try_from(out.texts.text.len()).map_err(|_| refuse("literal text exceeding u32"))?;
        let end = start.checked_add(u32::try_from(text.len()).map_err(|_| refuse("literal text exceeding u32"))?)
            .ok_or_else(|| refuse("literal text exceeding u32"))?;
        out.texts.text.push_str(text);
        out.texts.pats.push(id);
        out.texts.pat_ranges.push(tc::Range { start, end });
        match lit {
            tc::Lit::Int(_) | tc::Lit::Char => {
                out.int_pats.push((id, int_value(text).ok_or_else(|| refuse("this literal pattern"))?));
            }
            // The magnitude: a `NegLit`'s text may hold its `-`; the build flips the sign.
            tc::Lit::Float(_) => {
                let magnitude = text.trim().trim_start_matches('-').trim();
                match float_text::float_text(magnitude) {
                    float_text::FloatText::Bits { wide, narrow } => out.float_pats.push((id, (wide, narrow))),
                    // As a literal expression's: the builder refuses the pattern's type by name.
                    float_text::FloatText::NoSeamForm(_) => {}
                    float_text::FloatText::Unread => return Err(refuse("this float literal pattern")),
                }
            }
            // `".."` and `b".."` alike (`string_bytes` reads both forms, as for expressions).
            tc::Lit::Str | tc::Lit::ByteStr(_) => {
                let bytes = string_bytes(text, alloc).ok_or_else(|| refuse("this escape in a string literal pattern"))?;
                out.str_pats.push((id, bytes.into_boxed_slice()));
            }
            // The builder asks no other literal pattern's value (a C string's, a `bool`'s).
            tc::Lit::CStr | tc::Lit::Bool(_) => {}
        }
    }
    Ok(out)
}

impl FrontEnd for Front2Program<'_> {
    fn fn_count(&self) -> usize {
        self.fns.len()
    }

    /// A fn with its body is `Free` (the back half tells apart only ctors, foreign fns, consts
    /// and statics; a member's container index is the old front's and asked by nothing), one
    /// without is `Foreign`.
    fn function(&self, i: usize) -> Option<FnFacts<'_>> {
        let f = self.fns.get(i)?;
        let head = self.store.fns.get(&f.key);
        Some(FnFacts {
            key: f.key,
            path: &f.path,
            at: f.at,
            text: head.map_or("", |h| h.text),
            kind: f.kind,
            abi: f.abi,
            symbol: &f.symbol,
            export: f.export.as_deref(),
            body: f.body.as_ref().map(|b| (&*b.typeck, &f.lits.texts)),
            const_fn: head.is_some_and(|h| h.front_function().is_const_fn),
            condition: false,
        })
    }

    fn const_eval_call_decision(&self, caller: ItemKey, callee: ItemKey) -> Result<blaze_driver::world_hooks::ConstCallDecision, ItemKey> {
        super::const_fn_fact::call_decision(self.front.names, &self.store, caller, callee)
    }

    fn call_arg_binding(&self, owner: ItemKey, call: ExprId) -> Option<&tc::ArgBindingPlan> {
        self.fns.get(self.fn_index(owner)?)?.body.as_ref()?.call_plans.as_ref()?.binding_plan(call)
    }

    fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<blaze_build::ParamDefault> {
        self.store.fns.get(&item)?.param_default(slot)
    }

    fn fn_sig_meta(&self, key: ItemKey) -> blaze_build::FnSigMeta<'_> {
        self.store.fns.get(&key).map_or(blaze_build::FnSigMeta::default(), |head| head.sig_meta())
    }

    /// A tabled fn's row holds its ABI; any other fn's is read from its head (head_abi.rs):
    /// a fn left out for its body keeps its signature's ABI. `None` where it has no head or an
    /// ABI the builder spreads no arguments of: the builder's `NoAbi` names the fn, and a
    /// survey's left-out cause is printed beside it (run.rs `callee_refusal`).
    fn fn_abi(&self, key: ItemKey) -> Option<Abi> {
        // A call of an allocator declaration (`__rust_alloc`, "Rust", an `Alignment` argument)
        // is made with the ABI of the fn it runs (std's `__rdl_alloc`, "C", a `usize`):
        // blaze-build `Adts::abi`. Read from the declaration, the caller passed the address of
        // its `Alignment` where the default reads the value (std hello's trap, 2026-11-17).
        let key = super::alloc_shim::bound(self.front.names, &self.front.index, &self.store, key, self.store.tys.alloc())
            .or_else(|| lazy::seam_rules::export_binding(self.front.names, &self.front.keys, &self.store, self.front.index.scope(), key, || Ok(())).ok().flatten())
            .unwrap_or(key);
        let tabled = self.by_key.get(&key).and_then(|&i| self.fns.get(i)).map(|row| row.abi);
        lazy::seam_rules::fn_abi(tabled, self.front.names, &self.store, key)
    }

    fn entry(&self) -> Option<usize> {
        self.entry
    }

    fn impl_header_text(&self, i: usize) -> Option<&str> {
        let owner = self.fns.get(i)?.key;
        let container = self.store.fns.get(&owner)?.container?;
        if !self.store.impls.contains_key(&container) {
            return None;
        }
        let header = if let Some(local) = self.store.locals.head(container) {
            super::type_name::local_impl_header(local.text)
        } else {
            let lib = self.front.keys.library_in(self.front.names, container)?;
            super::source::NamesSource::signature_text_of(self.front.names, lib).and_then(|t| t.impl_header)
        };
        header.filter(|h| !h.is_empty())
    }

    fn types(&self) -> PTys<'_> {
        self.tys.view()
    }

    fn body_types(&self, i: usize) -> PTys<'_> {
        let types = self.tys.view();
        self.fns.get(i).and_then(|f| f.body.as_ref())
            .map_or(types, |body| body.typeck.view(types).types)
    }

    fn resolve(&self, i: usize, item: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError> {
        // A call of core's `#[lang = "panic_impl"]` declaration runs the program's one
        // `#[panic_handler]` fn, which takes no generic arguments (front2/panic_entry.rs).
        let alloc = self.store.tys.alloc();
        if let Some(handler) = super::panic_entry::bound(self.front.names, &self.front.index, &self.store, item, alloc) {
            return Ok((handler, List::EMPTY));
        }
        // A call of one of alloc's `extern "Rust"` allocator declarations (`__rust_alloc` ..)
        // runs its default, std's `__rdl_*` fn, which takes no generic arguments
        // (front2/alloc_shim.rs).
        if let Some(default) = super::alloc_shim::bound(self.front.names, &self.front.index, &self.store, item, alloc) {
            return Ok((default, List::EMPTY));
        }
        // A call of any other `extern "Rust"` `#[rustc_std_internal_symbol]` declaration
        // (`__rust_start_panic`, `__rust_drop_panic` ..) runs its one definition in the graph,
        // the panic runtime's by the strategy (front2/internal_symbol.rs); no generic arguments.
        // The program's strategy, read from its inputs (crate 0's cfg, derived from
        // `UserCrate::panic`: crate::panic_strategy). An unreadable one was refused by name by
        // the reach walk at the declaration, so no call of it is built to come here.
        if let Ok(Some(def)) = lazy::seam_rules::internal_binding(self.front.names, &self.front.keys, &self.store, item, || Ok(())) {
            return Ok((def, List::EMPTY));
        }
        if let Ok(Some(def)) = lazy::seam_rules::export_binding(self.front.names, &self.front.keys, &self.store, self.front.index.scope(), item, || Ok(())) {
            return Ok((def, List::EMPTY));
        }
        let r = self.in_world(i, |w| resolve_instance(w, item, args, ground, alloc))??;
        Ok((r.item, r.args))
    }

    fn holds(&self, i: usize, trait_: ItemKey, ty: PTy, ground: &mut PortableTys<'_>) -> Result<bool, ResolveError> {
        self.holds_args(i, trait_, &[ty], ground)
    }

    fn holds_args(&self, i: usize, trait_: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<bool, ResolveError> {
        let alloc = self.store.tys.alloc();
        self.in_world(i, |w| blaze_typeck::holds(w, trait_, args, ground, alloc))?
    }

    /// As the lazy program's: the graph's compiler_builtins exports (their rows were reached
    /// beside the roots, `make_from`).
    fn soft_float_routines(&self, alloc: Alloc<'_>) -> super::builtins_shim::Builtins {
        super::builtins_shim::find(self.front.names, self.front.index.scope(), alloc)
    }

    fn adt_drop_impl(&self, i: usize, drop_trait: ItemKey, adt: ItemKey, alloc: Alloc<'_>) -> Result<Option<ItemKey>, ResolveError> {
        self.in_world(i, |w| blaze_typeck::adt_drop_impl(w, drop_trait, adt, alloc))?
    }

    /// The fills the instance questions' worlds noted, made as the body check makes its own
    /// (check.rs `make_all`).
    fn make_asked(&mut self, i: usize) -> Result<bool, crate::run::RunError> {
        let row = self.fns.get(i).ok_or_else(|| crate::run::RunError::Front2(Front2Refusal::NoHead {
            function: format!("function row {i}").into_boxed_str(),
        }))?;
        let fills = core::mem::replace(self.asked.get_mut(), Vec::new_in(Global));
        let mut gaps = core::mem::replace(self.asked_gaps.get_mut(), Vec::new_in(Global));
        let owner = row.key;
        if fills.is_empty() {
            // As the lazy program's: a refused answer is the instance's refusal by name.
            if gaps.is_empty() {
                return Ok(false);
            }
            gaps.sort_unstable_by_key(|g| format!("{g:?}"));
            gaps.dedup_by_key(|g| format!("{g:?}"));
            return Err(crate::run::RunError::Front2(Front2Refusal::Asked { function: row.path.clone(), error: CheckFail::Gap { owner, gaps } }));
        }
        // With the evaluator the program keeps, as the lazy program's `make_asked` (its
        // comment says why: a head these fills make may name a constant).
        let mut records = Records {
            names: self.front.names,
            keys: &mut self.front.keys,
            index: &self.front.index,
            store: &mut self.store,
            buckets: &mut self.buckets,
            order: BuildOrder::AsAsked,
            consts: Some((&mut self.consts, self.prepared)),
        };
        super::check::make_all(&mut records, fills, owner)
            .map_err(|error| crate::run::RunError::Front2(Front2Refusal::Asked { function: row.path.clone(), error }))?;
        Ok(true)
    }

    /// Every tabled fn's head is in the store (`new` refuses one without).
    fn sig(&self, i: usize) -> Option<FnSig<'_>> {
        let key = self.fns.get(i)?.key;
        // A ctor: a safe Rust fn from its fields to its type, generic over the type's params.
        if let Some(c) = self.store.ctors.get(&key) {
            return Some(c.fn_sig(self.tys.view()));
        }
        let f = self.store.fns.get(&key)?;
        Some(f.fn_sig(self.store.fn_output(key).unwrap_or(f.output), self.tys.view()))
    }

    fn fn_index(&self, key: ItemKey) -> Option<usize> {
        self.by_key.get(&key).copied()
    }

    fn specialized_row(&self, i: usize, args: &[PTy], ground: PTys<'_>) -> Option<usize> {
        if self.inline_for_specs.is_empty() {
            return None;
        }
        let orig = self.fns.get(i)?.key;
        let alloc = self.tys.alloc();
        for s in self.inline_for_specs.iter() {
            if s.orig == orig && super::inline_for::args_equal(ground, args, self.tys.view(), &s.args, alloc) {
                return Some(s.row);
            }
        }
        None
    }

    fn specialize_inline_for(&mut self, i: usize, args: &[PTy], ground: PTys<'_>) -> Result<Option<(usize, Option<Checked<'static>>)>, crate::run::RunError> {
        let Some(row) = self.specialized_row(i, args, ground) else {
            return Ok(None);
        };
        Ok(Some((row, self.fns.get_mut(row).and_then(|f| f.checked.take()))))
    }

    /// The digest filed in the store when fn `i`'s body was checked: its `Checked` holds no
    /// list (front2 body_reads.rs).
    fn body_reads(&self, i: usize, _checked: &Checked<'static>) -> Option<super::body_reads::ReadsDigest> {
        self.store.reads.get(self.fns.get(i)?.key)
    }

    /// Each body was checked once, in `new` (rule 77); this hands the results over.
    fn check_all(&mut self) -> Result<Vec<Option<Checked<'static>>, Global>, crate::run::RunError> {
        let mut out = Vec::with_capacity_in(self.fns.len(), Global);
        out.extend(self.fns.iter_mut().map(|f| f.checked.take()));
        Ok(out)
    }

    fn restore_checked(&mut self, checked: &mut [Option<Checked<'static>>]) {
        for (f, c) in self.fns.iter_mut().zip(checked.iter_mut()) {
            if f.checked.is_none() {
                f.checked = c.take();
            }
        }
    }

    /// D106: fn `key`'s body, checked in `new` (the whole reach, today), handed over once: the
    /// record walk's maker asks each key once a run. A stage: the lazy program (piece Y) checks
    /// only this body here, and this table goes when it is tested equal.
    fn check_one(&mut self, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, crate::run::RunError> {
        let Some(i) = self.by_key.get(&key).copied() else { return Ok(None) };
        let row = self.fns.get_mut(i).ok_or_else(|| crate::run::RunError::Front2(Front2Refusal::NoHead {
            function: format!("{key:?} at row {i}").into_boxed_str(),
        }))?;
        Ok(row.checked.take().map(|done| (i, done)))
    }

    fn fn_lang(&self, l: FnLang) -> Option<ItemKey> {
        self.front.index.fn_lang(l).map(checker_of)
    }

    /// The `drop` lang trait and its `drop` fn (from its filed head or the library's member row).
    fn drop_trait(&self) -> Option<(ItemKey, Option<ItemKey>)> {
        let tr = self.made_lang(LangItem::Drop)?;
        Some((tr, self.lang_trait_fn(LangItem::Drop, "drop")))
    }

    fn drop_with_trait(&self) -> Option<(ItemKey, Option<ItemKey>)> {
        let tr = self.made_lang(LangItem::DropWith)?;
        Some((tr, self.lang_trait_fn(LangItem::DropWith, "drop_with")))
    }

    fn adt_is_linear(&self, adt: ItemKey) -> bool {
        self.store.adts.get(&adt).is_some_and(|r| r.linear.linear())
    }

    fn adt_is_holds(&self, adt: ItemKey) -> bool {
        self.store.adts.get(&adt).is_some_and(|r| r.linear.holds())
    }

    fn adt_is_bump_alloc(
        &self,
        i: usize,
        adt: ItemKey,
        alloc: Alloc<'_>,
    ) -> Result<bool, ResolveError> {
        if self.store.adts.get(&adt).is_some_and(|r| r.linear.bump_alloc()) {
            return Ok(true);
        }
        if let Some(bump_tr) = self.lang_named("blaze_bump_alloc") {
            let keys = self.in_world(i, |w| tc::drop_with_impls(w, bump_tr, tc::Shape::Adt(adt), alloc))??;
            if !keys.is_empty() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn drop_with_types(&self) -> PTys<'_> {
        self.store.tys.view()
    }

    fn drop_with_impls<'a>(
        &self,
        i: usize,
        drop_with_trait: ItemKey,
        shape: tc::Shape,
        alloc: Alloc<'a>,
    ) -> Result<OwnedVec<'a, super::drop_with::ImplPattern>, ResolveError> {
        let keys = self.in_world(i, |w| tc::drop_with_impls(w, drop_with_trait, shape, alloc))??;
        let tys = self.store.tys.view();
        let mut out = OwnedVec::with_capacity_in(keys.len(), alloc);
        for &imp in keys.iter() {
            if let Some(h) = self.store.impls.get(&imp) {
                let clauses = self.store.preds.get(&imp).map_or(&[] as &[tc::PClause], |p| p.clauses.as_slice());
                let pat = super::drop_with::extract_pattern(
                    drop_with_trait,
                    tys,
                    h.generics,
                    h.self_ty,
                    h.trait_args,
                    clauses,
                )?;
                out.push_in(pat);
            }
        }
        Ok(out)
    }

    /// The library item for `item`, by the one home the checker's world asks too
    /// ([`super::langs::find`]: the `#[lang]` table, or the item's path in core for those the
    /// library marks otherwise, `Display`, `Debug`, `Send`). A core that holds no answer for a
    /// marked item is refused by the item's name.
    fn lang_item(&self, item: LangItem) -> Result<Option<ItemKey>, crate::seam::LangRefusal> {
        lang_of(&self.front, item)
    }

    /// By the library's `#[lang]` table, as [`super::langs::find`] reads a marked item.
    fn lang_named(&self, name: &str) -> Option<ItemKey> {
        let lib = self.front.index.lang(name)?;
        self.front.keys.file_asked_key(self.front.names, lib).ok()
    }

    /// The Rust start the program was made with (start.rs [`super::start::Entry2::Rust`]);
    /// `None` for every other start, and for a test unit's suite (no start).
    fn rust_start(&self) -> Option<&super::start::RustStart> {
        use super::start::Entry2;
        match &self.start {
            Some(Entry2::Rust(s)) => Some(s),
            Some(Entry2::Hosted(_) | Entry2::CMain(_) | Entry2::Direct(_)) | None => None,
        }
    }

    /// From the rows made with each body's check (coroutine_recipes.rs).
    fn coroutine_recipe(
        &self,
        owner: ItemKey,
        ordinal: u32,
    ) -> Option<Result<&blaze_borrow::lower::state_recipe::StateRecipe<Global>, blaze_borrow::lower::Refusal>> {
        super::coroutine_recipes::find(&self.recipes, owner, ordinal)
    }

    /// From the head store's `opaques` ([`super::heads::Store::opaques`]), resolving RPITIT
    /// default twins (`rpitit::filed_as`).
    fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> {
        let filed = super::rpitit::filed_as(&self.store, opaque);
        self.store.opaques.get(&filed).copied()
    }

    fn opaque_filed(&self, opaque: ItemKey) -> ItemKey {
        super::rpitit::filed_as(&self.store, opaque)
    }

    /// [`super::tait::defining_fn`] of the alias's library key.
    fn alias_definer(&self, alias: ItemKey) -> Result<ItemKey, super::tait::DefinerMiss> {
        let names = self.front.names;
        let lib = self.front.keys.library_in(names, alias).ok_or(super::tait::DefinerMiss::NoLibraryKey)?;
        super::tait::defining_fn(&self.definers, names, lib).map(super::keys::checker_of)
    }

    fn object_trait(&self, t: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> {
        let o = self.objects.get(&t)?;
        let tys = o.super_tys.as_ref().map_or(PTys::EMPTY, PortableTys::view);
        Some(blaze_build::vtable::ObjectTrait { supers: &o.supers, tys, methods: &o.methods, shape: o.shape })
    }

    fn trait_of_method(&self, method: ItemKey) -> Option<ItemKey> {
        let row = self.fn_index(method)?;
        if !matches!(self.function(row)?.kind, FnKind::Trait(_)) {
            return None;
        }
        match self.front.keys.origin(method) {
            Some(super::keys::Origin::Member { container, kind: MemberKind::Fn, .. }) => Some(*container),
            Some(super::keys::Origin::Member { kind: MemberKind::Const | MemberKind::Type | MemberKind::Ctor | MemberKind::Anon, .. })
            | Some(super::keys::Origin::Item(_)) | None => None,
        }
    }

    /// The fn `name` of the lang trait `trait_` (`Deref::deref`), filed with its trait's head,
    /// falling back to the library's member row when the trait's head has not been made yet
    /// (matching `LazyProgram::lang_trait_fn`).
    fn lang_trait_fn(&self, trait_: LangItem, name: &str) -> Option<ItemKey> {
        let tr = self.made_lang(trait_)?;
        if let Some(filed) = self.front.keys.filed_member(tr, MemberKind::Fn, name) {
            return Some(filed);
        }
        let names = self.front.names;
        let lib = self.front.keys.library_in(names, tr)?;
        let mut declared = false;
        super::source::NamesSource::each_member(names, lib, &mut |m| declared |= m.kind == blaze_surface::ItemKind::Function && m.name == Some(name));
        if !declared {
            return None;
        }
        let tr = self.front.keys.item(lib).unwrap_or(tr);
        Some(self.front.keys.member(tr, MemberKind::Fn, name).unwrap_or_else(|_| super::keys::member_key_of(tr, MemberKind::Fn, name)))
    }

    fn termination_report(&self) -> Option<ItemKey> {
        let lib = self.front.index.lang(super::test_entry::TERMINATION_LANG)?;
        let tr = checker_of(lib);
        if let Some(filed) = self.front.keys.filed_member(tr, MemberKind::Fn, "report") {
            return Some(filed);
        }
        let mut declared = false;
        super::source::NamesSource::each_member(self.front.names, lib, &mut |m| declared |= m.kind == blaze_surface::ItemKind::Function && m.name == Some("report"));
        if !declared {
            return None;
        }
        let tr = self.front.keys.item(lib).unwrap_or(tr);
        Some(self.front.keys.member(tr, MemberKind::Fn, "report").unwrap_or_else(|_| super::keys::member_key_of(tr, MemberKind::Fn, "report")))
    }

    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        let a = self.store.adts.get(&key)?;
        Some(Adt { kind: a.kind, generics: a.generics, variants: &a.variants, fields: &a.fields, types: self.tys.view() })
    }

    fn left_out(&self, key: ItemKey) -> Option<&str> {
        self.left.get(&key).map(|why| &**why)
    }

    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        Some(self)
    }

    /// The item's path in the names library (`crate::module::Name`).
    fn item_named(&self, key: ItemKey) -> Option<Box<str>> {
        // A member (a trait's fn: what a resolve refusal names) by its container's path.
        let mut cur = key;
        let mut members = [""; 64];
        let mut count = 0usize;
        while let Some(super::keys::Origin::Member { container, name, .. }) = self.front.keys.origin(cur) {
            let Some(slot) = members.get_mut(count) else {
                return None;
            };
            *slot = name;
            count += 1;
            cur = *container;
        }
        let (names, lib) = (self.front.names, self.front.keys.library_in(self.front.names, cur)?);
        let name = names.item_text(lib)?.name?;
        let module = names.try_krate(names.crate_of(lib)?)?.path_of(names.module_of(lib)?)?;
        let mut out = format!("{module}::{name}");
        if let Some(slice) = members.get(..count) {
            for &member in slice.iter().rev() {
                out.push_str("::");
                out.push_str(member);
            }
        }
        Some(out.into_boxed_str())
    }

    fn int_lit(&self, owner: ItemKey, e: ExprId) -> Option<u128> {
        let s = &self.fns.get(self.fn_index(owner)?)?.lits.ints;
        s.binary_search_by_key(&e.0, |(x, _)| x.0).ok().and_then(|i| s.get(i)).map(|row| row.1)
    }

    fn int_pat(&self, owner: ItemKey, p: PatId) -> Option<u128> {
        let s = &self.fns.get(self.fn_index(owner)?)?.lits.int_pats;
        s.binary_search_by_key(&p.0, |(x, _)| x.0).ok().and_then(|i| s.get(i)).map(|row| row.1)
    }

    fn string(&self, owner: ItemKey, e: ExprId) -> Option<&[u8]> {
        let s = &self.fns.get(self.fn_index(owner)?)?.lits.strings;
        s.binary_search_by_key(&e.0, |(x, _)| x.0).ok().and_then(|i| s.get(i)).map(|row| &*row.1)
    }

    fn format_template(&self, owner: ItemKey, e: ExprId) -> Option<&[blaze_build::FmtPiece<'_>]> {
        let s = &self.fns.get(self.fn_index(owner)?)?.lits.templates;
        s.binary_search_by_key(&e.0, |(x, _)| x.0).ok().and_then(|i| s.get(i)).map(|row| row.1.pieces())
    }

    /// Core's `#[lang = "format_argument"] pub struct Argument<'a>` (library/core/src/fmt/rt.rs).
    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        self.front.index.lang("format_argument").map(checker_of)
    }

    /// The constructor's answer the walk's ask left in the impl index (fmt_template.rs
    /// `argument_new_answered`, the one reader both programs share); none asked, or not one
    /// fn, is no answer (the builder refuses naming the constructor).
    fn fmt_argument_new(&self, trait_: tc::FmtTrait) -> Option<ItemKey> {
        super::fmt_template::argument_new_answered(&self.front.index, self.buckets.as_ref(), trait_)
    }

    fn float_lit(&self, owner: ItemKey, e: ExprId) -> Option<(u64, u32)> {
        let s = &self.fns.get(self.fn_index(owner)?)?.lits.floats;
        s.binary_search_by_key(&e.0, |(x, _)| x.0).ok().and_then(|i| s.get(i)).map(|row| row.1)
    }

    fn float_pat(&self, owner: ItemKey, p: PatId) -> Option<(u64, u32)> {
        let s = &self.fns.get(self.fn_index(owner)?)?.lits.float_pats;
        s.binary_search_by_key(&p.0, |(x, _)| x.0).ok().and_then(|i| s.get(i)).map(|row| row.1)
    }

    fn str_pat(&self, owner: ItemKey, p: PatId) -> Option<&[u8]> {
        let s = &self.fns.get(self.fn_index(owner)?)?.lits.str_pats;
        s.binary_search_by_key(&p.0, |(x, _)| x.0).ok().and_then(|i| s.get(i)).map(|row| &*row.1)
    }

    /// In the first tabled body's world: selection and the projection step read the impls and
    /// the traits, never a body's own scope, so any body's world answers alike.
    fn normalize(&self, trait_: ItemKey, name: tc::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<Option<PTy>, ResolveError> {
        let Some(i) = self.fns.iter().position(|f| f.body.is_some()) else {
            *self.projection_why.borrow_mut() = Some(Box::from("the program tables no body to ask in"));
            return Ok(None);
        };
        let alloc = self.store.tys.alloc();
        let out = self.in_world(i, |w| blaze_typeck::normalize_projection(w, trait_, name, args, ground, alloc)).and_then(|o| o);
        if !matches!(out, Ok(Some(_))) {
            *self.projection_why.borrow_mut() = Some(projection_why(self, trait_, name, args, ground, &out));
        }
        out
    }

    fn const_record(&self, item: ItemKey) -> Option<&DataRecord<Global>> {
        let at = self.const_values.binary_search_by_key(&item, |(k, _)| *k).ok()?;
        Some(&self.const_values.get(at)?.1)
    }

    /// `need` at ground `args` (types of `from`) by the evaluator the program kept: a constant
    /// read by path (`Consts::value_with_args`: a trait's constant selected at `args[0]`), or
    /// a const block or a promoted borrow of a body (`Consts::body_value`, under its key over
    /// the owner's text: `ConstNeed::in_body`). The evaluator checks any body and makes any
    /// impl row the value needs.
    fn const_at(&mut self, need: super::const_at::ConstNeed, from: tc::PTys<'_>, args: &[tc::PTy], build: super::const_at::BuildFacts<'_>) -> Result<DataRecord<Global>, super::const_at::ConstAtWhy> {
        let alloc = self.store.tys.alloc();
        let mut records = Records {
            names: self.front.names,
            keys: &mut self.front.keys,
            index: &self.front.index,
            store: &mut self.store,
            buckets: &mut self.buckets,
            order: BuildOrder::AsAsked,
            // As while `const_values` evaluates: a head's array length met inside this
            // evaluation is `ConstFail::Nested`, never a second evaluation inside the first.
            consts: None,
        };
        let made = match need {
            super::const_at::ConstNeed::Item(item) => self.consts.value_with_args(&mut records, self.prepared, item, from, args, Some(build), alloc),
            super::const_at::ConstNeed::Block { .. } | super::const_at::ConstNeed::Promoted { .. } => {
                let owner = need.item();
                let in_body = records.store.fns.get(&owner).and_then(|h| need.in_body(h.text));
                let Some((owner, root, key)) = in_body else {
                    return Err(super::const_at::ConstAtWhy::Eval(super::consts::ConstFail::Body { item: owner, error: super::body::BodyError::NoHead(owner) }));
                };
                self.consts.body_value(&mut records, self.prepared, owner, root, key, from, args, Some(build), alloc)
            }
        };
        made.map(super::const_at::data_record).map_err(super::const_at::ConstAtWhy::Eval)
    }

    /// From the evaluator the program kept: the record that holds the fn word names its
    /// instance (consts.rs `Consts::fn_instance`).
    fn const_fn_instance(&self, key: blaze_build::InstanceKey, ground: &mut tc::PortableTys<'_>, scratch: Alloc<'_>) -> Option<blaze_build::Instance> {
        self.consts.fn_instance(key, ground, scratch)
    }

    fn const_vtable_ref(&self, key: blaze_build::vtable::VtableKey, ground: &mut tc::PortableTys<'_>, scratch: Alloc<'_>) -> Option<blaze_build::vtable::VtableRef> {
        self.consts.vtable_ref(key, ground, scratch)
    }

    fn evaluates_at_args(&self) -> bool {
        true
    }

    fn last_projection(&self) -> Option<Box<str>> {
        self.projection_why.borrow_mut().take()
    }

    /// The row's `#[repr(..)]`; no row (as `adt`'s `None`): `Missing`, never `repr(Rust)`.
    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, blaze_build::layout::Missing> {
        self.store.adts.get(&key).map(|a| a.repr).ok_or(blaze_build::layout::Missing { item: key })
    }

    /// The row's `rustc_layout_scalar_valid_range_*` bounds (heads.rs `AdtRow::valid`); no row:
    /// `Missing`, as [`Self::repr`].
    fn valid_range(&self, key: ItemKey) -> Result<blaze_build::layout::ValidRange, blaze_build::layout::Missing> {
        self.store.adts.get(&key).map(|a| a.valid).ok_or(blaze_build::layout::Missing { item: key })
    }

    /// A `#[rustc_intrinsic]` fn's table entry, read from its name when it was tabled.
    fn intrinsic(&self, key: ItemKey) -> Option<Intrinsic> {
        self.fns.get(*self.by_key.get(&key)?)?.intrinsic
    }

    /// From the fn's row: its written ABI's unwind category or `#[rustc_nounwind]`
    /// (program/head_abi.rs); `None` for a fn not tabled (its attributes are not read, so no
    /// answer is guessed from its ABI alone).
    fn nounwind(&self, key: ItemKey) -> Option<bool> {
        Some(self.fns.get(*self.by_key.get(&key)?)?.nounwind)
    }

    /// KNOWN FALLBACK, the lazy front end's (lazy/front_end.rs `fn_attrs`): no row answers no
    /// attributes until blaze-build's `Adts::fn_attrs` can say "not tabled".
    fn fn_attrs(&self, key: ItemKey) -> blaze_lir::func::FnAttrs {
        self.by_key.get(&key).and_then(|&i| self.fns.get(i)).map_or_else(blaze_lir::func::FnAttrs::default, |r| r.fn_attrs)
    }

    /// From the fn's row; a trait impl's method that does not say it itself answers with the
    /// row of its trait's declaration of the method of its name (`None` when that row is not
    /// tabled: never guessed `false`).
    fn track_caller(&self, key: ItemKey) -> Option<bool> {
        lazy::seam_rules::track_caller_from(self.front.names, &self.front.keys, &self.store, key, |k| Some(self.fns.get(*self.by_key.get(&k)?)?.track_caller))
    }

    /// From `owner`'s lowered body (`ZirBodyView::site`: item-relative, or the outermost macro call's
    /// range) and the solved file the item is written in, by its shown name (seam_rules.rs).
    fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        let not_live = blaze_build::SiteGap::NotLive { owner };
        let row = self.by_key.get(&owner).and_then(|&i| self.fns.get(i)).ok_or(not_live)?;
        let body = row.body.as_ref().ok_or(not_live)?;
        let anchor_owner = body.param_subst.as_ref().map_or(owner, |(orig, _)| *orig);
        lazy::seam_rules::caller_site(self.front.names, &self.front.keys, &self.store, anchor_owner, body, expr, None)
    }

    /// By seam_rules.rs `caller_site_at`, for item-relative AIR statement spans.
    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        let (anchor_owner, offset) = match self.by_key.get(&owner).and_then(|&i| self.fns.get(i)).and_then(|r| r.body.as_ref()) {
            Some(body) => {
                let anchor_owner = body.param_subst.as_ref().map_or(owner, |(orig, _)| *orig);
                let offset = if body.expanded_text.is_some() { 0 } else { offset };
                (anchor_owner, offset)
            }
            None => {
                let anchor = self
                    .inline_for_specs
                    .iter()
                    .find(|s| self.fns.get(s.row).is_some_and(|r| r.key == owner))
                    .map_or(owner, |s| s.orig);
                (anchor, offset)
            }
        };
        lazy::seam_rules::caller_site_at(self.front.names, &self.front.keys, &self.store, anchor_owner, offset, None)
    }

    /// By seam_rules.rs `def_site`, from the item's head and the names source.
    fn def_site(&self, item: ItemKey) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        let anchor = self
            .inline_for_specs
            .iter()
            .find(|s| self.fns.get(s.row).is_some_and(|r| r.key == item))
            .map_or(item, |s| s.orig);
        lazy::seam_rules::def_site(self.front.names, &self.front.keys, &self.store, anchor, None)
    }

    fn expr_site(&self, owner: ItemKey, expr: ExprId) -> Option<u32> {
        let row = self.fns.get(*self.by_key.get(&owner)?)?;
        lazy::seam_rules::expr_offset(row.body.as_ref()?, expr)
    }

    /// From the item's present first byte in today's text of its file (`NamesSource::item_start`,
    /// item_grain.rs) and that text's line starts: an edit above the item moves the answer and
    /// no record (seam_rules.rs).
    fn source_position(&self, item: ItemKey, site: u32) -> Result<(u32, u32), crate::seam::PositionGap> {
        lazy::seam_rules::source_position(self.front.names, &self.front.keys, &self.store, item, site, None)
    }

    /// A static the program reaches: its head's mutability and `#[thread_local]` (statics.rs).
    fn static_item(&self, key: ItemKey) -> Option<StaticItem> {
        self.statics.kind(key)
    }

    fn foreign_static(&self, key: ItemKey) -> Option<&str> {
        self.statics.foreign(key)
    }

    fn static_records(&self) -> &[(ItemKey, DataRecord<Global>)] {
        &self.statics.values
    }

    /// A tuple struct's or variant's ctor: its ADT and the variant's index there.
    /// From the ADT's row: every variant's value, explicit or implicit (heads.rs `discrs`).
    /// No row: `Missing`, never `None` (which numbers the variants by index).
    fn discriminant(&self, adt: ItemKey, variant: u32) -> Result<Option<i128>, blaze_build::layout::Missing> {
        let row = self.store.adts.get(&adt).ok_or(blaze_build::layout::Missing { item: adt })?;
        Ok(usize::try_from(variant).ok().and_then(|index| row.discrs.as_slice().get(index)).copied())
    }

    fn ctor_of(&self, key: ItemKey) -> Option<(ItemKey, u32)> {
        let adt = self.store.ctors.get(&key)?.adt;
        let variant = self.store.adts.get(&adt)?.variants.iter().position(|v| v.key == key)?;
        Some((adt, u32::try_from(variant).ok()?))
    }

    fn verification_enabled(&self, key: ItemKey) -> Option<parser::VerificationEnabled> {
        crate::front2::consts::item_verification(self.front.names, key)
    }

    fn code_of(&self, i: usize) -> Option<ContentId> {
        let owner = self.fns.get(i)?.key;
        // The evaluator's identity (consts.rs `item_code_id`): a static's fn pointer keys its
        // instance by it, and the run finds that fn's slot by the same key.
        // Its text as the evaluator reads it: a local item's kept text, a library item's own.
        let text = match (self.store.locals.head(owner), self.front.keys.library_in(self.front.names, owner)) {
            (Some(local), _) => Some(local.text),
            // `NamesSource::text_of`'s answer: the names library's item text.
            (None, Some(lib)) => self.front.names.item_text(lib).map(|t| t.text),
            (None, None) => self.store.fns.get(&owner).map(|h| h.text),
        };
        Some(super::consts::item_code_id(self.front.names, owner, text))
    }
}

impl blaze_build::type_name::TypeNames for Front2Program<'_> {
    fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::item_path(self.front.names, &self.front.keys, &self.store, item, out)
    }

    fn assoc_type_name(&self, trait_: ItemKey, name: blaze_typeck::Name, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::assoc_type_name(self.front.names, &self.front.keys, trait_, name, out)
    }

    fn variant_name(&self, adt: ItemKey, variant: u32, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::variant_name(self.front.names, &self.front.keys, adt, variant, out)
    }

    fn field_name(&self, adt: ItemKey, variant: u32, field: u32, out: &mut dyn FnMut(&str)) -> bool {
        super::type_name::field_name(self.front.names, &self.front.keys, adt, variant, field, out)
    }
}

#[cfg(test)]
mod object_const_tests {
    use super::lazy::LazyProgram;
    use crate::crates::{Inputs, UserCrate};
    use crate::front2::keys::checker_of;
    use crate::front2::stalled_goals::tests::fixture_toolchain;
    use crate::refusal::SourceFile;
    use crate::seam::FrontEnd;

    #[test]
    fn lazy_check_publishes_only_runtime_calls_and_source_literals() {
        const SOURCE: &str = r#"#![feature(blaze_verify)]
spec fn model() -> u32 { 13u32 }
proof fn lemma() {}
fn main() {
    ghost let snapshot = model();
    proof { lemma(); }
    let _ = 42u32;
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let toolchain = fixture_toolchain();
        let files = [("/verify/src/main.rs".to_owned(), SOURCE.to_owned())];
        let user = UserCrate {
            name: "verify", dir: "/verify/", root: "/verify/src/main.rs", files: &files,
            edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"),
            panic: blaze_build::Panic::Unwind,
        };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "fixture frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &toolchain), "fixture crate");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let key = |name: &str| -> blaze_typeck::ItemKey {
            crate::must_some(names.items(0)
                .find_map(|(item, _, _)| (names.item_text(item).and_then(|t| t.name) == Some(name)).then_some(checker_of(item))), "fixture item")
        };
        let mut lazy = crate::must_ok(LazyProgram::new(&names, &frame, &sources, None, alloc), "lazy program");
        let main = key("main");
        let (row, checked) = crate::must_some(crate::must_ok(lazy.check_one(main), "check main"), "runtime body");
        let absent = lazy.fn_count();
        assert!(lazy.function(absent).is_none());
        assert!(lazy.sig(absent).is_none());
        assert!(lazy.code_of(absent).is_none());
        let (body, _) = crate::must_some(lazy.function(row).and_then(|facts| facts.body), "published body");
        let view = body.view(blaze_typeck::PTys::EMPTY);
        assert!(blaze_typeck::CheckedExecBody::from_published(&view, &checked).is_some());
        assert!(checked.callees.is_empty());
        let literal = crate::must_some(view.exprs.iter().position(|e| matches!(e, blaze_typeck::Expr::Lit(_))), "runtime literal");
        let literal = crate::must_ok(u32::try_from(literal), "fixture literal index");
        let source = view.source_expr(blaze_typeck::ExprId(literal));
        assert!(source.0 > literal);
        assert_eq!(lazy.int_lit(main, source), Some(42));

        // A cache hit reconstructs the same runtime nodes from the original syntax.
        let mut replay = crate::must_ok(LazyProgram::new(&names, &frame, &sources, None, alloc), "replay program");
        let bytes = crate::must_ok(blaze_typeck::checked_record::encode(&checked, alloc), "encode runtime check");
        let mut records = super::lazy::typed::Given {
            key: main,
            got: Some(Ok(crate::must_ok(blaze_typeck::checked_record::decode(&bytes, alloc), "decode runtime check"))),
        };
        let (restored, columns) = crate::must_some(crate::must_ok(replay.check_one_typed(main, &mut records), "replay"), "runtime body");
        let (rebuilt, _) = crate::must_some(replay.function(restored).and_then(|facts| facts.body), "rebuilt body");
        assert_eq!(rebuilt.source_exprs.as_slice(), view.source_exprs);
        assert_eq!(columns.expr_ty.as_slice(), checked.expr_ty.as_slice());
        assert_eq!(replay.int_lit(main, source), Some(42));
        for name in ["model", "lemma"] {
            assert!(crate::must_ok(lazy.check_one(key(name)), "check verification body").is_none());
        }
    }

    /// `object_tables` must evaluate const expressions inside trait member signatures (such as
    /// `BlobStore::get_cells` returning a fixed-size `[u8; BYTES_PER_CELL]` alias) instead of
    /// refusing with `NeedConst`.
    #[test]
    fn object_trait_evaluates_const_lengths_in_trait_members() {
        const SOURCE: &str = r#"
const BYTES: usize = 32;
type Cell = [u8; BYTES];

pub trait BlobLike {
    fn get_cell(&self) -> Cell;
}

struct Dummy;
impl BlobLike for Dummy {
    fn get_cell(&self) -> Cell {
        [0u8; BYTES]
    }
}

fn read(store: &dyn BlobLike) -> usize {
    store.get_cell().len()
}

fn main() {
    let d = Dummy;
    let _ = read(&d);
}
"#;
        with_object_table(SOURCE, "BlobLike", |lazy, key| {
            assert!(lazy.object_trait(key).is_some(), "BlobLike object trait must be available");
        });
    }

    #[test]
    fn object_shape_hashes_supertrait_arguments_in_the_dag_domain() {
        let source = "pub trait Parent<T> {} pub trait Child: Parent<bool> { type Value; } fn main() {}";
        with_object_table(source, "Child", |lazy, key| {
            let child = crate::must_some(lazy.object_trait(key), "Child table");
            assert!(child.methods.is_empty(), "an associated type occupies no method slot");
            let [edge] = child.supers else { panic!("expected one supertrait") };
            let parent = crate::must_some(lazy.object_trait(edge.trait_), "Parent table");
            let mut expected = blaze_ids::Hasher::new("blaze-ladder front2 object trait 5");
            expected.update(&key.0.to_le_bytes()).update(&edge.trait_.0.to_le_bytes())
                .update(&parent.shape.0).update(&1u32.to_le_bytes());
            // Pin the term encoding independently of the writer: DAG v1, Bool, end.
            expected.part(&[255]).part(&[0]).part(&[254]);
            assert_eq!(child.shape, expected.finish());
        });
    }

    fn with_object_table(source: &str, name: &str, verify: impl FnOnce(&LazyProgram<'_>, blaze_typeck::ItemKey)) {
        let alloc = blaze_own::testing::heap().alloc();
        let tc = fixture_toolchain();
        let files = [("/obj_const/src/main.rs".to_owned(), source.to_owned())];
        let user = UserCrate {
            name: "obj_const", dir: "/obj_const/", root: "/obj_const/src/main.rs", files: &files,
            edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"), panic: blaze_build::Panic::Unwind,
        };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "fixture frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture crate");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: source }];
        let trait_key = crate::must_some(names
            .items(0)
            .find_map(|(item, _, _)| (names.item_text(item).and_then(|t| t.name) == Some(name)).then_some(checker_of(item))), "fixture trait");
        let mut lazy = crate::must_ok(LazyProgram::new(&names, &frame, &sources, None, alloc), "lazy program");
        assert!(crate::must_ok(lazy.object_table(trait_key), "build trait object table"), "object_table must build and cache {name}");
        verify(&lazy, trait_key);
    }

    fn resolve_with_fills<F: FrontEnd>(
        lazy: &mut F,
        anchor_row: usize,
        item: blaze_typeck::ItemKey,
        args: blaze_typeck::List,
        ground: &mut blaze_typeck::PortableTys<'_>,
    ) -> blaze_typeck::ItemKey {
        for _ in 0..16 {
            match lazy.resolve(anchor_row, item, args, ground) {
                Ok((resolved, _)) => return resolved,
                Err(blaze_typeck::ResolveError::Missing(_)) => {
                    assert!(crate::must_ok(lazy.make_asked(anchor_row), "make_asked"), "expected fills for {item:?}");
                }
                Err(other) => panic!("unexpected resolve error for {item:?}: {other:?}"),
            }
        }
        panic!("resolve did not converge for {item:?}");
    }

    /// Causal regression test for Linux `stage Scripts` 0%-CPU deadlock (Wave 14A):
    /// `LazyProgram::drop_trait` / `lang_trait_fn` must file `Origin::Member` for `Drop::drop`,
    /// `can_share_resolve` must refuse identity caching for unfiled/unloaded trait methods, and
    /// `LazyProgram::resolve` must locate & file any unfiled member key BEFORE calling
    /// `resolve_instance` so defaulted trait methods (notably `core::ops::Drop::drop`'s default
    /// `pin_drop` no-op body) never misresolve to themselves instead of `impl Drop for Guard`.
    #[test]
    fn lazy_resolve_files_unfiled_defaulted_trait_and_drop_member_origins() {
        use crate::front2::keys::{MemberKind, Origin, member_key_of};
        use blaze_id::{ContentId, CrateItemKey};
        use blaze_scope::graph::{CrateId, Sysroot};
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_scope::task::Serial;
        use blaze_surface::Edition;
        use blaze_typeck::{PNode, PortableTys};
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        const CORE: &str = r#"#![no_core]
#![feature(no_core, lang_items)]
pub mod marker {
    #[lang = "pointee_sized"]
    pub trait PointeeSized {}
    #[lang = "meta_sized"]
    pub trait MetaSized: PointeeSized {}
    #[lang = "sized"]
    pub trait Sized: MetaSized {}
}
pub mod ops {
    #[lang = "drop"]
    pub trait Drop {
        fn drop(&mut self) {}
    }
}
pub mod prelude {
    pub mod v1 {
        pub use crate::marker::Sized;
        pub use crate::ops::Drop;
    }
    pub mod rust_2021 {
        pub use super::v1::{Drop, Sized};
    }
    pub mod rust_2024 {
        pub use super::v1::{Drop, Sized};
    }
}
"#;

        const APP: &str = r#"#![no_std]
pub struct Guard<'a>(pub &'a mut u32);

impl<'a> Drop for Guard<'a> {
    fn drop(&mut self) {
        *self.0 = 1;
    }
}

pub trait Defaulted {
    fn run(&self) -> u32 {
        0
    }
}

impl<'a> Defaulted for Guard<'a> {
    fn run(&self) -> u32 {
        42
    }
}

pub fn anchor() {}
"#;

        struct MiniTexts;
        impl<'a> SourceTexts<'a> for MiniTexts {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                match (krate, path) {
                    (0, "/app/lib.rs") => Some(APP),
                    (1, "/core/lib.rs") => Some(CORE),
                    _ => None,
                }
            }
        }

        let mk = |name: &'static str, root: &'static str, deps: &'static [(&'static str, usize)]| CrateInput {
            name,
            key: CrateItemKey(ContentId::of("blaze-ladder drop origin test", name.as_bytes())),
            edition: Edition::E2021,
            implicit: Implicit {
                std: StdIs::Rust,
                prelude: Prelude::Rust(edition::Edition::Edition2021),
                proc_macro: false,
                entry: false,
            },
            root,
            shown_from: "/",
            features: &[],
            deps,
            cfg: &[],
            script: None,
        };
        let crates = [mk("app", "/app/lib.rs", &[("core", 1)]), mk("core", "/core/lib.rs", &[])];
        let sysroot = Sysroot { core: Some(CrateId(1)), ..Sysroot::default() };
        let alloc = blaze_own::testing::heap().alloc();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "fixture frame");
        let erased = blaze_own::Erased::new(&frame);
        let names = crate::must_ok(resolve_crates(&crates, sysroot, &MiniTexts, &Serial, erased.bump()), "resolve mini crates");
        let sources = [SourceFile { path: "lib.rs", text: APP }];

        let find_item = |target: &str| {
            names
                .items(0)
                .find_map(|(item, _, _)| (names.item_text(item).and_then(|t| t.name) == Some(target)).then_some(checker_of(item)))
                .unwrap_or_else(|| panic!("fixture item `{target}`"))
        };
        let guard_key = find_item("Guard");
        let defaulted_key = find_item("Defaulted");
        let anchor_key = find_item("anchor");

        let mut lazy = crate::must_ok(LazyProgram::new(&names, &frame, &sources, Some(anchor_key), alloc), "lazy program");
        let _checked = crate::must_ok(lazy.check_one(anchor_key), "check anchor");
        let anchor_row = crate::must_some(lazy.fn_index(anchor_key), "anchor row");

        // 1. `drop_trait()` -> `lang_trait_fn(LangItem::Drop, "drop")` must file `Origin::Member`.
        let (drop_tr, drop_fn) = crate::must_some(lazy.drop_trait(), "core Drop lang trait");
        let drop_fn = crate::must_some(drop_fn, "Drop::drop method key");
        assert!(
            matches!(
                lazy.debug_origin(drop_fn),
                Some(Origin::Member { container, kind: MemberKind::Fn, name })
                    if *container == drop_tr && name.as_ref() == "drop"
            ),
            "lang_trait_fn must file Origin::Member for Drop::drop"
        );

        let mut ground = PortableTys::new_in(alloc);
        let guard_ty = crate::must_ok(ground.intern(PNode::Adt(guard_key, blaze_typeck::List::EMPTY)), "Guard PTy");
        let guard_args = crate::must_ok(ground.intern_list(&[guard_ty]), "Guard args");

        // 2. Resolving `Drop::drop` for `Guard` must select `impl<'a> Drop for Guard<'a>::drop`,
        //    NEVER `Drop::drop`'s default no-op body.
        let resolved_drop = resolve_with_fills(&mut lazy, anchor_row, drop_fn, guard_args, &mut ground);
        assert_ne!(
            resolved_drop, drop_fn,
            "Drop::drop for Guard must resolve to impl Drop::drop, not the trait default body"
        );
        assert!(
            matches!(
                lazy.debug_origin(resolved_drop),
                Some(Origin::Member { container, kind: MemberKind::Fn, name })
                    if *container != drop_tr && name.as_ref() == "drop"
            ),
            "resolved Drop::drop must be an impl member fn, got {:?}",
            lazy.debug_origin(resolved_drop)
        );

        // 3. Unfiled non-lang defaulted trait method key: `can_share_resolve` refuses identity
        //    poisoning and `resolve` locates + files its `Origin::Member` to select `impl Defaulted`.
        let unfiled_run = member_key_of(defaulted_key, MemberKind::Fn, "run");
        assert!(
            lazy.debug_origin(unfiled_run).is_none(),
            "precondition: Defaulted::run origin must not be filed yet"
        );
        assert!(
            !lazy.can_share_resolve(unfiled_run, Some(unfiled_run)),
            "unfiled member key must never poison SharedLazyFront with an identity resolution"
        );
        let resolved_run = resolve_with_fills(&mut lazy, anchor_row, unfiled_run, guard_args, &mut ground);
        assert_ne!(
            resolved_run, unfiled_run,
            "unfiled Defaulted::run for Guard must resolve to impl Defaulted::run, not default body"
        );
        assert!(
            matches!(
                lazy.debug_origin(resolved_run),
                Some(Origin::Member { container, kind: MemberKind::Fn, name })
                    if *container != defaulted_key && name.as_ref() == "run"
            ),
            "resolved Defaulted::run must be an impl member fn, got {:?}",
            lazy.debug_origin(resolved_run)
        );
    }
}
