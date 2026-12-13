//! The ONE place rows are added (`&mut self`): `check_one` and what it makes, and `done`.
//!
//! Per body, what `Front2Program::make_from` does for the whole program: the body lowered and
//! checked (`lower_made`, `check_body`), a row for each fn it calls (as `program/tabled.rs`
//! `row` makes one, without a body), the row of each ADT its types name (make_from's rounds),
//! each constant it reads by value (`const_values`). The build reads the same body and
//! type overlay that the checker used.

use super::super::{
    Alloc, At, Body, BodyError, Box, CheckFail, Checked, DataRecord, FnKind, Front2Refusal, Global, HashMap,
    Intrinsic, ItemKey, LibKey, MemberKind, PTy, PTys, PortableTys, Spelling, StartOf,
    String, Vec, body_references, check_body, checker_of, eval_const, format, literals, lower_again,
    object_tables, start_of, symbols_of, tc,
};
use super::{
    FnRow, LazyProgram, LazyRefusal, Live, Map, PositionSource, ROW_CHECKED, Rows, SeedError, Span, seam_rules,
};

use crate::front2::program::head_abi::{BuildAbi, head_abi};
use crate::front2::heads::Want;
use crate::front2::keys::Origin;
use crate::front2::lower_made::{LowerTarget, lower_made};
use crate::run::make_one::LoweringCounts;
use crate::seam::{FrontEnd, TypeRecordSource};
use crate::front2::inline_for::SpecRow;

type Filled<'n, R> = Result<Option<(R, Checked<'static>, Vec<ItemKey, Alloc<'n>>)>, LazyRefusal>;

#[derive(Default)]
struct BodyNeeds {
    coroutine: bool,
    index: bool,
    format: bool,
}

impl BodyNeeds {
    fn of(exprs: &[tc::Expr]) -> Self {
        let mut needs = Self::default();
        for expr in exprs {
            needs.coroutine |= matches!(expr, tc::Expr::AsyncBlock { .. } | tc::Expr::Closure { is_async: true, .. });
            needs.index |= matches!(expr, tc::Expr::Index { .. });
            needs.format |= matches!(expr, tc::Expr::FormatArgs { .. });
        }
        needs
    }
}

// Binding is per (caller, callee), independent of the number of call sites.
// Retain first occurrences in seam order, without changing row creation order.
fn binding_order(callees: &mut Vec<ItemKey, Alloc<'_>>, values: usize, alloc: Alloc<'_>) {
    callees.rotate_left(values);
    if callees.len() <= 1 {
        return;
    }
    if callees.len() <= 8 {
        let mut seen = [None; 8];
        callees.retain(|&key| {
            for entry in &mut seen {
                if *entry == Some(key) {
                    return false;
                }
                if entry.is_none() {
                    *entry = Some(key);
                    break;
                }
            }
            true
        });
    } else {
        let mut seen = Map::new_in(alloc);
        callees.retain(|&k| seen.insert(k, ()).is_none());
    }
}

/// A static made for record verification or emission.
pub enum StaticMade<'a> {
    /// An evaluated initializer and the kind used to emit it.
    Rust { kind: blaze_build::StaticItem, value: &'a crate::seam::SeamData },
    /// An extern declaration whose storage is supplied by its C symbol.
    Foreign { kind: blaze_build::StaticItem },
}

fn file_static<T>(rows: &mut Vec<(ItemKey, T), Global>, key: ItemKey, value: T) {
    if let Err(at) = rows.binary_search_by_key(&key, |(k, _)| *k) {
        rows.insert(at, (key, value));
    }
}

/// Explicit records take precedence over the attached image.
pub(super) enum Typer<'r> {
    Check,
    /// The body's columns read from the check's record, never checked here; a gap is a typed
    /// refusal naming the body ([`LazyRefusal::Typed`]).
    Record(&'r mut dyn super::typed::TypedRecords),
}

impl<'n, S: PositionSource<'n>> LazyProgram<'n, S> {
    /// Keep the existing round cache in its owning crate. RoundCx validates
    /// the immutable solver scope and rolls back holed, local or unversioned
    /// rounds. Never reuse a selection made under another crate's visibility.
    fn select_facts(&mut self, krate: Option<usize>) {
        if self.store.stretch_facts_crate == krate {
            return;
        }
        if let (Some(old), Some(cache)) = (self.store.stretch_facts_crate, self.store.stretch_facts.take()) {
            self.facts_by_crate.insert(old, cache);
        }
        self.store.stretch_facts_crate = krate;
        self.store.stretch_facts = krate.map(|id| {
            self.facts_by_crate.remove(&id).unwrap_or_else(|| tc::infer::FactCache::new_in(self.store.tys.alloc()))
        });
    }

    /// The seam's `check_one` (module docs, step 1). A declaration with no body answers
    /// `Ok(None)`. A key the records search cannot find gives [`LazyRefusal::NotFound`].
    pub(super) fn check_one_key(&mut self, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, LazyRefusal> {
        Ok(self.check_one_key_by(key, Typer::Check)?.map(|(i, checked, _)| (i, checked)))
    }

    pub(super) fn check_one_key_by(&mut self, key: ItemKey, typer: Typer<'_>)
        -> Filled<'n, usize>
    {
        use blaze_core::wait::Clock as _;
        if self.rows.index_of(key).is_some_and(|i| self.rows.is_checked(i)) {
            return Err(LazyRefusal::AskedTwice { key });
        }
        self.last_check_timings = crate::seam::CheckTimings::default();
        let clock = self.clock;
        let elapsed_ns = |from: Option<core::time::Duration>| -> u64 {
            match (clock, from) {
                (Some(c), Some(t0)) => u64::try_from(c.now().saturating_sub(t0).as_nanos()).unwrap_or(u64::MAX),
                (None, _) | (Some(_), None) => 0,
            }
        };
        let t_open = clock.map(|c| c.now());
        let (target, want) = self.target_of(key)?;
        self.last_check_timings.open_names_ns = elapsed_ns(t_open);
        let function: Box<str> = self.shown(key).into_boxed_str();
        let prepared = self.prepared;
        let t_lower = clock.map(|c| c.now());
        let lowered = {
            let mut r = self.records(true);
            lower_made(&mut r, prepared, target)
        };
        self.last_check_timings.lower_body_ns = elapsed_ns(t_lower);
        let mut made = match lowered {
            Ok(body) => {
                self.lowerings.bodies_lowered += 1;
                body
            }
            Err(BodyError::NoBody(owner)) if owner == key => {
                // A free fn can reach lowering before its head has been made. Its declaration
                // decides whether the missing body is expected.
                if !self.store.fns.contains_key(&key) {
                    self.make_want(want, key, "check_one_key_by (a body-less fn's head)")?;
                }
                if self.store.fns.get(&key).is_some_and(|head| !head.has_body) {
                    return Ok(None);
                }
                return Err(LazyRefusal::Lower { function, error: BodyError::NoBody(owner) });
            }
            Err(error) => return Err(LazyRefusal::Lower { function, error }),
        };
        let t_type = clock.map(|c| c.now());
        let alloc = self.store.tys.alloc();
        let (record, world_id) = match typer {
            // Verification owners deliberately have no executable cache entry.
            Typer::Record(_) if made.typeck.fn_mode != tc::FnMode::Exec => return Ok(None),
            Typer::Record(records) => (Some(records.typed(key)), None),
            Typer::Check => match self.world().and_then(|world| world.checked(key, self.store.tys.alloc())) {
                Some((id, checked)) => (Some(checked), Some(id)),
                None => (None, None),
            },
        };
        let checked = if let Some(result) = record {
            self.last_check_timings.type_record_source = Some(if world_id.is_some() {
                TypeRecordSource::World
            } else {
                TypeRecordSource::Supplied
            });
            let checked = match result {
                Ok(checked) => checked,
                Err(gap) => return Err(LazyRefusal::Typed { function, gap }),
            };
            if !made.typeck.inline_fors.is_empty() {
                let expanded = crate::front2::inline_for::expand_concrete_body(&mut self.records(true), prepared, &mut made);
                expanded.map_err(|error| self.check_refusal(&function, error))?;
            }
            // The checked record already has dense execution IDs. Reconstruct
            // just its matching syntax, without compacting those columns twice.
            if !tc::project_owned_body(&mut made.typeck, alloc) {
                return Ok(None);
            }
            let view = made.typeck.view(tc::PTys::EMPTY);
            if tc::CheckedExecBody::from_published(&view, &checked).is_none() {
                let error = tc::CheckError::Malformed(tc::Malformed::ExecProjection { owner: key });
                return Err(self.check_refusal(&function, CheckFail::Check { owner: key, error }));
            }
            // The image carries witnesses, but only the local store can answer
            // subsequent closure and coroutine questions about this lowering.
            if !self.store.fns.contains_key(&key) {
                self.make_want(want, key, "decoded body owner's head")?;
            }
            let filed = crate::front2::opaque_auto::file(&mut self.records(true), &made, &checked);
            filed.map_err(|error| self.check_refusal(&function, error))?;
            checked
        } else {
            let checked = if made.typeck.inline_fors.is_empty() {
                self.last_check_timings.type_record_source = Some(TypeRecordSource::Check);
                let view = made.lowered.view();
                let spell = match Spelling::of(&view) {
                    Ok(spell) => spell,
                    Err(_) => return Err(LazyRefusal::Spell { function }),
                };
                let scope = made.scope(&spell);
                self.select_facts(self.front.names.crate_of(scope.module));
                self.store.round_watch = clock.map(|clock| crate::front2::check::RoundWatch {
                    owner: key, clock, rounds: 0, elapsed: core::time::Duration::ZERO,
                });
                let result = check_body(&mut self.records(true), &made, &scope);
                if let Some(watch) = self.store.round_watch.take() {
                    self.last_check_timings.rounds = watch.rounds;
                    self.last_check_timings.rounds_ns = u64::try_from(watch.elapsed.as_nanos()).unwrap_or(u64::MAX);
                }
                result
            } else {
                self.last_check_timings.type_record_source = Some(TypeRecordSource::InlineFor);
                let mut r = self.records(true);
                crate::front2::inline_for::unroll_concrete_body(&mut r, prepared, &mut made)
            };
            let mut checked = checked.map_err(|error| self.check_refusal(&function, error))?;
            self.counts.checked += 1;
            if !crate::front2::program::publish_exec(&mut made, &mut checked, alloc)
                .map_err(|error| self.check_refusal(&function, error))?
            {
                return Ok(None);
            }
            checked
        };
        self.last_check_timings.type_record_ns = elapsed_ns(t_type);
        let t_facts = clock.map(|c| c.now());
        let i = self.row(key, false)?;
        let callees = self.table_body_facts(i, key, world_id, made, &checked, &function)?;
        self.last_check_timings.table_facts_ns = elapsed_ns(t_facts);
        Ok(Some((i, checked, callees)))
    }

    /// File ADTs before their constructors. Return the exact call and function-value
    /// edges to bind once the rows are complete. Specializations have their own key.
    fn table_body_facts(&mut self, i: usize, fmt_owner: ItemKey, world_id: Option<blaze_build::compiled_world::WorldFnId>, mut made: Body<'n>, checked: &Checked<'static>, function: &str)
        -> Result<Vec<ItemKey, Alloc<'n>>, LazyRefusal>
    {
        enum Head { Callee(ItemKey), Opaque(ItemKey) }
        let mut adts = Vec::new_in(self.alloc);
        let mut heads = Vec::new_in(self.alloc);
        let mut callees = Vec::new_in(self.alloc);
        let mut consts = Vec::new_in(self.alloc);
        let mut objects = Vec::new_in(self.alloc);
        let mut statics = Vec::new_in(self.alloc);
        let types = checked.types.view();
        for &node in types.nodes() {
            match node {
                tc::PNode::Adt(k, _) if !self.store.adts.contains_key(&k) => adts.push(k),
                tc::PNode::Dynamic(list) => {
                    if let Some(k) = tc::object_principal(types, list).filter(|k| !self.objects.contains_key(k)) {
                        objects.push(k);
                    }
                }
                // Preserve type order, after constructors and explicit calls have rows.
                tc::PNode::FnDef(k, _) if self.rows.by_key.get().0.get(&k).is_none() => heads.push(Head::Callee(k)),
                tc::PNode::Opaque(k, _) => heads.push(Head::Opaque(k)),
                tc::PNode::Adt(..) | tc::PNode::FnDef(..) // already filed
                | tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(_) | tc::PNode::Uint(_)
                | tc::PNode::Float(_) | tc::PNode::Str | tc::PNode::Never
                | tc::PNode::Tuple(_) | tc::PNode::Record(..) | tc::PNode::Union(_)
                | tc::PNode::Ref(..) | tc::PNode::OutRef(_) | tc::PNode::Ptr(..)
                | tc::PNode::Array(..) | tc::PNode::Slice(_) | tc::PNode::Pat(..)
                | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
                | tc::PNode::Coroutine { .. } | tc::PNode::Param(_) | tc::PNode::Alias { .. }
                | tc::PNode::Infer | tc::PNode::Error | tc::PNode::ConstValue { .. }
                | tc::PNode::ConstParam(_) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
                | tc::PNode::ExAuto(_) | tc::PNode::Foreign(_) => {}
            }
        }
        body_references(checked, |k| callees.push(k), &mut consts, &mut statics);
        let values = callees.len();
        callees.extend_from_slice(checked.callees.column::<1>());
        // A world edge can only target another world row. Declarations, function
        // values and type-only FnDefs still need the actual checked columns above.
        // Only the image that supplied this body may add further head dependencies.
        if let (Some(id), Some(world)) = (world_id, self.world()) {
            adts.extend(world.adts(id));
            heads.extend(world.callees(id).map(Head::Callee));
            heads.extend(world.opaques(id).map(Head::Opaque));
            // World constant IDs lack site arguments. Where any occur, only
            // body_references can distinguish values from deferred instances.
            if checked.const_args.column::<0>().is_empty() && checked.pat_const_args.column::<0>().is_empty() {
                consts.extend(world.consts(id));
            }
        }
        use blaze_core::wait::Clock as _;
        let clock = self.clock;
        let now = || clock.map_or(0, |c| u64::try_from(c.now().as_nanos()).unwrap_or(u64::MAX));
        let start = now();
        self.adt_rows(adts)?;
        let heads_start = now();
        let mut opaque_ns = 0u64;
        for &callee in &callees {
            self.callee_row(callee)?;
        }
        crate::front2::program::bind_exec(&self.store, &mut made, checked)
            .map_err(|error| self.check_refusal(function, error))?;
        for head in heads {
            match head {
                Head::Opaque(k) => {
                    let before = now();
                    self.ensure_opaque(k)?;
                    opaque_ns += now().saturating_sub(before);
                }
                Head::Callee(k) => {
                    self.callee_row(k)?;
                }
            }
        }
        let lang_start = now();
        let needs = BodyNeeds::of(&made.typeck.exprs);
        if needs.coroutine {
            self.async_rows()?;
        }
        self.closure_rows(checked)?;
        self.deref_and_index_rows(needs.index, checked)?;
        if needs.format {
            self.fmt_rows(&made, fmt_owner, function)?;
        }
        // Again after the callees' and async items' heads: their types name ADTs too (the
        // rounds over the store's table pick them up; nothing missing is nothing made).
        let close_start = now();
        self.adt_rows(Vec::new_in(self.alloc))?;
        let data_start = now();
        self.last_check_timings.fact_adts_ns = heads_start.saturating_sub(start) + data_start.saturating_sub(close_start);
        self.last_check_timings.fact_heads_ns = lang_start.saturating_sub(heads_start);
        self.last_check_timings.fact_opaque_ns = opaque_ns;
        self.last_check_timings.fact_lang_ns = close_start.saturating_sub(lang_start);
        let mut objects_start = data_start;
        if !consts.is_empty() {
            self.body_consts(fmt_owner, consts)?;
            objects_start = now();
            self.last_check_timings.fact_consts_ns = objects_start.saturating_sub(data_start);
        }
        if !statics.is_empty() {
            let before = objects_start;
            self.body_statics(fmt_owner, function, statics)?;
            objects_start = now();
            self.last_check_timings.fact_statics_ns = objects_start.saturating_sub(before);
        }
        self.body_objects(objects, function)?;
        self.last_check_timings.fact_objects_ns = now().saturating_sub(objects_start);
        // Its async blocks' state recipes (coroutine_recipes.rs, as `Front2Program::make_from`
        // makes them), AFTER its callees' heads are in the store: the lowering relates a call
        // through its callee's signature (an `async fn` called with an `.await`, its future's
        // lifetimes), and with no head there the call is refused `ElisionAmbiguous`. A body
        // with no async block asks nothing.
        if needs.coroutine {
            self.body_recipes(&made, checked, function)?;
        }
        self.keep_body(i, made, function)?;
        binding_order(&mut callees, values, self.store.work_alloc());
        Ok(callees)
    }

    /// On-demand specialization of a generic `inline for` function at row `orig_i` for concrete
    /// ground `args` (in `ground`): unrolls and checks the monomorphized body, tables all its
    /// dependencies and head facts into a new row and
    /// hands over `(spec, checked, callees)`. Returns `Ok(None)` if row `orig_i` has no
    /// unexpanded generic `inline for` loops or `args` cannot be specialized.
    pub(super) fn specialize_inline_for_row(
        &mut self,
        orig_i: usize,
        args: &[PTy],
        ground: PTys<'_>,
    ) -> Filled<'n, SpecRow> {
        if args.is_empty() {
            return Ok(None);
        }
        let has_inline_for = self.live_of(orig_i).is_some_and(|l| !l.made.typeck.inline_fors.is_empty());
        if !has_inline_for {
            return Ok(None);
        }
        let Some(&orig_key) = self.rows.cols.keys().get(orig_i) else {
            return Ok(None);
        };
        let function = self.shown(orig_key).into_boxed_str();
        let prepared = self.prepared;
        let specialized = {
            let mut r = self.records(true);
            crate::front2::inline_for::specialize_one_generic_inline_for(&mut r, prepared, orig_key, ground, args)
        };
        let Some(spec) = specialized.map_err(|error| self.check_refusal(&function, error))? else {
            return Ok(None);
        };
        let spec_i = self.push_specialized_row(orig_i, spec.spec_key, &function)?;
        self.counts.checked += 1;
        let callees = self.table_body_facts(spec_i, orig_key, None, spec.body, &spec.checked, &function)?;
        Ok(Some((SpecRow { orig: orig_key, args: spec.args, row: spec_i }, spec.checked, callees)))
    }

    fn push_specialized_row(&mut self, orig_i: usize, spec_key: ItemKey, function: &str) -> Result<usize, LazyRefusal> {
        let i = self.rows.len();
        let idx = self.rows.next_index(function)?;
        let missing = || LazyRefusal::Table { function: function.into() };
        let orig = self.rows.cols.get(orig_i).ok_or_else(missing)?;
        let row = FnRow {
            key: spec_key,
            kind: FnKind::Free,
            abi: *orig.abi,
            flags: *orig.flags & !ROW_CHECKED,
            fn_attrs: *orig.fn_attrs,
            at: *orig.at,
            path: *orig.path,
            symbol: *orig.symbol,
            export: None,
            intrinsic: *orig.intrinsic,
            live: None,
        };
        self.rows.cols.push(row);
        with alloc = self.rows.by_key.get().1 { self.rows.by_key.insert(spec_key, idx); }
        self.counts.rows += 1;
        Ok(i)
    }

    /// Decides where the process starts, once, by THE start rule (program.rs `start_of`, as
    /// run/special.rs `roots` takes it): an exported entry; else a Rust root's `fn main` (found
    /// by run_entry.rs `root_main`) through the linked `#[lang = "start"]`, its head read into
    /// THIS program's store (start.rs `rust_start`: `T`, `main`'s return type, is a type of the
    /// store's table, the one the back half reads); else `main` called directly. What the seam's
    /// `rust_start` answers. Reads crate 0's fn rows and their attributes, the linked crates'
    /// lang rows, and for a Rust start `main`'s head; no body.
    ///
    /// `start` is what the front's roots say (run/special.rs `MakerStart`): `ByRule` is the
    /// above, a program's run; `Direct(f)` is a test's run, `f` called directly, and the rule
    /// (and so the crate's `fn main`) is not asked at all.
    pub fn decide_start(&mut self, start: crate::run::special::MakerStart) -> Result<(), crate::run::special::RootsError> {
        use crate::front2::start::{Entry2, rust_start};
        use crate::run::special::{MakerStart, RootsError};
        let names = self.front.names;
        if let MakerStart::Direct(entry) = start {
            self.start = Some(Entry2::Direct(entry));
            return Ok(());
        }
        let entry = match start_of(names, self.alloc).map_err(RootsError::Start)? {
            StartOf::Exported(e) => e,
            StartOf::LangStart(lang_start) => {
                let main = crate::front2::program::run_entry::root_main(names).map_err(RootsError::Entry)?;
                Entry2::Rust(rust_start(names, lang_start, main, &mut self.store, &mut self.front.keys).map_err(RootsError::Start)?)
            }
            StartOf::Direct => Entry2::Direct(crate::front2::program::run_entry::root_main(names).map_err(RootsError::Entry)?),
        };
        self.start = Some(entry);
        Ok(())
    }

    /// Retargets a `MakerStart::Direct(_)` program to another direct test entry in the same
    /// suite without rebuilding the program or any cached heads, bodies, or tables. Refuses
    /// (`false`) if the program was started by rule (`Entry2::Rust`, `Hosted`, `CMain`) or has
    /// no start decided yet.
    pub fn set_direct_entry(&mut self, entry: Option<ItemKey>, direct: blaze_id::ItemKey) -> bool {
        if !matches!(self.start, Some(crate::front2::start::Entry2::Direct(_))) {
            return false;
        }
        self.entry_key = entry;
        self.start = Some(crate::front2::start::Entry2::Direct(direct));
        true
    }

    /// The seam's `head_row`: fn item `key`'s row from its head, made once, no body lowered or
    /// checked. Its head is made first by THE one rule for a key's want (front2 fill.rs
    /// `want_of_key`): a fn's signature, an impl member's `MemberFn`, a trait's members, and
    /// for a ctor its ADT's head (a tuple struct's ctor is a member key with no library key,
    /// which `target_of` refuses, so it is not asked here). Then the row as a callee's
    /// (`callee_row`: a trait's fn called by its trait's path tabled as declared, a ctor by
    /// `row`'s ctor arm, an `extern` fn and an intrinsic as `row` places them).
    ///
    /// The fn item an instance's ARGUMENTS hold is the case no body's check covers (t1530, 36
    /// tests: `Result::map` at `NonZero::<u64>::new`, `Option::map` at `Into::into`, fastrand's
    /// `try_with_rng(Rng::fork)`, a fn handed to `OnceLock::get_or_init`): the body that named
    /// it as a value was found by its record, so nothing of this run made its head and the
    /// build's `Adts::abi` had no answer.
    pub(super) fn head_row_key(&mut self, key: ItemKey) -> Result<usize, LazyRefusal> {
        if let Some(i) = self.rows.index_of(key) {
            return Ok(i);
        }
        self.locate(key)?;
        if !self.store.fns.contains_key(&key) && !self.store.ctors.contains_key(&key) {
            let want = crate::front2::fill::want_of_key(self.front.names, &self.front.keys, key)
                .map_err(|e| LazyRefusal::Head { item: self.refused_shown(key), why: format!("head_row (lazy/fill.rs) of a fn item: {e}").into_boxed_str() })?;
            self.make_want(want, key, "head_row (a fn item with no body checked)")?;
        }
        self.located_callee_row(key)
    }

    /// The seam's `done`: row `i`'s body is dropped (its head facts stay).
    pub(super) fn done_row(&mut self, i: usize) {
        let Some(row) = self.rows.cols.lives_mut().get_mut(i) else { return };
        let Some(slot) = *row else { return };
        let Ok(at) = usize::try_from(slot) else { return };
        let Some(body) = self.live.as_mut_slice().get_mut(at) else { return };
        if body.take().is_none() {
            return;
        }
        *row = None;
        with alloc = self.alloc { self.free_live.push(slot); }
        self.counts.live = self.counts.live.saturating_sub(1);
    }

    /// How fn `key`'s body is lowered and its head made.
    /// A key the key map does not know yet is first found and filed from the records
    /// (lazy/locate.rs: an item row, a member of a container whose head is not made, an item
    /// declared in a body); the container's head is then the want, made on demand.
    fn target_of(&mut self, key: ItemKey) -> Result<(LowerTarget, Want), LazyRefusal> {
        self.locate(key)?;
        self.located_target(key)
    }

    fn located_target(&self, key: ItemKey) -> Result<(LowerTarget, Want), LazyRefusal> {
        if let Some(lib) = self.front.keys.library_in(self.front.names, key) {
            // A free body owner's head is its own key's want (a fn's, constant's or static's
            // signature, an item declared in a body by the kind its lowering filed: fill.rs
            // `want_of_key`, the one rule), never `Store::need`'s, which asks a type's or
            // trait's head and refuses a fn's key by name.
            let want = crate::front2::fill::want_of_key(self.front.names, &self.front.keys, key)
                .map_err(|e| LazyRefusal::Head { item: self.refused_shown(key), why: format!("{e}").into_boxed_str() })?;
            return Ok((LowerTarget::Free(lib), want));
        }
        match self.front.keys.origin(key) {
            // A fn or an associated constant with a body (a body owner, reach/initializers.rs:
            // its closures are built at its row): its head by THE CHECK'S OWN RULE, heads/
            // member_fn.rs `member_head_want` (what body.rs asks for a member it names): an
            // impl's fn its own `MemberFn` (the impl's head first), an impl's constant the
            // impl's head, a trait's fn or constant its trait's members. Never `Store::need`
            // of the container, which asks an impl for a type's or trait's head (`Want::Head`)
            // and is refused "is an impl" (heads.rs `step`'s last arm).
            Some(Origin::Member { container, kind: kind @ (MemberKind::Fn | MemberKind::Const), .. }) => {
                let (container, kind) = (*container, *kind);
                let Some(want) = crate::front2::heads::member_head_want(self.front.names, &self.front.keys, key) else {
                    return Err(LazyRefusal::NotFound {
                        key,
                        krate: self.refused_shown(key),
                        searched: format!("a {kind:?} member of {:032x}, which is filed with no library key or is no trait or impl (heads/member_fn.rs `member_head_want`)", container.0).into_boxed_str(),
                    });
                };
                Ok((LowerTarget::Member(key), want))
            }
            Some(Origin::Member { kind, .. }) => Err(LazyRefusal::NotFound { key, krate: self.refused_shown(key), searched: format!("it is a member of kind {kind:?}, not a fn with a body").into_boxed_str() }),
            Some(Origin::Item(_)) | None => Err(LazyRefusal::NotFound { key, krate: self.refused_shown(key), searched: Box::from("the key map filed it with no library key") }),
        }
    }

    /// `want` made, each constant its head names evaluated as met (at most `MOST_ADT_LENS`),
    /// sharing `BZFZ` frozen heads and `const_bits` via [`super::shared::SharedLazyFront`] when
    /// attached so sibling workers and subsequent worker epochs never re-lower the same head.
    /// `asker` names the step of this file that asked (rule 19): a refusal says who asked which
    /// want for which item.
    pub(super) fn make_want(&mut self, want: Want, item: ItemKey, asker: &'static str) -> Result<(), LazyRefusal> {
        const MOST_ADT_LENS: u32 = 1024;
        if self.store.made(want) {
            return Ok(());
        }
        // An impl method's container is a separate cell. A trait's head and
        // members share ONE cell. Claim it once and let Store::step request
        // its head on a cold lowering, keeping the claim through publication.
        let mut local_impl = None;
        if let Want::MemberFn(container, _) = want {
            // A local check can have made the impl without publishing it.
            if self.store.made(Want::Impl(container)) {
                local_impl = Some(container);
            } else {
                self.make_want(Want::Impl(container), checker_of(container), asker)?;
            }
            if let Some(trait_) = self.store.impls.get(&checker_of(container)).and_then(|imp| imp.trait_)
            {
                if let Some(lib) = self.front.keys.library_in(self.front.names, trait_) {
                    self.make_want(Want::Members(lib), trait_, asker)?;
                }
            }
            if self.store.made(want) {
                return Ok(());
            }
        }
        let shared_failed = |program: &Self, action: &str, need: Want, error: SeedError| LazyRefusal::Head {
            item: program.refused_shown(item),
            why: format!("{asker} (lazy/fill.rs) asked {want:?}: {action} {need:?}: {error}").into_boxed_str(),
        };
        let shared = self.shared();
        let mut _head_guard = None;
        if let Some(ref shared) = shared {
            let alloc = self.store.tys.alloc();
            let mut cache_guard = self.shared_import_cache.borrow_mut();
            let import_cache = cache_guard.get_or_insert_with(|| {
                crate::front2::tables::head::FrozenImportCache::with_shared_verified(alloc, self.verified_bridge)
            });
            // Parent wants above are already satisfied. Claim directly: a
            // separate probe would wait and read the backing store twice.
            if !crate::front2::tables::seeds::of_the_body(&self.store, want) {
                if let Ok(cell) = crate::front2::tables::head::cell_of(self.front.names, want) {
                    let key = crate::front2::tables::head::want_bytes(cell);
                    match shared.claim_head_guard_for(cell, &key) {
                        super::shared::HeadGuardOutcome::Hit(hit) => {
                            super::file_shared_cell(self.front.names, cell, &hit, &self.store, &self.front.keys, import_cache, alloc)
                                .map_err(|error| shared_failed(self, "importing", cell, error))?;
                            if self.store.made(want) {
                                return Ok(());
                            }
                        }
                        super::shared::HeadGuardOutcome::Claimed(guard) => {
                            _head_guard = Some(guard);
                        }
                        super::shared::HeadGuardOutcome::TimedOut => {}
                    }
                }
            }
        }
        let mut lens = 0u32;
        loop {
            let names = self.front.names;
            let ensured = if let Some(ref shared) = shared {
                let cache = self.shared_import_cache.borrow();
                let cache = cache.as_ref().ok_or_else(|| LazyRefusal::Head {
                    item: self.refused_shown(item),
                    why: format!("{asker} asked {want:?}: shared head lookup lost its import cache").into_boxed_str(),
                })?;
                let alloc = self.store.tys.alloc();
                let mut failed = None;
                let result = self.store.ensure_seeded(names, &mut self.front.keys, want, &mut |_| {}, &mut |store, keys, need| {
                    use crate::front2::heads::{SeedFailed, Seeded};
                    // A parked head may ask for just its supertraits even
                    // though made(Head) is true. Leave that phase to step.
                    // Never wait on another claim while holding this one.
                    if store.made(need) || need.key() == want.key() {
                        return Ok(Seeded::Lower);
                    }
                    match super::try_import_need_from_shared(names, shared, store, keys, need, cache, alloc) {
                        Ok(true) => Ok(Seeded::Filed),
                        Ok(false) => Ok(Seeded::Lower),
                        Err(error) => {
                            failed = Some((need, error));
                            Err(SeedFailed)
                        }
                    }
                });
                if let Some((need, error)) = failed {
                    return Err(shared_failed(self, "importing", need, error));
                }
                result
            } else {
                self.store.ensure(names, &mut self.front.keys, want)
            };
            match ensured {
                Err(e) => {
                    let Some(c) = e.need_const().filter(|_| lens < MOST_ADT_LENS) else {
                        let shown = crate::front2::item_shown::head_error_shown(names, &e);
                        let mut why = blaze_own::String::new_in(self.alloc);
                        let _ = core::fmt::write(&mut why, format_args!("{asker} (lazy/fill.rs) asked {want:?}: {shown}"));
                        return Err(LazyRefusal::Head { item: self.refused_shown(item), why: why.as_str().into() });
                    };
                    lens += 1;
                    let cacheable = self.store.maps.const_proofs.is_none()
                        && !self.store.maps.qpaths.borrow().is_leaf(c)
                        && !self.store.maps.inherents.borrow().has(c);
                    if let Some((bits, ty)) = shared.as_ref().filter(|_| cacheable).and_then(|shared| shared.get_const_bit(c)) {
                        self.store.maps.file_bits_with_ty(c, bits, ty);
                        continue;
                    }
                    let mut r = self.records(true);
                    if let Err(e) = crate::front2::check::eval_len(&mut r, c) {
                        let mut why = blaze_own::String::new_in(self.alloc);
                        let _ = core::fmt::write(&mut why, format_args!("{asker} asked {want:?}: the constant {c:x} its head names: {e:?}"));
                        return Err(LazyRefusal::Head { item: self.refused_shown(item), why: why.as_str().into() });
                    }
                    if let Some(shared) = shared.as_ref().filter(|_| cacheable)
                    {
                        if let Some(&bits) = self.store.maps.const_bits.get(&c) {
                            let ty = self.store.maps.const_tys.get(&c).copied();
                            shared.put_const_bit(c, bits, ty);
                        }
                    }
                }
                Ok(()) => {
                    if let Some(ref shared) = shared {
                        let alloc = self.store.tys.alloc();
                        if let Some(container) = local_impl {
                            let parent = Want::Impl(container);
                            super::publish_cell_to_shared(names, shared, &mut self.store, &self.front.keys, parent, alloc)
                                .map_err(|error| shared_failed(self, "publishing", parent, error))?;
                        }
                        super::publish_cell_to_shared(names, shared, &mut self.store, &self.front.keys, want, alloc)
                            .map_err(|error| shared_failed(self, "publishing", want, error))?;
                    }
                    return Ok(());
                }
            }
        }
    }

    /// The row of `callee`, a fn a checked body calls: filed and its head made first (the
    /// container's head for a member: an impl's lands in `store.impls`), so whether it is a
    /// trait's fn called as declared is read from what is made, not from what a check of the
    /// caller happened to make before. A ctor's head is its ADT's (`adt_rows`, run before).
    fn callee_row(&mut self, callee: ItemKey) -> Result<usize, LazyRefusal> {
        if let Some(i) = self.rows.index_of(callee) {
            return Ok(i);
        }
        self.locate(callee)?;
        self.located_callee_row(callee)
    }

    /// Both entry points have already ruled out a cached row and located the key.
    fn located_callee_row(&mut self, callee: ItemKey) -> Result<usize, LazyRefusal> {
        if !self.store.fns.contains_key(&callee) && !self.store.ctors.contains_key(&callee) {
            let (_, want) = self.located_target(callee)?;
            self.make_want(want, callee, "callee_row")?;
        }
        let of_trait = matches!(self.front.keys.origin(callee), Some(Origin::Member { container, kind: MemberKind::Fn, .. }) if !self.store.impls.contains_key(container));
        self.make_located_row(callee, of_trait)
    }

    /// Returns `true` iff `key` has a verified non-body-local origin in `self.front.keys`, so its
    /// immutable `FnRow` head facts may be shared across parallel workers via `SharedLazyFront`.
    fn is_non_local_fn_key(&self, key: ItemKey) -> bool {
        match self.front.keys.origin(key) {
            Some(Origin::Item(lib)) => !lib.is_inner(),
            Some(Origin::Member { container, .. }) => self
                .front
                .keys
                .library_in(self.front.names, *container)
                .is_some_and(|lib| !lib.is_inner()),
            None => false,
        }
    }

    /// A trait impl's method inherits `#[track_caller]` from its trait's declaration
    /// (`seam_rules.rs` `track_caller`), so ensure the trait's members are filed whenever a
    /// trait-impl method is tabled (caller or callee), including on cold cached-`Typed` runs.
    fn ensure_impl_trait_members(&mut self, key: ItemKey) -> Result<(), LazyRefusal> {
        let trait_members = match self.front.keys.origin(key) {
            Some(Origin::Member { container, kind: MemberKind::Fn, .. }) => self
                .store
                .impls
                .get(container)
                .and_then(|imp| imp.trait_)
                .and_then(|trait_| {
                    let lib = self.front.keys.library_in(self.front.names, trait_)?;
                    (self.front.names.kind_of_item(lib) == Some(blaze_surface::ItemKind::Trait)).then_some((trait_, lib))
                }),
            Some(Origin::Item(_)) | None
            | Some(Origin::Member { kind: MemberKind::Const | MemberKind::Type | MemberKind::Ctor | MemberKind::Anon, .. }) => None,
        };
        if let Some((trait_, trait_lib)) = trait_members.filter(|&(_, lib)| !self.store.made(Want::Members(lib))) {
            self.make_want(Want::Members(trait_lib), trait_, "row (trait members for impl method)")?;
        }
        Ok(())
    }

    /// Fn `key`'s row, made once: its head facts as `program/tabled.rs` `row` reads them, with
    /// no body (a body is `check_one`'s). Returns its index. A key the map does not know yet
    /// is filed first (lazy/locate.rs), as `target_of` files it: its row path is read from
    /// the key map.
    fn row(&mut self, key: ItemKey, of_trait: bool) -> Result<usize, LazyRefusal> {
        if let Some(i) = self.rows.index_of(key) {
            return Ok(i);
        }
        self.locate(key)?;
        self.make_located_row(key, of_trait)
    }

    fn make_located_row(&mut self, key: ItemKey, of_trait: bool) -> Result<usize, LazyRefusal> {
        let shared = self.shared();
        let cacheable_row = self.is_non_local_fn_key(key) && self.export_override_crates.is_empty();
        if let Some(facts) = shared.as_ref().filter(|_| cacheable_row)
            .and_then(|shared| shared.get_fn_row_facts(key, of_trait))
            .filter(|facts| facts.kind != FnKind::Foreign) {
            if facts.kind == FnKind::Ctor {
                if self.store.ctors.contains_key(&key) {
                    let build = BuildAbi { abi: facts.abi, nounwind: facts.nounwind };
                    return self.push(
                        key,
                        facts.kind,
                        build,
                        facts.track_caller,
                        facts.fn_attrs,
                        facts.at,
                        facts.path.as_str(),
                        facts.symbol.as_str(),
                        facts.export.as_ref().map(|e| e.as_str()),
                        facts.intrinsic,
                    );
                }
            } else {
                if !self.store.fns.contains_key(&key) {
                    let (_, want) = self.located_target(key)?;
                    self.make_want(want, key, "row")?;
                }
                self.ensure_impl_trait_members(key)?;
                if self.store.fns.contains_key(&key) {
                    let build = BuildAbi { abi: facts.abi, nounwind: facts.nounwind };
                    return self.push(
                        key,
                        facts.kind,
                        build,
                        facts.track_caller,
                        facts.fn_attrs,
                        facts.at,
                        facts.path.as_str(),
                        facts.symbol.as_str(),
                        facts.export.as_ref().map(|e| e.as_str()),
                        facts.intrinsic,
                    );
                }
            }
        }
        let row_path = crate::front2::row_path::RowPath::of(self.front.names, &self.front.keys, &self.store, key)
            .map_err(|no| LazyRefusal::Row { function: no.item.boxed(), refusal: Box::new(Front2Refusal::NoRowPath(no)) })?;
        // `path` is for messages; the item's identifier, data, is `row_path.ident()` (rule 30).
        let path = String::from(row_path.text());
        let refuse = |refusal: Front2Refusal| LazyRefusal::Row { function: Box::from(path.as_str()), refusal: Box::new(refusal) };
        // A ctor is the language's: tabled as one; the build makes its value.
        if self.store.ctors.contains_key(&key) {
            // Placed by the one rule (head_abi.rs `placed_ctor`): no `extern` block is asked.
            let at = crate::front2::program::head_abi::placed_ctor(self.front.names, self.front.keys.library_in(self.front.names, key));
            // A ctor is a safe Rust fn (head_abi.rs `head_abi`, the one home): unwinding, never
            // nounwind, never tracked.
            let ctor = head_abi(self.front.names, &self.store, key, || Box::from(path.as_str())).map_err(&refuse)?;
            if let Some(shared) = shared.as_ref().filter(|_| cacheable_row) {
                let _ = shared.put_fn_row_facts(
                    key,
                    of_trait,
                    FnKind::Ctor,
                    ctor.abi,
                    ctor.nounwind,
                    false,
                    blaze_lir::func::FnAttrs::default(),
                    at,
                    &path,
                    "",
                    None,
                    None,
                );
            }
            return self.push(key, FnKind::Ctor, ctor, false, blaze_lir::func::FnAttrs::default(), at, &path, "", None, None);
        }
        if !self.store.fns.contains_key(&key) {
            let (_, want) = self.located_target(key)?;
            self.make_want(want, key, "row")?;
        }
        self.ensure_impl_trait_members(key)?;
        let Some(head) = self.store.fns.get(&key) else {
            if let Some(why) = self.store.fn_gaps.get(&key) {
                let mut text = blaze_own::String::new_in(self.alloc);
                let _ = core::fmt::write(&mut text, format_args!("row (lazy/fill.rs): {why:?}"));
                return Err(LazyRefusal::Head { item: self.refused_shown(key), why: text.as_str().into() });
            }
            return Err(refuse(Front2Refusal::NoHead { function: Box::from(path.as_str()) }));
        };
        let (lib, text, in_container, has_body) = (head.lib, head.text, head.container.is_some(), head.has_body);
        let values_at = crate::front2::links::values_key(self.front.names, &self.store, lib);
        let symbols = symbols_of(self.front.names, lib, values_at, text, &path, self.alloc).map_err(&refuse)?;
        if symbols.extern_weak {
            return Err(refuse(Front2Refusal::Attrs {
                function: path.as_str().into(),
                why: "`#[linkage = \"extern_weak\"]` is only supported on foreign statics".into(),
            }));
        }
        let (at, foreign) = self.placed_of(key, lib, &path)?;
        let local = |why: crate::front2::panic_entry::Refused| Front2Refusal::Attrs { function: Box::from(path.as_str()), why: why.form().into() };
        let foreign = foreign.or_else(|| crate::front2::panic_entry::local_abi(&self.store, key));
        if let Some(llvm) = seam_rules::llvm_row(foreign, symbols.link_name.as_deref(), &path).map_err(&refuse)? {
            if let Some(shared) = shared.as_ref().filter(|_| cacheable_row) {
                let _ = shared.put_fn_row_facts(
                    key,
                    of_trait,
                    llvm.kind,
                    llvm.build.abi,
                    llvm.build.nounwind,
                    llvm.track_caller,
                    symbols.fn_attrs,
                    at,
                    &path,
                    llvm.symbol,
                    symbols.export.as_deref(),
                    Some(llvm.intrinsic),
                );
            }
            return self.push(key, llvm.kind, llvm.build, llvm.track_caller, symbols.fn_attrs, at, &path, llvm.symbol, symbols.export.as_deref(), Some(llvm.intrinsic));
        }
        let declared_name = crate::front2::panic_entry::local_name(&self.store, key).map_err(local).map_err(&refuse)?;
        let alloc = self.store.tys.alloc();
        let panic_entry = crate::front2::panic_entry::declares(self.front.names, &self.store, key, alloc).map_err(local).map_err(&refuse)?;
        let alloc_shim = crate::front2::alloc_shim::declares(self.front.names, &self.store, key, alloc)
            .map_err(|why| refuse(Front2Refusal::Attrs { function: Box::from(path.as_str()), why: why.detail() }))?;
        let export_def = if !panic_entry && alloc_shim.is_none() && foreign.is_some() && !in_container {
            self.bind_export(None, key).map_err(&refuse)?
        } else {
            None
        };
        let bound = seam_rules::bound_decl_row(self.front.names, &self.store, key, panic_entry, alloc_shim, export_def.is_some(), &path).map_err(&refuse)?;
        // A call of an allocator declaration is made with the ABI of the fn it runs (front_end.rs
        // `fn_abi`), which the builder asks at the call, before that fn is called: its head is
        // made here, with the declaration's row (no check of the caller made it: the caller
        // names the declaration alone).
        if let Some(default) = alloc_shim.and_then(|_| {
            crate::front2::alloc_shim::bound(self.front.names, &self.front.index, &self.store, key, alloc)
        }).filter(|default| !self.store.fns.contains_key(default)) {
            let (_, want) = self.target_of(default)?;
            self.make_want(want, default, "row (an allocator declaration's bound fn)")?;
        }
        if let Some(def) = export_def.filter(|def| !self.store.fns.contains_key(def)) {
            let (_, want) = self.target_of(def)?;
            self.make_want(want, def, "row (an extern declaration's exported Rust fn)")?;
        }
        let imported;
        let (kind, symbol) = if let Some(bound) = bound {
            bound
        } else if foreign.is_some() && !in_container {
            let name = symbols.link_name.as_deref().or(declared_name).unwrap_or(row_path.ident());
            imported = super::super::foreign_symbol(self.front.names, &self.store, key, lib, name).map_err(&refuse)?;
            (FnKind::Foreign, imported.as_ref())
        } else {
            let kind = seam_rules::rust_row_kind(of_trait, has_body || symbols.intrinsic, &path).map_err(&refuse)?;
            (kind, "")
        };
        // A `#[rustc_intrinsic]` fn is built by the ONE rule (front2/intrinsic_rule.rs): the
        // table's row when the table names it; else, when its declaration has a fallback body
        // (and is not `#[rustc_intrinsic_must_be_overridden]`), from that body like any fn: no
        // table entry, the row `Free`, and `check_one` makes the body on its first call (core's
        // `integer_min`, `if a < b { a } else { b }`); else refused, naming which and where.
        let intrinsic = if symbols.intrinsic {
            use crate::front2::intrinsic_rule::{Built, built, declared_at};
            match built(row_path.ident(), symbols.intrinsic_declared) {
                Ok(Built::Table(which)) => Some(Intrinsic::Table(which)),
                Ok(Built::FallbackBody) => None,
                Err(unbuilt) => {
                    let at = declared_at(self.front.names, lib);
                    return Err(refuse(Front2Refusal::Intrinsic { function: Box::from(path.as_str()), unbuilt, at }));
                }
            }
        } else if alloc_shim == Some(crate::front2::alloc_shim::Shim::Marker) {
            match blaze_build::intrinsics::Which::named(crate::front2::alloc_shim::Shim::Marker.declared()) {
                Ok(which) => Some(Intrinsic::Table(which)),
                Err(_) => {
                    let at = crate::front2::intrinsic_rule::declared_at(self.front.names, lib);
                    return Err(refuse(Front2Refusal::Intrinsic { function: Box::from(path.as_str()), unbuilt: crate::front2::intrinsic_rule::Unbuilt::NoBody, at }));
                }
            }
        } else {
            None
        };
        // The ABI and its unwind category, from the ONE home of the rule (program/head_abi.rs
        // `head_abi`, which tabled.rs `row` calls too): a fn's own head ("C" nounwind,
        // "C-unwind" not), or a foreign fn's block. An ABI with no reading is refused by name.
        let own = head_abi(self.front.names, &self.store, key, || Box::from(path.as_str())).map_err(&refuse)?;
        // `#[rustc_nounwind]` makes any fn nounwind (core/src/panicking.rs:88-92), as tabled.rs.
        let build = BuildAbi { abi: own.abi, nounwind: own.nounwind || symbols.nounwind };
        if let Some(shared) = shared.as_ref().filter(|_| {
            cacheable_row && foreign.is_none() && !panic_entry && alloc_shim.is_none() && export_def.is_none()
        }) {
            let _ = shared.put_fn_row_facts(
                key,
                of_trait,
                kind,
                build.abi,
                build.nounwind,
                symbols.track_caller,
                symbols.fn_attrs,
                at,
                &path,
                symbol,
                symbols.export.as_deref(),
                intrinsic,
            );
        }
        self.push(key, kind, build, symbols.track_caller, symbols.fn_attrs, at, &path, symbol, symbols.export.as_deref(), intrinsic)
    }

    fn push(&mut self, key: ItemKey, kind: FnKind, build: BuildAbi, track_caller: bool, fn_attrs: blaze_lir::func::FnAttrs, at: At, path: &str, symbol: &str, export: Option<&str>, intrinsic: Option<Intrinsic>) -> Result<usize, LazyRefusal> {
        let i = self.rows.len();
        let idx = self.rows.next_index(path)?;
        // Check the entire row before appending any bytes. All boundaries are
        // ends of whole strings and remain valid as later rows append text.
        let too_long = || LazyRefusal::Head { item: path.into(), why: "function row text exceeds u32 offsets".into() };
        let mut end = u32::try_from(self.rows.text.len()).map_err(|_| too_long())?;
        let mut span = |s: &str| -> Result<Span, LazyRefusal> {
            let at = end;
            end = at.checked_add(u32::try_from(s.len()).map_err(|_| too_long())?).ok_or_else(too_long)?;
            Ok(Span { at, end })
        };
        let path_span = span(path)?;
        let symbol_span = span(symbol)?;
        let export_span = export.map(span).transpose()?;
        with alloc = self.rows.text.get().1 {
            self.rows.text.push_str(path);
            self.rows.text.push_str(symbol);
            if let Some(name) = export {
                self.rows.text.push_str(name);
            }
        }
        self.rows.cols.push(FnRow {
            key,
            kind,
            abi: build.abi,
            flags: Rows::flags_of(build.nounwind, track_caller, false),
            fn_attrs,
            at,
            path: path_span,
            symbol: symbol_span,
            export: export_span,
            intrinsic,
            live: None,
        });
        with alloc = self.rows.by_key.get().1 { self.rows.by_key.insert(key, idx); }
        self.counts.rows += 1;
        Ok(i)
    }

    /// `placed` over this program's names source; an unanswered `extern_abi` is refused by
    /// name (never taken for "not foreign").
    fn placed_of(&self, key: ItemKey, lib: LibKey, item: &str) -> Result<(At, Option<&'n str>), LazyRefusal> {
        crate::front2::program::head_abi::placed_fn(self.front.names, &self.store, key, lib).map_err(|_| LazyRefusal::Unanswered { question: "extern_abi", item: Box::from(item) })
    }

    /// [`LazyRefusal::Check`] of `function`'s `error`, its words by path (check.rs
    /// `check_fail_shown`) made here, where the names are at hand.
    fn check_failed(&self, function: &str, error: CheckFail) -> LazyRefusal {
        let shown = crate::front2::check::check_fail_shown(self.front.names, &self.front.keys, &self.store, &error);
        LazyRefusal::Check { function: Box::from(function), error, shown }
    }

    /// A check of `function`'s body that did not finish clean, as refused: a gap naming an item
    /// declared in a body as [`LazyRefusal::LocalNotBuilt`] (where it is written, as a user
    /// reads it), anything else as [`LazyRefusal::Check`].
    fn check_refusal(&self, function: &str, error: CheckFail) -> LazyRefusal {
        use crate::front2::world_items::Gap;
        let local = if let CheckFail::Gap { gaps, .. } = &error {
            gaps.iter().find_map(|g| {
                if let Gap::Local(l) = g {
                    Some((*l, gaps.len().saturating_sub(1)))
                } else {
                    None
                }
            })
        } else {
            None
        };
        // What the gap names: a local item (its head: the body it is declared in, and its head
        // as written), or a row of a body named by the body's key (a `use`: the body whose
        // rows hold it, and its text as written, read below from its file).
        let Some((gap, others)) = local else {
            // A diagnostic: its words and its `file:line` (rule 19: the checker's range is
            // relative to the body's own item, rule 71; a body of an item declared in a body is
            // placed through the items around it, as a gap is below).
            if let CheckFail::Diags { owner, diags, .. } = &error {
                if let Some((code, range, about)) = diags.first() {
                    if let Some((at, _)) = self.file_line(*owner, range.start, range.end.saturating_sub(range.start)) {
                        return LazyRefusal::Diagnostic {
                            function: Box::from(function), code: code.code(), about: about.clone(),
                            at: at.into_boxed_str(), others: diags.len().saturating_sub(1),
                        };
                    }
                }
            }
            return self.check_failed(function, error);
        };
        let head = self.store.locals.head(crate::front2::keys::checker_of(gap.item)).copied();
        let (enclosing_key, head_words, row) = match (head, self.store.locals.row_of_gap(&gap)) {
            (Some(h), _) => {
                // The head as written: its first line that is no attribute or comment, to its `{`.
                let first = h.text.lines().map(|line| line.trim()).find(|l| !l.is_empty() && !l.starts_with('#') && !l.starts_with("//")).unwrap_or("");
                (h.enclosing, Some(first.split('{').next().unwrap_or("").trim()), None)
            }
            (None, Some((body, row))) => (body, None, Some(row)),
            (None, None) => return self.check_failed(function, error),
        };
        let found = self.file_line(enclosing_key, gap.range.start, gap.range.end.saturating_sub(gap.range.start));
        let (at, written) = match found {
            Some((at, written)) => (at, written),
            None => (format!("at {}..{} of its enclosing item, which is in no file the source answers", gap.range.start, gap.range.end), None),
        };
        // The words a user reads: the head's first line; a row's text in its file, its runs of
        // white space one space each (its attributes with it: a `#[cfg(..)]` shows which target
        // it is for); a row in no file: its path (`use a::b` names what it binds).
        let mut words = String::new();
        match (head_words, written, row) {
            (Some(w), _, _) => words.push_str(w),
            (None, Some(t), _) => {
                for (i, w) in t.split_whitespace().enumerate() {
                    if i > 0 {
                        words.push(' ');
                    }
                    words.push_str(w);
                }
            }
            (None, None, Some(r)) => {
                words.push_str(if r.abs { "use ::" } else { "use " });
                for (i, s) in r.path.iter().enumerate() {
                    if i > 0 {
                        words.push_str("::");
                    }
                    words.push_str(s);
                }
            }
            (None, None, None) => {}
        }
        let words = words.into_boxed_str();
        // A module's item by its whole path (item_shown.rs); one declared in a body has none,
        // so by the names it is written under (`g::h`).
        let enclosing = match self.store.locals.head(enclosing_key) {
            Some(_) => format!("`{}`", self.shown(enclosing_key)).into_boxed_str(),
            None => self.refused_shown(enclosing_key),
        };
        LazyRefusal::LocalNotBuilt { function: Box::from(function), enclosing, form: gap.form, head: words, at: at.into_boxed_str(), others }
    }

    /// `file:line` of byte `start` of the item `outer`'s text (a range relative to its item,
    /// rule 71), and the file's `len` bytes there: an item declared in a body is at its own
    /// range in ITS enclosing one, out to a module's item, whose file the source names. Each
    /// step out leaves one local item: at most as many steps as there are. `None`: an item in
    /// no file the source answers (an expansion's text keeps only its outermost call's file).
    fn file_line(&self, outer: ItemKey, start: u32, len: u32) -> Option<(String, Option<&'n str>)> {
        let names = self.front.names;
        let keys = &self.front.keys;
        let (mut outer, mut start) = (outer, start);
        for _ in 0..=self.store.locals.kept() {
            let Some(up) = self.store.locals.head(outer) else { break };
            start = start.checked_add(up.range.start)?;
            outer = up.enclosing;
        }
        let lib = keys.library_in(names, outer)?;
        let place = names.place_of(lib)?;
        let blaze_scope::resolve::At::File(i) = place.at else { return None };
        let shown = names.file_shown(place.krate, i)?;
        let (line, _) = {
            let mut cache = self.site_cache.borrow_mut();
            super::seam_rules::source_position(names, keys, &self.store, outer, start, Some(&mut cache)).ok()?
        };
        // The text written at the range, when the range is the file's own (an expansion's row
        // is at its outermost call: the call's text).
        let written = names.item_start(lib).and_then(|(_, item_start)| {
            let from = usize::try_from(item_start.checked_add(start)?).ok()?;
            let to = from.checked_add(usize::try_from(len).ok()?)?;
            names.file_text(place.krate, i)?.get(from..to)
        });
        Some((format!("{shown}:{line}"), written))
    }

    /// A fn's name for messages (front2 row_path.rs `shown_name`, the one printer): its row
    /// path, else its `ItemShown`. A row's path is `row`'s `RowPath`, never this text.
    pub(super) fn shown(&self, k: ItemKey) -> String {
        crate::front2::row_path::shown_name(self.front.names, &self.front.keys, &self.store, k)
    }

    /// `k` for a refusal (rule 19): its whole path and its key (front2 item_shown.rs
    /// `ItemShown`); [`Self::shown`] stays the bare name a row's path is made from.
    pub(super) fn refused_shown(&self, k: ItemKey) -> Box<str> {
        self.item_shown(k).boxed()
    }

    /// `k` for a person (front2 item_shown.rs `ItemShown`, the one printer): its path (a
    /// body-local item's through the item whose body declares it, `ItemShown::of_in`), or
    /// for a path-less item where it is written, and its key.
    pub fn item_shown(&self, k: ItemKey) -> crate::front2::item_shown::ItemShown {
        crate::front2::item_shown::ItemShown::of_in(self.front.names, &self.front.keys, &self.store, k)
    }

    /// Byte `site` of item `item`'s text (item-relative, as a code record's trap row holds it,
    /// rule 71) for a person: its file as the program observes it (`file!()`), and its line and
    /// column today (seam_rules.rs, THE POSITION RULE). `None`: the item's text is in no file
    /// (a macro's expansion) or the names do not place it.
    pub fn site_shown(&self, item: ItemKey, site: u32) -> Option<(&'n str, u32, u32)> {
        let mut cache = self.site_cache.borrow_mut();
        let file = super::seam_rules::item_file(self.front.names, &self.front.keys, &self.store, item, Some(&mut cache))?;
        let (line, column) = super::seam_rules::source_position(self.front.names, &self.front.keys, &self.store, item, site, Some(&mut cache)).ok()?;
        Some((file, line, column))
    }

    /// Close the body's missing ADTs over newly appended head types. Later calls
    /// need only the store suffix since the body types are immutable.
    fn adt_rows(&mut self, mut missing: Vec<ItemKey, Alloc<'n>>) -> Result<(), LazyRefusal> {
        for round in 0.. {
            {
                let store_view = self.store.tys.view();
                let total = store_view.len();
                let start = self.adt_scanned_tys.min(total);
                if start < total {
                    for n in store_view.nodes().skip(start) {
                        if let tc::PNode::Adt(k, _) = n {
                            if !self.store.adts.contains_key(k) {
                                missing.push(*k);
                            }
                        }
                    }
                }
                self.adt_scanned_tys = total;
            }
            missing.sort_unstable();
            missing.dedup();
            let Some(&first) = missing.first() else { break };
            if round == super::super::super::reach::MOST_FNS {
                return Err(LazyRefusal::Adt { adt: self.refused_shown(first), why: Box::from("rows still missing after the most rounds") });
            }
            for &k in missing.as_slice() {
                if self.store.adts.contains_key(&k) {
                    continue;
                }
                // `library_in`: over records the keys map files no item (keys.rs).
                let Some(lib) = self.front.keys.library_in(self.front.names, k) else {
                    return Err(LazyRefusal::Adt { adt: self.refused_shown(k), why: Box::from("no library key") });
                };
                self.adt_row(lib, k)?;
            }
            missing.clear();
        }
        Ok(())
    }

    /// The ADT `k` (library item `lib`) made and filed under its key, or refused by name.
    fn adt_row(&mut self, lib: LibKey, k: ItemKey) -> Result<(), LazyRefusal> {
        self.make_want(Want::Adt(lib), k, "adt_row").map_err(|e| {
            if let LazyRefusal::Head { item, why } = e {
                LazyRefusal::Adt { adt: item, why }
            } else {
                e
            }
        })?;
        if !self.store.adts.contains_key(&k) {
            return Err(LazyRefusal::Adt { adt: self.refused_shown(k), why: Box::from("made, but no row filed under its key") });
        }
        Ok(())
    }

    /// For a body with an async block, the rows of the library's async items the build of ANY
    /// coroutine reads: the fns an `.await` calls (below), and the ADTs (front2/coroutines.rs `async_items`: `Poll`'s variants by
    /// name, `Pin`), as the whole program has them from its census: the body's own types need
    /// not name them (`add_slowly` names no `Poll`; the executor that matches on it may be
    /// checked later or never). A library without such an item files nothing here: the
    /// builder refuses the async block naming `Adts::async_items`. Rows their fields name are
    /// made by `adt_rows` after this.
    fn async_rows(&mut self) -> Result<(), LazyRefusal> {
        for name in ["Poll", "pin"] {
            let Some(lib) = self.front.index.lang(name) else { continue };
            let k = crate::front2::keys::checker_of(lib);
            if !self.store.adts.contains_key(&k) {
                self.adt_row(lib, k)?;
            }
        }
        // The trait fns an `.await` and a coroutine's entries call, which the body's callees do
        // not list (the builder makes those calls, blaze-build coroutine.rs, by the keys the
        // seam's `lang_named` gives): each one's head made, so the build reads its ABI from it
        // (`fn_abi`: no row, the head's). A head not filed under that key is refused by name.
        for name in ["into_future", "poll", "coroutine_resume"] {
            let Some(lib) = self.front.index.lang(name) else { continue };
            // The key the seam's `lang_named` and `lang_item` give (keys.rs `asked_key`): a
            // trait's fn is filed under its member key, not its library key's first bytes.
            let k = crate::front2::keys::asked_key(self.front.names, lib);
            if self.store.fns.contains_key(&k) {
                continue;
            }
            // The lang item's whole record by the one rule (by_origin.rs `item_want` of
            // `kind_of_lib`): a library-keyed member's is its OWNER's, a trait's members or an
            // impl's head (the ladder's `into_future` is the blanket impl's fn,
            // `<impl<F: Future> IntoFuture for F>::into_future`); a free fn's its own. Never
            // `Store::need` of the owner: that asks an impl for a type's head and was refused
            // "is an impl" (the async rung, d106 `a_run_from_typed_records_..`).
            let names = self.front.names;
            let want = crate::front2::by_origin::kind_of_lib(names, lib)
                .and_then(|kind| crate::front2::by_origin::item_want(names, kind))
                .map_err(|e| LazyRefusal::Head { item: self.refused_shown(k), why: format!("async_rows: the lang item `{name}`: {e}").into_boxed_str() })?;
            self.make_want(want, k, "async_rows (a lang fn's container)")?;
            // An impl's fn: its own signature, now that its impl's head filed it (heads/
            // member_fn.rs `member_fn_want`, the check's rule). No head filed under `k` after
            // this is refused where it is needed, by name (the build's `NoAbi`).
            if !self.store.fns.contains_key(&k) {
                if let Some(own) = crate::front2::heads::member_fn_want(names, &self.front.keys, k) {
                    self.make_want(own, k, "async_rows (a lang fn of an impl)")?;
                }
            }
        }
        // Each one's row, as a callee's: the build resolves the call it makes by the fn's row
        // (`fn_index`), a trait's fn tabled as declared, as `check_one_key` tables a callee.
        for name in ["into_future", "poll", "coroutine_resume"] {
            let Some(lib) = self.front.index.lang(name) else { continue };
            let k = crate::front2::keys::asked_key(self.front.names, lib);
            if !self.store.fns.contains_key(&k) {
                continue;
            }
            let of_trait = matches!(self.front.keys.origin(k), Some(Origin::Member { container, kind: MemberKind::Fn, .. }) if !self.store.impls.contains_key(container));
            self.row(k, of_trait)?;
        }
        Ok(())
    }

    /// For a body that declares closures, ensures the `Fn`, `FnMut`, and `FnOnce` trait heads and
    /// their declared methods are filed so direct closure calls (`d(x)`) answer `nounwind` and
    /// `track_caller` identically whether the body was checked here or read from its typed record.
    fn closure_rows(&mut self, checked: &Checked<'static>) -> Result<(), LazyRefusal> {
        if checked.closures.is_empty() {
            return Ok(());
        }
        for name in ["fn", "fn_mut", "fn_once"] {
            let Some(lib) = self.front.index.lang(name) else { continue };
            let want = Want::Members(lib);
            if !self.store.made(want) {
                self.make_want(want, checker_of(lib), "closure_rows (Fn/FnMut/FnOnce trait members)")?;
            }
        }
        for &sig_from in checked.closures.column::<4>() {
            match sig_from {
                tc::SigFrom::Supertrait { trait_, output, .. } => {
                    for tr in core::iter::once(trait_).chain(output.map(|(t, _)| t)) {
                        if let Some(lib) = self.front.keys.library_in(self.front.names, tr) {
                            let want = Want::Members(lib);
                            if !self.store.made(want) {
                                self.make_want(want, checker_of(lib), "closure_rows (supertrait closure sig)")?;
                            }
                        }
                    }
                }
                tc::SigFrom::Clause { output_trait: Some(tr), .. } => {
                    if let Some(lib) = self.front.keys.library_in(self.front.names, tr) {
                        let want = Want::Members(lib);
                        if !self.store.made(want) {
                            self.make_want(want, checker_of(lib), "closure_rows (supertrait output clause)")?;
                        }
                    }
                }
                tc::SigFrom::Clause { output_trait: None, .. } | tc::SigFrom::Written
                | tc::SigFrom::Inferred | tc::SigFrom::Object | tc::SigFrom::FnPtr => {}
            }
        }
        Ok(())
    }

    /// Ensures the `Deref`, `DerefMut`, `Index`, and `IndexMut` lang-trait member heads and rows
    /// are filed upfront whenever `checked` / `made` performs overloaded deref adjustments or
    /// index expressions (which the builder calls via `Adts::deref_fn` / `Adts::index_fn` without
    /// them appearing in `checked.callees`), so cold cached-`Typed` runs always have their ABI.
    fn deref_and_index_rows(&mut self, need_index: bool, checked: &Checked<'static>) -> Result<(), LazyRefusal> {
        let mut need_deref = false;
        let mut need_deref_mut = false;
        for adj in checked.adjusts.column::<1>() {
            match adj {
                tc::AdjustKind::Deref { overloaded: Some(tc::Mutbl::Not) } => need_deref = true,
                tc::AdjustKind::Deref { overloaded: Some(tc::Mutbl::Mut) } => need_deref_mut = true,
                tc::AdjustKind::Deref { overloaded: None } | tc::AdjustKind::NeverToAny
                | tc::AdjustKind::Borrow { .. } | tc::AdjustKind::ReifyFnPointer
                | tc::AdjustKind::ClosureFnPointer | tc::AdjustKind::UnsafeFnPointer
                | tc::AdjustKind::MutToConstPointer | tc::AdjustKind::Unsize
                | tc::AdjustKind::UnionInject { .. } | tc::AdjustKind::UnionWiden
                | tc::AdjustKind::RecordProject | tc::AdjustKind::UniformityWiden => {}
            }
        }
        let need_index_mut = !checked.index_mut.is_empty();
        for (needed, lang_name, method_name) in [
            (need_deref, "deref", "deref"),
            (need_deref_mut, "deref_mut", "deref_mut"),
            (need_index, "index", "index"),
            (need_index_mut, "index_mut", "index_mut"),
        ] {
            if !needed {
                continue;
            }
            let Some(lib) = self.front.index.lang(lang_name) else { continue };
            let want = Want::Members(lib);
            if !self.store.made(want) {
                self.make_want(want, checker_of(lib), "deref_and_index_rows (Deref/Index trait members)")?;
            }
            if let Some(k) = self.front.keys.filed_member(checker_of(lib), MemberKind::Fn, method_name)
                .filter(|k| self.store.fns.contains_key(k)) {
                self.row(k, true)?;
            }
        }
        Ok(())
    }

    /// For each formatting trait the body's `format_args!` placeholders ask, core's
    /// `rt::Argument` constructor the builder calls (which no checked body names: the checker
    /// records no callee for a placeholder), asked by fmt_template.rs `argument_new` (the one
    /// lookup both programs make, its answer kept in the impl index where the seam's
    /// `fmt_argument_new` reads it) and tabled as a callee. Not found is refused naming the
    /// constructor and the body (rule 19), as the eager walk files it failed.
    fn fmt_rows(&mut self, made: &crate::front2::body::Body<'_>, key: ItemKey, function: &str) -> Result<(), LazyRefusal> {
        for t in crate::front2::fmt_template::placeholder_traits(made) {
            let found = {
                let mut r = self.records(true);
                crate::front2::fmt_template::argument_new(&mut r, key, t)
            };
            let k = found.map_err(|why| LazyRefusal::FmtArgument { function: Box::from(function), why })?;
            self.row(k, false)?;
        }
        Ok(())
    }

    fn body_consts(&mut self, owner: ItemKey, mut to_locate: Vec<ItemKey, Alloc<'n>>) -> Result<(), LazyRefusal> {
        to_locate.retain(|&k| self.const_record(k).is_none());
        if to_locate.is_empty() {
            return Ok(());
        }
        to_locate.sort_unstable();
        to_locate.dedup();
        let shared = self.shared();
        let mut to_eval: Vec<ItemKey, Alloc<'n>> = Vec::new_in(self.alloc);
        for k in to_locate {
            if let Some(record) = shared.as_ref().and_then(|shared| shared.get_pure_const(k)) {
                self.locate_record_statics(&record)?;
                self.file_const(k, record);
                continue;
            }
            // A decoded record has not filed associated or body-local constant origins.
            self.prepare_local(k, &[owner]);
            self.locate(k)?;
            to_eval.push(k);
        }
        for k in to_eval {
            let result = eval_const(&mut self.records(true), k);
            let record = result.map_err(|why| LazyRefusal::Const { constant: self.refused_shown(k), why })?;
            if let Some(shared) = shared.as_ref().filter(|_| !self.record_has_foreign_static(&record)) {
                shared.put_pure_const(k, &record);
            }
            self.file_const(k, record);
        }
        Ok(())
    }

    fn file_const(&mut self, k: ItemKey, record: DataRecord<Global>) {
        if let Err(at) = self.const_values.binary_search_by_key(&k, |(x, _)| *x) {
            with alloc = self.alloc { self.const_values.insert_shift(at, (k, record)); }
        }
    }

    /// A standalone static read files only the root. Follow resident roots too,
    /// since their relocation targets may still be missing on this worker.
    fn body_statics(&mut self, owner: ItemKey, function: &str, mut to_locate: Vec<ItemKey, Alloc<'n>>) -> Result<(), LazyRefusal> {
        to_locate.sort_unstable();
        to_locate.dedup();
        for &k in &to_locate {
            if self.statics.kind(k).is_some() {
                continue;
            }
            self.prepare_local(k, &[owner]);
            self.locate(k)?;
        }
        let mut work = crate::front2::statics::StaticWorklist::new(to_locate, self.store.tys.alloc());
        // A refused relocation must not leave its root marked complete.
        let mut pending = Vec::new_in(self.alloc);
        while let Some(k) = work.next_key().map_err(|(k, why)| LazyRefusal::Row {
            function: Box::from(function),
            refusal: Box::new(Front2Refusal::Static { static_: self.static_shown(k), why }),
        })? {
            // A shared record carries relocations, but their targets still need
            // rows in this worker. Foreign declarations have no initializer.
            if self.statics.kind(k).is_some() {
                if self.statics.foreign(k).is_none() {
                    work.follow(self.static_value(k)?);
                }
                continue;
            }
            match self.load_static(k) {
                Ok((kind, Some(record))) => {
                    work.follow(&record);
                    pending.push((k, record, kind));
                }
                Ok((_, None)) => {}
                Err(LazyRefusal::Row { refusal, .. }) => {
                    return Err(LazyRefusal::Row { function: Box::from(function), refusal });
                }
                Err(error) => return Err(error),
            }
        }
        pending.sort_unstable_by_key(|(k, ..)| *k);
        for (k, record, kind) in pending {
            file_static(&mut self.statics.values, k, record);
            file_static(&mut self.statics.kinds, k, kind);
        }
        Ok(())
    }

    /// Static `item` as a refusal names it (front2 static_shown.rs, the one home, as the eager
    /// program.rs `made_statics` names it): a module-level static's path; one declared in a
    /// body (a static a macro writes in a block: tracing's `callsite2!`) by its written head and
    /// the item whose body declares it, never "an item the names source holds no path for".
    pub fn static_shown(&self, item: ItemKey) -> Box<str> {
        crate::front2::static_shown::static_shown_in(self.front.names, &self.front.keys, &self.store, item).into_boxed_str()
    }


    pub(crate) fn static_refusal(&self, item: ItemKey, why: &str) -> LazyRefusal {
        let static_ = self.static_shown(item);
        let function = (&*static_).into();
        LazyRefusal::Row { function, refusal: Box::new(Front2Refusal::Static { static_, why: why.into() }) }
    }

    /// Make static `item`'s value (or C symbol, when an `extern` block declares it) and kind
    /// available for its run record (code_records.rs `statics`) and cached-record verification
    /// (make_one.rs `verify_today`): foreign statics record their C symbol and kind via the shared
    /// `statics::foreign_static_of` without evaluating a constant body; Rust statics evaluate via
    /// `statics::one_static`. A refusal names the static.
    pub fn make_static_value(&mut self, item: ItemKey) -> Result<StaticMade<'_>, LazyRefusal> {
        if let Some(kind) = self.statics.kind(item) {
            return if self.statics.foreign(item).is_some() {
                Ok(StaticMade::Foreign { kind })
            } else {
                Ok(StaticMade::Rust { kind, value: self.static_value(item)? })
            };
        }
        let (kind, record) = self.load_static(item)?;
        let Some(record) = record else { return Ok(StaticMade::Foreign { kind }) };
        file_static(&mut self.statics.values, item, record);
        file_static(&mut self.statics.kinds, item, kind);
        Ok(StaticMade::Rust { kind, value: self.static_value(item)? })
    }

    /// File a foreign leaf immediately. Return a Rust initializer to the caller
    /// so a body can file its roots only after all relocations are ready.
    fn load_static(&mut self, item: ItemKey) -> Result<(blaze_build::StaticItem, Option<DataRecord<Global>>), LazyRefusal> {
        let shared = self.shared();
        if let Some((record, kind)) = shared.as_ref().and_then(|shared| shared.get_pure_static(item)) {
            self.locate_record_statics(&record)?;
            return Ok((kind, Some(record)));
        }
        // Locate the static first so body-local statics (both Rust `static X: OnceLock<..>`
        // and in-body foreign `extern "C" { static mut environ; }` inside a cached function
        // whose enclosing body was not lowered in this run) are registered in `self.front.keys`
        // and `self.store.locals` before `foreign_static_of` / `one_static` inspects them.
        self.locate(item)?;
        if let Some(kind) = self.ensure_foreign_static_located(item)? {
            return Ok((kind, None));
        }
        let made = {
            let mut r = self.records(true);
            crate::front2::statics::one_static(&mut r, item)
        };
        let (record, kind) = made.map_err(|why| self.static_refusal(item, &why))?;
        if let Some(ref shared) = shared {
            shared.put_pure_static(item, &record, kind);
        }
        Ok((kind, Some(record)))
    }

    /// Ensures static `item`'s foreign C symbol and kind are filed in `self.statics` when an
    /// `extern` block declares it, without evaluating a Rust static's initializer (used by
    /// `make_one.rs::static_over` for `DataTarget::Static` relocations on fresh workers).
    pub fn ensure_foreign_static(&mut self, item: ItemKey) -> Result<(), LazyRefusal> {
        if self.statics.kind(item).is_some() {
            return Ok(());
        }
        self.locate(item)?;
        self.ensure_foreign_static_located(item)?;
        Ok(())
    }

    fn ensure_foreign_static_located(&mut self, item: ItemKey) -> Result<Option<blaze_build::StaticItem>, LazyRefusal> {
        let mut out = blaze_own::String::new_in(self.alloc);
        let found = {
            let mut r = self.records(true);
            crate::front2::statics::foreign_static_of(&mut r, item, &mut out)
        };
        match found {
            Ok(Some(kind)) => {
                file_static(&mut self.statics.foreign, item, out.as_str().into());
                file_static(&mut self.statics.kinds, item, kind);
                Ok(Some(kind))
            }
            Ok(None) => Ok(None),
            Err(()) => Err(self.static_refusal(item, out.as_str())),
        }
    }

    /// Reborrow a Rust static's value after [`Self::make_static_value`] returned
    /// [`StaticMade::Rust`].
    /// This read-only half keeps the value borrow separate from the mutable evaluation above, so
    /// a caller can resolve the function instances named by the value while it builds the entry.
    pub fn static_value(&self, item: ItemKey) -> Result<&crate::seam::SeamData, LazyRefusal> {
        let at = self.statics.values.binary_search_by_key(&item, |(x, _)| *x).map_err(|_| LazyRefusal::NoStatic { item })?;
        self.statics.values.get(at).map(|pair| &pair.1).ok_or(LazyRefusal::NoStatic { item })
    }

    /// The object table of each `dyn` principal `checked`'s types or the heads' table name
    /// (what `make_from` asks over every body: here over this one) that this program has not
    /// made, with every supertrait under it (program.rs `object_tables`, the one home). A
    /// refused trait stops the run, naming it.
    /// The state recipe of each async block of `made`, filed in (owner, ordinal) order for the
    /// seam's `coroutine_recipe` (coroutine_recipes.rs `recipes_of` and `find`, the one home).
    /// A block whose flow is refused is filed with its refusal, as `make_from` files it.
    fn body_recipes(&mut self, made: &crate::front2::body::Body<'_>, checked: &Checked<'static>, function: &str) -> Result<(), LazyRefusal> {
        let alloc = self.alloc;
        let mut recipes: Vec<crate::front2::coroutine_recipes::RecipeRow, Alloc<'n>> = Vec::new_in(alloc);
        {
            let mut r = self.records(true);
            crate::front2::coroutine_recipes::recipes_of(&mut r, made, checked, &mut recipes, alloc)
        }
        .map_err(|error| self.check_failed(function, CheckFail::Check { owner: made.typeck.owner, error }))?;
        for row in recipes {
            if let Err(at) = self.recipes.binary_search_by_key(&(row.0, row.1), |r| (r.0, r.1)) {
                self.recipes.insert(at, row);
            }
        }
        Ok(())
    }

    /// The tables of the principals a checked body's types (and the heads made so far) name: a
    /// prefetch only. What an instance's build reads is asked by name when it is missing
    /// ([`Self::object_asked`], the seam's `object_table`), so no make depends on which bodies
    /// were checked before it (D194: a `dyn` only an instance's ground arguments hold).
    fn body_objects(&mut self, mut asked: Vec<ItemKey, Alloc<'n>>, function: &str) -> Result<(), LazyRefusal> {
        {
            let store_view = self.store.tys.view();
            let total = store_view.len();
            let start = self.object_scanned_tys.min(total);
            if start < total {
                for n in store_view.nodes().skip(start) {
                    if let tc::PNode::Dynamic(l) = *n {
                        if let Some(k) = tc::object_principal(store_view, l) {
                            if !self.objects.contains_key(&k) {
                                asked.push(k);
                            }
                        }
                    }
                }
            }
            self.object_scanned_tys = total;
        }
        asked.sort_unstable();
        asked.dedup();
        asked.reverse();
        self.objects_made(asked, function)
    }

    /// The seam's `object_table`: trait `t`'s table and every supertrait's under it, made from
    /// their heads (program.rs `object_tables`, the one maker) when the build asked for it and
    /// found none. `Ok(false)` when it is there already: the build's `NoTrait` is then not a
    /// missing table, and stays the refusal.
    pub(super) fn object_asked(&mut self, t: ItemKey) -> Result<bool, LazyRefusal> {
        if blaze_build::synthetic_item::is_synthetic_item_key(t) || self.objects.contains_key(&t) {
            return Ok(false);
        }
        let mut asked: Vec<ItemKey, Alloc<'n>> = Vec::new_in(self.alloc);
        asked.push(t);
        let function = format!("the trait object table of {} (asked by an instance's build)", self.shown(t));
        self.objects_made(asked, &function)?;
        Ok(self.objects.contains_key(&t))
    }

    /// The seam's `site_heads` (D194): the head of each item enclosing body-local `owner`,
    /// innermost out, made from its own want, so a `#[track_caller]` site of `owner`'s body
    /// (seam_rules.rs `body_anchor`, which counts a written local's place from its enclosing
    /// item's text) never depends on whether this program checked the enclosing body before.
    /// A non-local `owner` asks nothing. Bounded by the locals kept (rule 18), as `body_anchor`.
    pub(super) fn site_heads_asked(&mut self, owner: ItemKey) -> Result<(), LazyRefusal> {
        let mut at = owner;
        for _ in 0..=self.store.locals.kept() {
            let Some(enclosing) = self.store.locals.head(at).map(|local| local.enclosing) else {
                return Ok(());
            };
            if !self.store.fns.contains_key(&enclosing) {
                let (_, want) = self.target_of(enclosing)?;
                self.make_want(want, enclosing, "site_heads (the enclosing item a body-local's `#[track_caller]` site counts from)")?;
            }
            at = enclosing;
        }
        Ok(())
    }

    /// Each of `asked` not made yet, made into the program's tables; `function` names the asker
    /// in a refusal.
    fn objects_made(&mut self, mut asked: Vec<ItemKey, Alloc<'n>>, function: &str) -> Result<(), LazyRefusal> {
        asked.retain(|k| !self.objects.contains_key(k));
        if asked.is_empty() {
            return Ok(());
        }
        let mut objects = core::mem::replace(&mut self.objects, HashMap::new_in(self.alloc));
        let made = {
            let mut r = self.records(true);
            object_tables(&mut r, asked, &mut objects, None)
        };
        self.objects = objects;
        made.map_err(|refusal| LazyRefusal::Row { function: Box::from(function), refusal: Box::new(refusal) })
    }

    pub fn lowering_counts(&self) -> LoweringCounts {
        self.lowerings
    }

    pub(super) fn head_types(&self) -> PTys<'_> {
        #[cfg(test)]
        if let Some(tys) = &self.refork {
            return tys.view();
        }
        self.store.tys.view()
    }

    /// The body owns its suffix of nodes and list entries. OwnTys::view truncates both
    /// head columns to their lengths at conversion, even after another check grew them.
    pub(super) fn types_of_body(&self, i: usize) -> PTys<'_> {
        // keep_body validated this overlay before publishing the slot. The
        // head columns are append-only and the store is never replaced.
        let why = match self.live_of(i) {
            Some(live) => {
                #[cfg(test)]
                if let Some(tys) = &self.refork {
                    return live.made.typeck.view(tys.view()).types;
                }
                match live.made.tys.view(&self.store.tys) {
                    Ok(types) => return live.made.typeck.view(types).types,
                    Err(error) => format!("lost checked head prefix: {error:?}"),
                }
            }
            None => String::from("body types require a live function row"),
        };
        self.internal_bindings.borrow_mut().refused.get_or_insert_with(|| {
            Front2Refusal::Lazy(LazyRefusal::Head {
                item: format!("function row {i}").into_boxed_str(), why: why.into_boxed_str(),
            })
        });
        PTys::EMPTY
    }

    /// Ensures the defining head (and RPITIT default twin row, if `opaque` is an
    /// `rpitit::default_key`) for `opaque` is loaded into `self.store`. Returns `Ok(true)` if new
    /// state was loaded and `opaque` is now resolvable via `opaque_of`.
    pub(super) fn ensure_opaque(&mut self, opaque: ItemKey) -> Result<bool, LazyRefusal> {
        let already = |store: &crate::front2::heads::Store<'_>| {
            let filed = crate::front2::rpitit::filed_as(store, opaque);
            store.opaques.contains_key(&filed)
        };
        if already(&self.store) {
            return Ok(false);
        }
        use super::opaque::Owner;
        if let Some(owner) = self.opaque_owners.loaded_twin(&self.store, opaque) {
            self.ensure_rpitit_for_member(owner)?;
            return Ok(already(&self.store));
        }
        match self.opaque_owner(opaque)? {
            Some(Owner::Free(lib)) => { self.head_row_key(checker_of(lib))?; }
            Some(Owner::Alias(lib)) => {
                self.make_want(Want::Head(lib), checker_of(lib), "ensure_opaque (type alias)")?;
            }
            Some(Owner::Member(key)) => { self.head_row_key(key)?; }
            Some(Owner::Twin(key)) => {
                self.head_row_key(key)?;
                self.ensure_rpitit_for_member(key)?;
            }
            None => return Ok(false),
        }
        Ok(already(&self.store))
    }

    /// Populates `store.rpitit_traits` and `store.rpitit_defaults` for the trait owning member
    /// fn `fk`, if `fk` is a trait member whose trait has RPITIT rows.
    fn ensure_rpitit_for_member(&mut self, fk: ItemKey) -> Result<(), LazyRefusal> {
        let Some(Origin::Member { container, kind: MemberKind::Fn, .. }) = self.front.keys.origin(fk) else {
            return Ok(());
        };
        let trait_ck = *container;
        if self.store.rpitit_traits.contains_key(&trait_ck) {
            return Ok(());
        }
        let Some(lib) = self.front.keys.library_in(self.front.names, trait_ck) else {
            return Ok(());
        };
        if !matches!(self.front.names.detail_of(lib), Some(blaze_surface::ItemDetail::Trait)) {
            return Ok(());
        }
        if !self.store.maps.traits.contains_key(&lib) {
            self.make_want(Want::Head(lib), trait_ck, "ensure_rpitit_for_member (trait head)")?;
        }
        if matches!(self.store.trait_defs.probe(trait_ck), crate::front2::heads::CacheHit::Unknown) {
            self.make_want(Want::Members(lib), trait_ck, "ensure_rpitit_for_member (trait members)")?;
        }
        if !self.store.maps.traits.get(&lib).is_some_and(crate::front2::rpitit::may_have_rows) {
            return Ok(());
        }
        for _ in 0..256 {
            let step = {
                let Some(t) = self.store.maps.traits.get(&lib) else { return Ok(()) };
                let Some(extra) = self.store.trait_defs.probe(trait_ck).loaded() else { return Ok(()) };
                match crate::front2::rpitit::trait_rows(&self.store, trait_ck, t, &extra.assoc) {
                    Ok(_) => None,
                    Err(crate::front2::rpitit::Need::Fn(need_fk)) => Some(need_fk),
                    Err(crate::front2::rpitit::Need::Refused(..)) => None,
                }
            };
            let Some(need_fk) = step else { break };
            self.head_row_key(need_fk)?;
        }
        Ok(())
    }

    fn keep_body(&mut self, i: usize, made: Body<'n>, function: &str) -> Result<(), LazyRefusal> {
        #[cfg(test)]
        let made = if self.refork.is_some() { self.refork(made, function)? } else { made };
        made.tys.view(&self.store.tys)
            .map_err(|error| self.check_failed(function, CheckFail::Check { owner: made.typeck.owner, error }))?;
        let lits = literals(&made, function, self.store.tys.alloc()).map_err(|refusal| LazyRefusal::Row { function: function.into(), refusal: refusal.into() })?;
        let invalid = |why: &'static str| LazyRefusal::Head { item: function.into(), why: why.into() };
        let row = u32::try_from(i).map_err(|_| invalid("function row exceeds u32"))?;
        let target = self.rows.cols.lives_mut().get_mut(i).ok_or_else(|| invalid("missing function row"))?;
        if target.is_some() {
            return Err(invalid("function row already has a live body"));
        }
        let live = Live { row, made, lits };
        let slot = if let Some(&slot) = self.free_live.last() {
            let at = usize::try_from(slot).map_err(|_| invalid("invalid free body slot"))?;
            let entry = self.live.as_mut_slice().get_mut(at).ok_or_else(|| invalid("missing free body slot"))?;
            if entry.is_some() {
                return Err(invalid("free body slot still in use"));
            }
            let _ = self.free_live.pop();
            *entry = Some(live);
            slot
        } else {
            let slot = u32::try_from(self.live.len()).map_err(|_| invalid("body slot exceeds u32"))?;
            with alloc = self.alloc { self.live.push(Some(live)); }
            slot
        };
        *target = Some(slot);
        self.rows.mark_checked(i);
        self.counts.live += 1;
        Ok(())
    }

    /// The pre-overlay build path, selected on a fresh program by the byte-equality test.
    #[cfg(test)]
    pub(crate) fn use_refork_oracle(&mut self) {
        assert_eq!(self.lowerings, LoweringCounts::default());
        self.refork = Some(PortableTys::new_in(self.store.tys.alloc()));
    }

    #[cfg(test)]
    fn refork(&mut self, mut made: Body<'n>, function: &str) -> Result<Body<'n>, LazyRefusal> {
        self.lowerings.forks += 1;
        let mut tys = self.store.tys.fork_in(self.store.tys.alloc()).map_err(|_| LazyRefusal::Table { function: Box::from(function) })?;
        let mut again = |body: &mut Body<'n>| {
            self.lowerings.lower_again += 1;
            let mut lowered = lower_again(self.front.names, self.prepared, &mut self.front.keys, &mut self.store, body, &mut tys)
                .map_err(|error| LazyRefusal::Lower { function: Box::from(function), error })?;
            if !tc::project_owned_body(&mut lowered.typeck, tys.alloc()) {
                return Err(LazyRefusal::Table { function: Box::from(function) });
            }
            lowered.call_plans = body.call_plans.take();
            Ok(lowered)
        };
        // lower_again identifies its input solely by owner, which both lowerings share.
        for live in self.live.iter_mut().flatten() {
            live.made = again(&mut live.made)?;
        }
        let body = again(&mut made)?;
        self.refork = Some(tys);
        Ok(body)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BodyNeeds, ItemKey, LazyProgram, LazyRefusal, MemberKind, Vec, Want, binding_order, checker_of, tc,
    };
    use super::super::{SharedLazyFront, SharedLazyFrontHandle, want_bytes};

    #[test]
    fn expression_needs_distinguish_async_closures_and_indexing() {
        use tc::{Expr, ExprId, List};
        let closure = |is_async| Expr::Closure {
            params: List::EMPTY, param_tys: List::EMPTY, ret: None,
            body: ExprId(0), is_async, is_move: false,
        };
        let plain = BodyNeeds::of(&[Expr::Missing, closure(false)]);
        assert!(!plain.coroutine && !plain.index && !plain.format);
        let indexed = BodyNeeds::of(&[Expr::Index { base: ExprId(0), index: ExprId(1) }]);
        assert!(indexed.index && !indexed.coroutine && !indexed.format);
        let asynchronous = BodyNeeds::of(&[closure(true)]);
        assert!(asynchronous.coroutine && !asynchronous.format && !asynchronous.index);
        let format = Expr::FormatArgs { args: List::EMPTY, uses: List::EMPTY };
        let formatted = BodyNeeds::of(core::slice::from_ref(&format));
        assert!(formatted.format && !formatted.coroutine && !formatted.index);
        let both = BodyNeeds::of(&[closure(true), format]);
        assert!(both.coroutine && both.format && !both.index);
        assert!(BodyNeeds::of(&[Expr::AsyncBlock { body: ExprId(0), capture: tc::Capture::Ref }]).coroutine);
    }

    #[test]
    fn bind_once_in_call_then_value_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let [a, b, c, d] = [1, 2, 3, 4].map(ItemKey);
        for repetitions in [1, 64] {
            let mut edges = Vec::new_in(alloc);
            edges.extend_from_slice(&[a, b, c, a]);
            for _ in 0..repetitions {
                edges.extend_from_slice(&[c, d, b, c]);
            }
            binding_order(&mut edges, 4, alloc);
            assert_eq!(edges.as_slice(), &[c, d, b, a]);
        }
    }

    #[test]
    fn cold_trait_claim_covers_its_head_and_reuses_resident_signature_dependencies() {
        use crate::front2::tables::head_tests::{a, cells, world_of};
        let (names, _, frame) = world_of("#![no_std]\npub type Output = u32; pub trait Show { fn show(&self) -> Output; }");
        let wants = cells(names);
        let alias = crate::must_some(wants.iter().copied().find(|w| matches!(w, Want::Head(_))), "Output");
        let members = crate::must_some(wants.iter().copied().find(|w| matches!(w, Want::Members(_))), "Show");
        let alloc = blaze_own::testing::heap().shared();
        let worker = |shared: &SharedLazyFrontHandle| {
            let p = crate::must_ok(LazyProgram::from_records(names, frame, &[0, 1], None, a()), "lazy worker");
            p.attach_shared(shared);
            p
        };
        // A bad alias must be refused both as the root and as a nested need.
        let corrupt = SharedLazyFrontHandle::new_in(SharedLazyFront::new_in(alloc), alloc);
        assert!(corrupt.put_head(want_bytes(alias), b"truncated"));
        for root in [alias, members] {
            let mut reader = worker(&corrupt);
            let failure = crate::must_err(reader.make_want(root, checker_of(root.key()), "bad alias"), "corrupt frozen alias");
            assert!(matches!(failure, LazyRefusal::Head { why, .. } if why.contains("importing") && why.contains("header")));
            assert!(!reader.store.made(root));
        }
        let shared = SharedLazyFrontHandle::new_in(SharedLazyFront::new_in(alloc), alloc);
        let mut producer = worker(&shared);
        crate::must_ok(producer.make_want(alias, checker_of(alias.key()), "test alias"), "publish alias");
        let before = shared.stats();
        let mut cold = worker(&shared);
        let key = checker_of(members.key());
        crate::must_ok(cold.make_want(members, key, "test trait"), "lower trait");
        assert!(cold.store.made(alias));
        assert!(cold.store.made(Want::Head(members.key())) && cold.store.made(members));
        let after = shared.stats();
        assert_eq!(after.head_misses - before.head_misses, 1);
        assert!(after.head_hits > before.head_hits);
        let mut warm = worker(&shared);
        crate::must_ok(warm.make_want(members, key, "test trait"), "import trait");
        assert!(warm.store.made(Want::Head(members.key())) && warm.store.made(members));
        assert_eq!(warm.store.lowered, 0);
        assert!(warm.front.keys.filed_member(key, MemberKind::Fn, "show").is_some());
    }
}
