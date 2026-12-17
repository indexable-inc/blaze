//! The seam ([`crate::seam::FrontEnd`]) over the lazy program, by method group. A trait's impl
//! is one block, so the groups are its sections, each answering from the columns, the head
//! store, or the live bodies; none reads a table of every body.
//!
//! Groups: (1) rows and bodies: `fn_count`, `function`, `c_variadic`, `entry`, `types`, `sig`,
//! `fn_index`, `code_of`, `intrinsic`, `body_reads`, `check_all`, `check_one`, `done`;
//! (2) the body's world: `resolve`, `holds`, `normalize`, `last_projection`; (3) lang items:
//! `fn_lang`, `drop_trait`, `lang_item`, `lang_named`, `lang_trait_fn`, `fmt_argument_adt`,
//! `fmt_argument_new`; (4) types and items: `adt`, `repr`, `discriminant`, `ctor_of`,
//! `opaque_of`, `object_trait`, `item_named`, `left_out`; (5) literals: `int_lit`, `int_pat`,
//! `string`, `float_lit`, `float_pat`, `str_pat`, `format_template`; (6) constants and statics:
//! `const_record`, `const_at`, `evaluates_at_args`, `static_item`, `static_records`.

use super::super::{
    Abi, Adt, Alloc, BodyError, BodyWorld, Box, BuildOrder, Checked, ContentId, DataRecord, ExprId, FnFacts,
    FnKind, FnLang, FnSig, Front2Refusal, Global, Intrinsic, ItemKey, LangItem, List, Literals, MemberKind,
    PTy, PTys, PatId, PortableTys, Records, RefCell, ReprAttrs, ResolveError, StaticItem, Vec, checker_of,
    format, resolve_instance, tc,
};
use super::{
    CapMap, CapSet, CapVec, Covariant, LazyProgram, LazyRefusal, Map, NamesSource, PositionSource,
    dedup_sorted,
};

use crate::guarded::ExtendScratch;
use crate::seam::FrontEnd;
use crate::front2::tables::recorder::TableRead;
use crate::front2::export_shim::{self, ExportRefused};
use crate::front2::inline_for::{InlineForSpellings, with_adt_spellings};

/// Normalizes a domain-separated `block_key` / `promoted_key` for `SharedLazyFront::pure_consts`.
///
/// `in_body_key` is a 128-bit BLAKE3 hash whose byte 8 has `LibKey::INNER` (`0x80`) set ~50% of
/// the time; `SharedLazyFront::{get,put}_pure_const` rejects keys with `is_body_local(key)` set.
/// Callers check `!shared::is_body_local(owner)` first, then clear that single bit so 100% of
/// pure monomorphic `Block`/`Promoted` records of non-local owners cache across workers with 127
/// bits of domain-separated BLAKE3 collision resistance.
#[inline]
fn shared_in_body_const_key(key: ItemKey) -> ItemKey {
    ItemKey(key.0 & !(u128::from(blaze_id::ItemKey::INNER) << 56))
}

/// Program-local function bindings. Internal declarations share the same search graph and
/// covering reads, which we remember for each caller even on a cached binding or refusal.
pub(super) struct InternalBindings<'n> {
    definitions: Covariant<'n, CapMap<ItemKey, ItemKey>>,
    callers: Covariant<'n, CapSet<ItemKey>>,
    reads: Covariant<'n, CapVec<TableRead>>,
    // Specialization rows outlive their bodies.
    inline_for_rows: InlineForRows<'n>,
    inline_for_spellings: InlineForSpellings,
    /// A declaration first met at a ground instance. The seam carries Missing to make_asked,
    /// which can return the original reach refusal with its full payload.
    pub(super) refused: Option<Front2Refusal>,
}

impl<'n> InternalBindings<'n> {
    pub(super) fn new_in(alloc: Alloc<'n>) -> Self {
        Self { definitions: Covariant::new(CapMap::new(), alloc), callers: Covariant::new(CapSet::new(), alloc), reads: Covariant::new(CapVec::new(), alloc), inline_for_rows: InlineForRows::new_in(alloc), inline_for_spellings: InlineForSpellings::new(), refused: None }
    }

    fn read<S: NamesSource<'n>>(&mut self, owner: ItemKey, names: S) -> Result<(), Front2Refusal> {
        binding_reads(&mut self.reads, &mut self.callers, Some(owner), names, crate::front2::internal_symbol::search_read)
    }
}

fn binding_reads<'n, S: NamesSource<'n>>(
    reads: &mut Covariant<'n, CapVec<TableRead>>,
    callers: &mut Covariant<'n, CapSet<ItemKey>>,
    owner: Option<ItemKey>,
    names: S,
    search: fn(blaze_id::CrateItemKey) -> TableRead,
) -> Result<(), Front2Refusal> {
    if reads.is_empty() {
        for krate in 0..names.crate_count() {
            let Some(key) = names.crate_key(krate) else {
                reads.clear();
                return Err(Front2Refusal::Unlisted { krate });
            };
            with alloc = reads.get().1 { reads.push(search(key)); }
        }
        reads.sort_unstable();
        dedup_sorted(reads);
    }
    if let Some(owner) = owner {
        with alloc = callers.get().1 { callers.insert(owner); }
    }
    Ok(())
}

type InlineArgs<'n> = Covariant<'n, CapVec<tc::PNode>>;
type ArgsToRow<'n> = Map<InlineArgs<'n>, usize, Alloc<'n>>;

struct InlineForRows<'n> {
    by_item: Map<ItemKey, ArgsToRow<'n>, Alloc<'n>>,
    #[cfg(test)]
    comparisons: core::cell::Cell<usize>,
}

impl<'n> InlineForRows<'n> {
    fn new_in(alloc: Alloc<'n>) -> Self {
        Self {
            by_item: Map::new_in(alloc),
            #[cfg(test)]
            comparisons: core::cell::Cell::new(0),
        }
    }

    fn get(&self, item: ItemKey, args: &[PTy], tys: PTys<'_>, scratch: Alloc<'_>) -> Option<usize> {
        let rows = self.by_item.get(&item)?;
        let key = inline_for_arg_key(tys, args, scratch)?;
        #[cfg(not(test))]
        let query = key.as_slice();
        #[cfg(test)]
        let query = &CountedArgs { nodes: key.as_slice(), comparisons: &self.comparisons };
        rows.get(query).copied()
    }

    fn insert(&mut self, item: ItemKey, args: &[PTy], tys: PTys<'_>, row: usize, scratch: Alloc<'_>) {
        let Some(key) = inline_for_arg_key(tys, args, scratch) else {
            return;
        };
        let alloc = *self.by_item.allocator();
        let rows = self.by_item.entry(item).or_insert_with(|| Map::new_in(alloc));
        let stored = with alloc = alloc { Covariant::new(CapVec::from_slice(&key), alloc) };
        rows.entry(stored).or_insert(row);
    }
}

/// Prefix encoding of the argument trees. Node shapes preserve list lengths and every scalar
/// compared by `args_equal`, while child positions and record default tags are table-local.
fn inline_for_arg_key<'a>(tys: PTys<'_>, args: &[PTy], alloc: Alloc<'a>) -> Option<InlineArgs<'a>> {
    use crate::front2::inline_for::MAX_TY_WALK;
    if args.len() > MAX_TY_WALK {
        return None;
    }
    let mut key = with alloc = alloc { Covariant::new(CapVec::with_capacity(args.len()), alloc) };
    let mut pending = with alloc = alloc { Covariant::new(CapVec::from_slice(args), alloc) };
    pending.reverse();
    while let Some(ty) = pending.pop() {
        let node = tys.node(ty).ok()?;
        // The specialization comparator rejects these shapes.
        if matches!(node, tc::PNode::OutRef(_) | tc::PNode::Future(..)) {
            return None;
        }
        with alloc = alloc { key.push(tc::node_shape(node)); }
        let start = pending.len();
        tys.children_of(node, &mut ExtendScratch(&mut pending, alloc)).ok()?;
        if key.len() + pending.len() > MAX_TY_WALK {
            return None;
        }
        pending.as_mut_slice().get_mut(start..)?.reverse();
    }
    Some(key)
}

#[cfg(test)]
struct CountedArgs<'a> {
    nodes: &'a [tc::PNode],
    comparisons: &'a core::cell::Cell<usize>,
}

#[cfg(test)]
impl core::hash::Hash for CountedArgs<'_> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        core::hash::Hash::hash(self.nodes, state);
    }
}

#[cfg(test)]
impl blaze_hash::Equivalent<InlineArgs<'_>> for CountedArgs<'_> {
    fn equivalent(&self, key: &InlineArgs<'_>) -> bool {
        self.comparisons.set(self.comparisons.get() + 1);
        self.nodes == key.as_slice()
    }
}

#[cfg(test)]
#[test]
fn inline_for_specialized_row_index_compares_only_hash_candidates() {
    use tc::{List, PNode, UintTy};

    let alloc = blaze_own::testing::heap().alloc();
    let item = ItemKey(1);
    let mut rows = InlineForRows::new_in(alloc);
    for row in 0..1024 {
        let bits = blaze_own::Int::widen_to::<u128>(row);
        let nodes = [PNode::Uint(UintTy::Usize), PNode::ConstValue { ty: PTy(0), bits }];
        rows.insert(item, &[PTy(1)], PTys::flat(&nodes, &[]), row, alloc);
    }

    let stored = [PNode::Bool, PNode::Uint(UintTy::U32), PNode::Tuple(List { start: 0, len: 2 })];
    let queried = [PNode::Str, PNode::Uint(UintTy::U32), PNode::Bool, PNode::Tuple(List { start: 1, len: 2 })];
    let stored_tys = PTys::flat(&stored, &[PTy(0), PTy(1)]);
    let query_tys = PTys::flat(&queried, &[PTy(0), PTy(2), PTy(1)]);
    rows.insert(item, &[PTy(2)], stored_tys, 1024, alloc);
    rows.insert(ItemKey(2), &[PTy(2)], stored_tys, 1025, alloc);
    assert!(crate::front2::inline_for::args_equal(stored_tys, &[PTy(2)], query_tys, &[PTy(3)], alloc));

    assert_eq!(rows.get(item, &[PTy(3)], query_tys, alloc), Some(1024));
    let comparisons = rows.comparisons.get();
    assert!(comparisons > 0 && comparisons < 32, "{comparisons} key comparisons for one lookup");
    assert_eq!(rows.get(ItemKey(2), &[PTy(3)], query_tys, alloc), Some(1025));
    assert_eq!(rows.get(item, &[PTy(1), PTy(2)], query_tys, alloc), None);
    assert_eq!(rows.get(ItemKey(3), &[PTy(3)], query_tys, alloc), None);
}

/// All foreign-block declarations in this program search the same linked crate closure for a
/// matching strong Rust `#[no_mangle]` / `#[export_name]` definition. Cache both positive hits
/// (`Some(def)`) and external C misses (`None`) per declaration key so repeated queries are O(1),
/// and keep the covering `NameCell::Exports` reads once for callers.
pub(super) struct ExportBindings<'n> {
    linked: Option<Covariant<'n, CapVec<usize>>>,
    resolved: Covariant<'n, CapMap<ItemKey, Option<ItemKey>>>,
    callers: Covariant<'n, CapSet<ItemKey>>,
    reads: Covariant<'n, CapVec<TableRead>>,
    refused: Option<Front2Refusal>,
}

impl<'n> ExportBindings<'n> {
    pub(super) fn new_in(alloc: Alloc<'n>) -> Self {
        Self {
            linked: None,
            resolved: Covariant::new(CapMap::new(), alloc),
            callers: Covariant::new(CapSet::new(), alloc),
            reads: Covariant::new(CapVec::new(), alloc),
            refused: None,
        }
    }

    pub(super) fn clear_cache(&mut self) {
        self.linked = None;
        self.resolved.clear();
    }

    fn read<S: NamesSource<'n>>(&mut self, owner: Option<ItemKey>, names: S) -> Result<(), Front2Refusal> {
        binding_reads(&mut self.reads, &mut self.callers, owner, names, export_shim::search_read)
    }
}

impl<'n, S: PositionSource<'n>> LazyProgram<'n, S> {
    fn with_inline_for_spellings<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let mut spellings = core::mem::replace(
            &mut self.internal_bindings.get_mut().inline_for_spellings,
            InlineForSpellings::new(),
        );
        let result = with_adt_spellings(&mut spellings, || f(self));
        self.internal_bindings.get_mut().inline_for_spellings = spellings;
        result
    }

    /// ADT `key`'s head is not made: a NEED, noted for the build's `make_asked` (as a world's
    /// question notes what it found unmade); the build's `NoAdt` makes it and asks again (run.rs
    /// `asks_again`). Only a key of a struct, an enum or a union is noted (by `kind_of_key`, the
    /// one reading of what a key names): a question about any other key is no need. The one
    /// home of the note for every head fact (`adt`, `repr`, `valid_range`, `discriminant`).
    fn head_unmade(&self, key: ItemKey) -> blaze_build::layout::Missing {
        use crate::front2::by_origin::{ItemKind, KeyKind, kind_of_key};
        use crate::front2::heads::Want;
        use crate::front2::world_items::Fill;
        if let Ok(KeyKind::Item(ItemKind::Adt(lib))) = kind_of_key(self.front.names, &self.front.keys, key) {
            let mut asked = self.asked.borrow_mut();
            if !asked.iter().any(|f| matches!(f, Fill::Store(Want::Adt(l)) if *l == lib)) {
                asked.push(Fill::Store(Want::Adt(lib)));
            }
        }
        blaze_build::layout::Missing { item: key }
    }

    /// Whether `adt` does not exist in today's program (neither in `self.store.adts` nor found
    /// in `self.front.names` / `self.front.keys` by `kind_of_key`): true for an ADT removed or
    /// cfg-excluded since a cached code entry's read list was written, false for any ADT present
    /// in today's program (even if unmade or whose head failed to lower, Rule 3).
    pub fn adt_is_gone(&self, adt: ItemKey) -> bool {
        if self.store.adts.contains_key(&adt) {
            return false;
        }
        use crate::front2::by_origin::kind_of_key;
        use crate::front2::fill::FillError;
        matches!(
            kind_of_key(self.front.names, &self.front.keys, adt),
            Err(FillError::UnknownKey(_) | FillError::NoDetail(_))
        )
    }

    /// `f` over the checker's world of row `i`'s live body: as `Front2Program::in_world`. A ctor
    /// (a row with no body, built as a fn) is asked in its ADT's world (`ctor_world`); any other
    /// row with no live body has no world: the question is the world's own refusal (`Missing`),
    /// naming the fn (the back half asks only in the body it builds, made by `check_one`).
    fn in_world<T>(&self, i: usize, f: impl FnOnce(&BodyWorld<'_, 'n, S>) -> T) -> Result<T, ResolveError> {
        let Some(live) = self.live_of(i) else {
            let key = *self.rows.cols.keys().get(i).ok_or_else(|| {
                ResolveError::Check(tc::CheckError::Malformed(tc::Malformed::List {
                    column: "lazy function keys", start: u32::try_from(i).unwrap_or(u32::MAX), len: 1,
                }))
            })?;
            return crate::front2::world_items::ctor_world(self.front.names, &self.front.keys, &self.front.index, &self.store, self.buckets.as_ref(), key, &self.asked, &self.asked_gaps, f);
        };
        let body = &live.made;
        // Ground-type queries (`resolve`, `holds`, `adt_drop_impl`, `normalize`) never resolve
        // written AST paths, so reuse the prebuilt `fixed_spell` instead of rebuilding a per-body
        // `Spelling` HashMap on every call.
        let scope = body.scope(&self.fixed_spell);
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
            // As `Front2Program::in_world`: every question is at ground arguments after the
            // body checked (rustc's post-analysis mode), so every opaque is its hidden type.
            reveal: crate::front2::opaque_auto::Reveal::All,
        };
        let out = f(&world);
        // What the question found unmade, for the build's `make_asked`; what it found refused
        // (a candidate impl's header, by name), for `make_asked`'s refusal when nothing is
        // left to make: never the bare `Missing` (rule 19).
        self.asked.borrow_mut().extend(world.fills.into_inner());
        self.asked_gaps.borrow_mut().extend(world.gaps.into_inner());
        Ok(out)
    }

    fn lits_of(&self, owner: ItemKey) -> Option<&Literals> {
        self.live_by_key(owner).map(|l| &l.lits)
    }

    fn bind_internal(&self, owner: ItemKey, item: ItemKey) -> Result<Option<ItemKey>, Front2Refusal> {
        let names = self.front.names;
        let mut bindings = self.internal_bindings.borrow_mut();
        if let Some(&def) = bindings.definitions.get().0.get(&item) {
            bindings.read(owner, names)?;
            return Ok(Some(def));
        }
        let target = super::seam_rules::internal_binding(names, &self.front.keys, &self.store, item, || bindings.read(owner, names))?;
        if let Some(def) = target {
            with alloc = bindings.definitions.get().1 { bindings.definitions.insert(item, def); }
        }
        Ok(target)
    }

    /// The caller's cross-crate reads for internal symbol binding.
    pub fn internal_binding_reads(&mut self, owner: ItemKey) -> &[TableRead] {
        let bindings = self.internal_bindings.get_mut();
        if bindings.callers.contains(&owner) { bindings.reads.as_slice() } else { &[] }
    }

    /// Resolves `item` against same-program strong Rust `#[no_mangle]` / `#[export_name]` exports,
    /// caching both hits (`Some(def)`) and external C misses (`None`) per declaration key.
    pub(super) fn bind_export(&self, owner: Option<ItemKey>, item: ItemKey) -> Result<Option<ItemKey>, Front2Refusal> {
        let names = self.front.names;
        let mut bindings = self.export_bindings.borrow_mut();
        if let Some(&cached) = bindings.resolved.get().0.get(&item) {
            if owner.is_some() {
                bindings.read(owner, names)?;
            }
            return Ok(cached);
        }
        let alloc = self.store.tys.alloc();
        let refused = |why: ExportRefused<'_>| Front2Refusal::Unchecked {
            function: crate::front2::item_shown::ItemShown::of(names, &self.front.keys, item).boxed(),
            class: why.class().into(),
            first: export_shim::format_refused(&why, alloc).as_str().into(),
        };
        let Some(decl) = export_shim::declares(names, &self.store, item, alloc).map_err(refused)? else {
            return Ok(None);
        };
        bindings.read(owner, names)?;
        let linked = match &bindings.linked {
            Some(crates) => crates.as_slice(),
            None => {
                let crates = export_shim::linked_crates(names, self.export_roots.as_slice(), &decl.symbol, self.alloc)
                    .map_err(refused)?;
                bindings.linked.insert(crates).as_slice()
            }
        };
        let target = export_shim::bound_in(
            names,
            &self.front.keys,
            linked,
            self.export_override_crates.as_slice(),
            &decl,
            alloc,
        )
        .map_err(refused)?;
        with alloc = bindings.resolved.get().1 { bindings.resolved.insert(item, target); }
        Ok(target)
    }

    /// The caller's cross-crate reads for same-program exported symbol binding.
    pub fn export_binding_reads(&mut self, owner: ItemKey) -> &[TableRead] {
        let bindings = self.export_bindings.get_mut();
        if bindings.callers.contains(&owner) { bindings.reads.as_slice() } else { &[] }
    }

    /// The seam's `check_one` with the body's checked columns read from the check's record
    /// (typed.rs), never checked here: the typing seam's `FromRecord` (run/make_one.rs). A
    /// gap is [`LazyRefusal::Typed`] naming the body.
    pub fn check_one_typed(&mut self, key: ItemKey, records: &mut dyn super::typed::TypedRecords) -> Result<Option<(usize, Checked<'static>)>, crate::run::RunError> {
        self.check_one_by(key, super::fill::Typer::Record(records))
    }

    /// Returns `true` iff `record` contains any `DataTarget::Static(s)` relocation targeting a
    /// foreign (`extern`) static, which relies on per-worker `self.statics.foreign` entries and
    /// therefore must not be cached across workers in `SharedLazyFront::pure_consts`.
    pub(super) fn record_has_foreign_static<A: core::alloc::Allocator>(&self, record: &DataRecord<A>) -> bool {
        for a in record.allocs.iter() {
            for r in a.relocs.iter() {
                if let blaze_build::data::DataTarget::Static(s) = r.target {
                    if self.statics.foreign(s).is_some() {
                        return true;
                    }
                    if let Some(lib) = self.front.keys.library_in(self.front.names, s) {
                        if matches!(self.front.names.extern_abi(lib), Some(Some(_))) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Ensures every `DataTarget::Static(s)` target in a cached pure constant `DataRecord` is
    /// located in `self.front.keys` on this worker before returning the record to the caller.
    pub(super) fn locate_record_statics<A: core::alloc::Allocator>(&mut self, record: &DataRecord<A>) -> Result<(), LazyRefusal> {
        for a in record.allocs.iter() {
            for r in a.relocs.iter() {
                if let blaze_build::data::DataTarget::Static(s) = r.target {
                    self.locate(s)?;
                }
            }
        }
        Ok(())
    }

    /// `check_one` over either typer: the body made by `check_one_key_by`, then each fn it
    /// names bound (the reach walk also visits fns used as values, fn pointers included).
    fn check_one_by(&mut self, key: ItemKey, typer: super::fill::Typer<'_>) -> Result<Option<(usize, Checked<'static>)>, crate::run::RunError> {
        use crate::run::RunError;
        let body = self.with_inline_for_spellings(|program| program.check_one_key_by(key, typer))
            .map_err(|e| RunError::Front2(Front2Refusal::Lazy(e)))?;
        if body.is_none() && self.store.fns.get(&key).is_some_and(|h| h.qualifiers.fn_mode() != tc::FnMode::Exec) {
            return Ok(None);
        }
        let callees = body.as_ref().map_or(core::slice::from_ref(&key), |(_, _, keys)| keys.as_slice());
        for &callee in callees {
            self.bind_internal(key, callee).map_err(RunError::Front2)?;
            self.bind_export(Some(key), callee).map_err(RunError::Front2)?;
        }
        Ok(body.map(|(i, checked, _)| (i, checked)))
    }
}

impl<'n, S: PositionSource<'n>> FrontEnd for LazyProgram<'n, S> {
    fn prepare_local_read(&mut self, key: ItemKey, enclosers: &[ItemKey]) {
        self.prepare_local(key, enclosers);
    }

    fn prepare_static_read(&mut self, key: ItemKey) -> Result<bool, crate::run::RunError> {
        self.make_static_value(key).map(|_| true).map_err(|error| {
            crate::run::RunError::Front2(Front2Refusal::Lazy(error))
        })
    }

    fn adt_is_gone(&self, adt: ItemKey) -> bool {
        LazyProgram::adt_is_gone(self, adt)
    }
    // (1) Rows and bodies.

    fn fn_count(&self) -> usize {
        self.rows.len()
    }

    /// `body` is `Some` while `check_one` made it and `done` has not dropped it.
    fn function(&self, i: usize) -> Option<FnFacts<'_>> {
        self.rows.cols.get(i).and_then(|row| {
            let head = self.store.fns.get(row.key);
            Some(FnFacts {
                key: *row.key,
                path: self.rows.str(*row.path)?,
                at: *row.at,
                text: head.map_or("", |h| h.text),
                kind: *row.kind,
                abi: *row.abi,
                symbol: self.rows.str(*row.symbol)?,
                export: match *row.export {
                    Some(span) => Some(self.rows.str(span)?),
                    None => None,
                },
                body: self.live_of(i).map(|l| (&*l.made.typeck, &l.lits.texts)),
                const_fn: head.is_some_and(|h| h.front_function().is_const_fn),
                condition: false,
            })
        })
    }

    fn const_eval_call_decision(&self, caller: ItemKey, callee: ItemKey) -> Result<blaze_driver::world_hooks::ConstCallDecision, ItemKey> {
        crate::front2::const_fn_fact::call_decision(self.front.names, &self.store, caller, callee)
    }

    fn call_arg_binding(&self, owner: ItemKey, call: ExprId) -> Option<&tc::ArgBindingPlan> {
        self.live_by_key(owner)?.made.call_plans.as_ref()?.binding_plan(call)
    }

    fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<blaze_build::ParamDefault> {
        self.store.fns.get(&item)?.param_default(slot)
    }

    fn fn_sig_meta(&self, key: ItemKey) -> blaze_build::FnSigMeta<'_> {
        self.store.fns.get(&key).map_or(blaze_build::FnSigMeta::default(), |head| head.sig_meta())
    }

    /// The entry's row once `check_one` made it.
    fn entry(&self) -> Option<usize> {
        self.rows.index_of(self.entry_key?)
    }

    fn types(&self) -> PTys<'_> {
        self.head_types()
    }

    fn body_types(&self, i: usize) -> PTys<'_> {
        self.types_of_body(i)
    }

    fn resolve(&self, i: usize, item: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Result<(ItemKey, List), ResolveError> {
        // As `Front2Program::resolve`, over this program's names source.
        let alloc = self.store.tys.alloc();
        if let Some(handler) = crate::front2::panic_entry::bound(self.front.names, &self.front.index, &self.store, item, alloc) {
            return Ok((handler, List::EMPTY));
        }
        if let Some(default) = crate::front2::alloc_shim::bound(self.front.names, &self.front.index, &self.store, item, alloc) {
            return Ok((default, List::EMPTY));
        }
        let owner = *self.rows.cols.keys().get(i).ok_or(ResolveError::Missing(tc::Question::Attrs(item)))?;
        match self.bind_internal(owner, item) {
            Ok(Some(def)) => return Ok((def, List::EMPTY)),
            Ok(None) => {}
            Err(why) => {
                self.internal_bindings.borrow_mut().refused = Some(why);
                return Err(ResolveError::Missing(tc::Question::Attrs(item)));
            }
        }
        match self.bind_export(Some(owner), item) {
            Ok(Some(def)) => return Ok((def, List::EMPTY)),
            Ok(None) => {}
            Err(why) => {
                self.export_bindings.borrow_mut().refused = Some(why);
                return Err(ResolveError::Missing(tc::Question::Attrs(item)));
            }
        }
        // O(1) non-trait fast-path: `resolve_instance` returns `Ok((item, args))` whenever
        // `assoc_parent_once(item)` returns `Ok(None)` (free fn, closure, ctor, anon) or when
        // `item` is an impl member whose fn row is already loaded (`trait_def_once(impl)` is
        // `Ok(None)`). Returning directly avoids building `ctor_world` / `BodyWorld` / `Reads`.
        //
        // When `origin(item)` is `None` and `library_in(item)` is `None`, `item` may be an
        // unfiled trait/impl member key (e.g. from `lang_trait_fn`, a deserialized `CodeRecord`
        // read-list, or a cross-worker cached call). Locate and file its `Origin::Member` BEFORE
        // calling `resolve_instance`, because `BodyWorld::assoc_parent_once` reads `keys.origin`
        // and would otherwise return `Ok(None)` and silently resolve a defaulted trait method
        // (such as `core::ops::Drop::drop`) to its default body instead of the ADT's `impl`.
        if let Err(why) = self.ensure_member_origin(item) {
            self.internal_bindings.borrow_mut().refused = Some(Front2Refusal::Lazy(why));
            return Err(ResolveError::Missing(tc::Question::AssocParent(item)));
        }
        match self.front.keys.origin(item) {
            Some(crate::front2::keys::Origin::Member { container, kind, .. }) => match kind {
                crate::front2::keys::MemberKind::Ctor | crate::front2::keys::MemberKind::Anon => {
                    return Ok((item, args));
                }
                crate::front2::keys::MemberKind::Fn
                    if self.store.impls.contains_key(container) && self.store.fns.contains_key(&item) =>
                {
                    return Ok((item, args));
                }
                crate::front2::keys::MemberKind::Const | crate::front2::keys::MemberKind::Type
                    if self.store.impls.contains_key(container) =>
                {
                    return Ok((item, args));
                }
                crate::front2::keys::MemberKind::Fn | crate::front2::keys::MemberKind::Const
                | crate::front2::keys::MemberKind::Type => {}
            },
            Some(crate::front2::keys::Origin::Item(_)) => return Ok((item, args)),
            None if self.front.keys.library_in(self.front.names, item).is_some() => return Ok((item, args)),
            None => {}
        }
        let r = self.in_world(i, |w| resolve_instance(w, item, args, ground, alloc))??;
        Ok((r.item, r.args))
    }

    fn holds(&self, i: usize, trait_: ItemKey, ty: PTy, ground: &mut PortableTys<'_>) -> Result<bool, ResolveError> {
        self.holds_args(i, trait_, &[ty], ground)
    }

    fn holds_args(&self, i: usize, trait_: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<bool, ResolveError> {
        let alloc = self.store.tys.alloc();
        self.in_world(i, |w| tc::holds(w, trait_, args, ground, alloc))?
    }

    fn adt_drop_impl(&self, i: usize, drop_trait: ItemKey, adt: ItemKey, alloc: Alloc<'_>) -> Result<Option<ItemKey>, ResolveError> {
        self.in_world(i, |w| blaze_typeck::adt_drop_impl(w, drop_trait, adt, alloc))?
    }

    /// As `Front2Program::make_asked`: the fills the instance questions' worlds noted, made
    /// as the body check makes its own (check.rs `make_all`).
    fn make_asked(&mut self, i: usize) -> Result<bool, crate::run::RunError> {
        if let Some(why) = self.internal_bindings.get_mut().refused.take() {
            return Err(crate::run::RunError::Front2(why));
        }
        if let Some(why) = self.export_bindings.get_mut().refused.take() {
            return Err(crate::run::RunError::Front2(why));
        }
        let (Some(&owner), Some(path)) = (
            self.rows.cols.keys().get(i),
            self.rows.cols.paths().get(i).and_then(|&span| self.rows.str(span)),
        ) else {
            return Err(crate::run::RunError::Front2(Front2Refusal::NoHead {
                function: format!("lazy function row {i}").into_boxed_str(),
            }));
        };
        let fills = core::mem::replace(self.asked.get_mut(), Vec::new_in(Global));
        let mut gaps = core::mem::replace(self.asked_gaps.get_mut(), Vec::new_in(Global));
        let function: Box<str> = Box::from(path);
        if fills.is_empty() {
            // Nothing to make: a question the world refused (a refused candidate impl) is the
            // instance's refusal by name, never the bare "no answer" (rule 19); none at all is
            // `Ok(false)`, the caller's refusal as before.
            if gaps.is_empty() {
                return Ok(false);
            }
            gaps.sort_unstable_by_key(|g| std::format!("{g:?}"));
            gaps.dedup_by_key(|g| std::format!("{g:?}"));
            let error = crate::front2::check::CheckFail::Gap { owner, gaps };
            return Err(crate::run::RunError::Front2(crate::front2::program::Front2Refusal::Asked { function, error }));
        }
        // With the program's evaluator, as a body check makes its world's fills (fill.rs
        // `records(true)`): a head these fills make may name a constant (an impl's `type Output
        // = [u32; BUFFER_SIZE]`, chacha20 rng.rs; a parameter `[u8; size_of::<Self>()]` of an
        // integer's method; ruint's `Uint<256, { nlimbs!(256) }>`), and the Reference,
        // "Constant evaluation", "Const context": "Array type length expressions" and "Const
        // generic arguments" are evaluated as a constant item is, reading other constants to
        // any depth. Without it check.rs `eval_len` found no evaluator and every such fill was
        // `ConstFail::Nested` (or an anonymous constant filed as "this caller has no constant
        // evaluator"): the instance refused. Never called inside an evaluation (`const_at` is
        // one seam call with the evaluator taken there), so this is no nested evaluation.
        // A warm-store read-list replay or cross-worker Reveal::All query may ask for a
        // closure/coroutine owner (`Fill::OwnerBody`) that is an unfiled impl/trait member fn
        // or body-local fn on this worker. File its origin before `check::make_all` lowers it
        // so `member_head_want` finds its container instead of failing with `BodyError::NoHead`.
        for fill in fills.iter() {
            if let crate::front2::world_items::Fill::OwnerBody(body_owner) = *fill {
                self.locate(body_owner).map_err(|e| crate::run::RunError::Front2(Front2Refusal::Lazy(e)))?;
            }
        }
        let mut records = Records {
            names: self.front.names,
            keys: &mut self.front.keys,
            index: &self.front.index,
            store: &mut self.store,
            buckets: &mut self.buckets,
            order: BuildOrder::AsAsked,
            consts: Some((&mut self.consts, self.prepared)),
        };
        crate::front2::check::make_all(&mut records, fills, owner)
            .map_err(|error| crate::run::RunError::Front2(crate::front2::program::Front2Refusal::Asked { function, error }))?;
        Ok(true)
    }

    /// Every row has its head in the store or is a ctor: `row` makes no row otherwise.
    fn sig(&self, i: usize) -> Option<FnSig<'_>> {
        let types = self.types();
        let key = *self.rows.cols.keys().get(i)?;
        if let Some(c) = self.store.ctors.get(&key) {
            return Some(c.fn_sig(types));
        }
        let f = self.store.fns.get(&key)?;
        Some(f.fn_sig(self.store.fn_output(key).unwrap_or(f.output), types))
    }

    /// From the fn's row (fill.rs `row`): its written ABI's unwind category (program/head_abi.rs
    /// `BuildAbi`: "C"/"system" nounwind, "Rust"/"rust-call"/"-unwind" not) or
    /// `#[rustc_nounwind]`, as `Front2Program`'s, falling back to the signature when no row is
    /// made yet.
    fn nounwind(&self, key: ItemKey) -> Option<bool> {
        let tabled = self.rows.index_of(key).and_then(|i| self.rows.nounwind_at(i));
        super::seam_rules::nounwind_from(tabled, self.front.names, &self.front.keys, &self.store, key)
    }

    /// From the fn's row. KNOWN FALLBACK, kept until blaze-build's `Adts::fn_attrs` can say
    /// "not tabled": a key with no row answers no attributes. The run loop's builds ask for
    /// `function(i).key`, which has its row, but a body built outside the rows (the const
    /// evaluator's `Records` world, a callee asked before its `check_one`, as `fn_abi` says)
    /// is not proven to have one, so an `expect` here could fail a job that is right. The
    /// end state: `Adts::fn_attrs -> Option<FnAttrs>`, `None` refused by blaze-build by name
    /// for a `Kind::Body` owner that needs attributes such as naked or nounwind.
    fn fn_attrs(&self, key: ItemKey) -> blaze_lir::func::FnAttrs {
        self.rows.index_of(key)
            .and_then(|idx| self.rows.cols.fn_attrs().get(idx).copied())
            .unwrap_or_default()
    }

    /// A row's ABI, else the head's (program/seam_rules.rs `fn_abi`, `Front2Program`'s rule): a
    /// callee the build resolved to before its own `check_one` made its row still has its
    /// signature's ABI.
    fn fn_abi(&self, key: ItemKey) -> Option<Abi> {
        // The ABI of the fn an allocator declaration or same-program export runs, not the
        // declaration's (program.rs `fn_abi`, blaze-build `Adts::abi`).
        let key = crate::front2::alloc_shim::bound(self.front.names, &self.front.index, &self.store, key, self.store.tys.alloc())
            .or_else(|| self.bind_export(None, key).ok().flatten())
            .unwrap_or(key);
        let tabled = self.rows.index_of(key).and_then(|i| self.rows.cols.abis().get(i).copied());
        super::seam_rules::fn_abi(tabled, self.front.names, &self.store, key)
    }

    /// Read a filed row's attribute, or ask the shared rule for the function's signature.
    fn track_caller(&self, key: ItemKey) -> Option<bool> {
        super::seam_rules::track_caller_from(self.front.names, &self.front.keys, &self.store, key, |k| {
            self.rows.track_caller_at(self.rows.index_of(k)?)
        })
    }

    /// From `owner`'s live body (the build asks while it builds that body) by program/
    /// seam_rules.rs `caller_site`: item-relative, the file by its shown path from the names
    /// source (over records, the items record's file row).
    fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        let live = self.live_by_key(owner).ok_or(blaze_build::SiteGap::NotLive { owner })?;
        let anchor_owner = live.made.param_subst.as_ref().map_or(owner, |(orig, _)| *orig);
        let mut cache = self.site_cache.borrow_mut();
        super::seam_rules::caller_site(self.front.names, &self.front.keys, &self.store, anchor_owner, &live.made, expr, Some(&mut cache))
    }

    /// By program/seam_rules.rs `caller_site_at`, for item-relative AIR statement spans.
    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        let (anchor_owner, offset) = match self.live_by_key(owner) {
            Some(live) => {
                let anchor_owner = live.made.param_subst.as_ref().map_or(owner, |(orig, _)| *orig);
                let offset = if live.made.expanded_text.is_some() { 0 } else { offset };
                (anchor_owner, offset)
            }
            None => (self.spec_orig(owner).unwrap_or(owner), offset),
        };
        let mut cache = self.site_cache.borrow_mut();
        super::seam_rules::caller_site_at(self.front.names, &self.front.keys, &self.store, anchor_owner, offset, Some(&mut cache))
    }

    /// By program/seam_rules.rs `def_site`, from `item`'s head and the names source: no body
    /// is read (a `Fn*` method has none).
    fn def_site(&self, item: ItemKey) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> {
        let anchor = self.spec_orig(item).unwrap_or(item);
        let mut cache = self.site_cache.borrow_mut();
        super::seam_rules::def_site(self.front.names, &self.front.keys, &self.store, anchor, Some(&mut cache))
    }

    /// From `owner`'s live body by program/seam_rules.rs `expr_offset`: no file asked, so a
    /// toolchain crate's trap keeps its site.
    fn expr_site(&self, owner: ItemKey, expr: ExprId) -> Option<u32> {
        let live = self.live_by_key(owner)?;
        super::seam_rules::expr_offset(&live.made, expr)
    }

    /// program/seam_rules.rs `source_position`: the item's first byte today and today's text of
    /// its file, from the names source (over records, item_grain.rs `row_now` and `file_now`).
    fn source_position(&self, item: ItemKey, site: u32) -> Result<(u32, u32), crate::seam::PositionGap> {
        let mut cache = self.site_cache.borrow_mut();
        super::seam_rules::source_position(self.front.names, &self.front.keys, &self.store, item, site, Some(&mut cache))
    }

    /// The start [`LazyProgram::decide_start`] decided, when it is a Rust start.
    fn rust_start(&self) -> Option<&crate::front2::start::RustStart> {
        match &self.start {
            Some(crate::front2::start::Entry2::Rust(s)) => Some(s),
            Some(crate::front2::start::Entry2::Hosted(_) | crate::front2::start::Entry2::CMain(_)
                | crate::front2::start::Entry2::Direct(_)) | None => None,
        }
    }

    /// The recipe made with the owner's check (fill.rs `check_one_key`), as
    /// `Front2Program::coroutine_recipe`. `None`: the owner was not checked, or has no such block.
    fn coroutine_recipe(&self, owner: ItemKey, ordinal: u32) -> Option<Result<&blaze_borrow::lower::state_recipe::StateRecipe<Global>, blaze_borrow::lower::Refusal>> {
        crate::front2::coroutine_recipes::find(&self.recipes, owner, ordinal)
    }

    /// Only rows already made: a row is added by `check_one` alone (module docs).
    fn fn_index(&self, key: ItemKey) -> Option<usize> {
        self.rows.index_of(key)
    }

    fn specialized_row(&self, i: usize, args: &[PTy], ground: PTys<'_>) -> Option<usize> {
        let orig = *self.rows.cols.keys().get(i)?;
        self.internal_bindings.borrow().inline_for_rows.get(orig, args, ground, self.store.work_alloc())
    }

    fn specialize_inline_for(&mut self, i: usize, args: &[PTy], ground: PTys<'_>) -> Result<Option<(usize, Option<Checked<'static>>)>, crate::run::RunError> {
        if let Some(existing) = self.specialized_row(i, args, ground) {
            return Ok(Some((existing, None)));
        }
        let Some((spec, checked, callees)) = self
            .with_inline_for_spellings(|program| program.specialize_inline_for_row(i, args, ground))
            .map_err(|e| crate::run::RunError::Front2(Front2Refusal::Lazy(e)))?
        else {
            return Ok(None);
        };
        let (orig_key, spec_row) = (spec.orig, spec.row);
        self.internal_bindings.get_mut().inline_for_rows.insert(
            orig_key, &spec.args, self.store.tys.view(), spec_row, self.store.work_alloc(),
        );
        with alloc = self.alloc { self.inline_for_specs.push(spec); }
        for callee in callees {
            self.bind_internal(orig_key, callee).map_err(crate::run::RunError::Front2)?;
        }
        Ok(Some((spec_row, Some(checked))))
    }

    /// Over the source's questions: compiler_builtins' item rows, then the signatures of the
    /// fns named a routine's symbol (front2/builtins_shim.rs).
    fn soft_float_routines(&self, alloc: blaze_own::Alloc<'_>) -> crate::front2::builtins_shim::Builtins {
        crate::front2::builtins_shim::find(self.front.names, self.export_roots.as_slice(), alloc)
    }

    fn body_reads(&self, i: usize, _checked: &Checked<'static>) -> Option<crate::front2::body_reads::ReadsDigest> {
        self.store.reads.get(*self.rows.cols.keys().get(i)?)
    }

    /// Never: the lazy program checks one body at a time (`check_one`).
    fn check_all(&mut self) -> Result<Vec<Option<Checked<'static>>, Global>, crate::run::RunError> {
        Err(crate::run::RunError::Front2(Front2Refusal::Lazy(LazyRefusal::NotLazyYet { method: "check_all", item: Box::from("the whole program") })))
    }

    fn check_one(&mut self, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, crate::run::RunError> {
        self.check_one_by(key, super::fill::Typer::Check)
    }

    fn head_row(&mut self, key: ItemKey) -> Result<Option<usize>, crate::run::RunError> {
        self.head_row_key(key).map(Some).map_err(|e| crate::run::RunError::Front2(Front2Refusal::Lazy(e)))
    }

    fn done(&mut self, i: usize) {
        self.done_row(i);
    }

    fn intrinsic(&self, key: ItemKey) -> Option<Intrinsic> {
        *self.rows.cols.intrinsics().get(self.rows.index_of(key)?)?
    }

    fn verification_enabled(&self, key: ItemKey) -> Option<parser::VerificationEnabled> {
        crate::front2::consts::item_verification(self.front.names, key)
    }

    fn code_of(&self, i: usize) -> Option<ContentId> {
        let owner = *self.rows.cols.keys().get(i)?;
        Some(crate::front2::consts::item_code_id(self.front.names, owner, self.item_text(i)))
    }

    fn item_text(&self, i: usize) -> Option<&str> {
        let owner = *self.rows.cols.keys().get(i)?;
        let text = match (self.store.locals.head(owner), self.front.keys.library_in(self.front.names, owner)) {
            (Some(local), _) => Some(local.text),
            (None, Some(lib)) => self.front.names.text_of(lib).map(|t| t.text),
            (None, None) => self.store.fns.get(&owner).map(|h| h.text),
        };
        text.filter(|t| !t.is_empty())
    }

    fn impl_header_text(&self, i: usize) -> Option<&str> {
        let owner = *self.rows.cols.keys().get(i)?;
        let container = self.store.fns.get(&owner)?.container?;
        if !self.store.impls.contains_key(&container) {
            return None;
        }
        let header = if let Some(local) = self.store.locals.head(container) {
            crate::front2::type_name::local_impl_header(local.text)
        } else {
            let lib = self.front.keys.library_in(self.front.names, container)?;
            self.front.names.signature_text_of(lib).and_then(|t| t.impl_header)
        };
        header.filter(|h| !h.is_empty())
    }

    // (2) The body's world.

    /// In the first live body's world: selection and the projection step read the impls and
    /// the traits, never a body's own scope (as `Front2Program::normalize`).
    /// With no live body (a found code entry's read list asked again before any check:
    /// run/make_one.rs `verify_instance`), the first row's world (world_items.rs `ctor_world`:
    /// a fn row's module), for the same reason.
    fn normalize(&self, trait_: ItemKey, name: tc::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<Option<PTy>, ResolveError> {
        let i = match self.live.iter().flatten().map(|l| l.row).min().and_then(|row| usize::try_from(row).ok()) {
            Some(i) => i,
            None if !self.rows.is_empty() => 0,
            None => {
                *self.projection_why.borrow_mut() = Some(Box::from("the lazy program holds no row to ask in"));
                return Ok(None);
            }
        };
        let alloc = self.store.tys.alloc();
        let out = self.in_world(i, |w| blaze_typeck::normalize_projection(w, trait_, name, args, ground, alloc))?;
        if !matches!(out, Ok(Some(_))) {
            *self.projection_why.borrow_mut() = Some(crate::front2::program::projection_why(self, trait_, name, args, ground, &out));
        }
        out
    }

    fn last_projection(&self) -> Option<Box<str>> {
        self.projection_why.borrow_mut().take()
    }

    // (3) Lang items.

    fn fn_lang(&self, l: FnLang) -> Option<ItemKey> {
        self.front.index.fn_lang(l).map(checker_of)
    }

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
        if let Some(bump_tr) = self.front.index.lang("blaze_bump_alloc").map(checker_of) {
            let keys = self.in_world(i, |w| tc::drop_with_impls(w, bump_tr, tc::Shape::Adt(adt), alloc))??;
            if !keys.is_empty() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn drop_with_impls<'a>(
        &self,
        i: usize,
        drop_with_trait: ItemKey,
        shape: tc::Shape,
        alloc: Alloc<'a>,
    ) -> Result<crate::guarded::OwnedVec<'a, crate::front2::drop_with::ImplPattern>, ResolveError> {
        let keys = self.in_world(i, |w| tc::drop_with_impls(w, drop_with_trait, shape, alloc))??;
        let tys = self.head_types();
        let mut out = crate::guarded::OwnedVec::with_capacity_in(keys.len(), alloc);
        for &imp in keys.iter() {
            if let Some(h) = self.store.impls.get(&imp) {
                let clauses = self.store.preds.get(&imp).map_or([].as_slice(), |p| p.clauses.as_slice());
                let pat = crate::front2::drop_with::extract_pattern(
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

    fn lang_item(&self, item: LangItem) -> Result<Option<ItemKey>, crate::seam::LangRefusal> {
        // A lang member (`Future::poll`) by the key its container's head files it under
        // (keys.rs `file_asked_key`), filing its `Origin::Member` so `resolve_instance` never sees
        // an unfiled trait method key.
        let names = self.front.names;
        match crate::front2::langs::find(&self.front.index, self.front.resolver, item) {
            Ok(found) => found.map(|lib| self.front.keys.file_asked_key(names, lib))
                .transpose()
                .map_err(|clash| crate::seam::LangRefusal { item, why: clash.reason() }),
            Err(why) => Err(crate::seam::LangRefusal { item, why }),
        }
    }

    fn lang_named(&self, name: &str) -> Option<ItemKey> {
        let names = self.front.names;
        self.front.keys.file_asked_key(names, self.front.index.lang(name)?).ok()
    }

    /// The method `name` of lang trait `trait_` by the key its trait's head files it under
    /// (`Keys::member`), filing `Origin::Member` from the library's member row when the head is
    /// not made yet so `resolve_instance` / `assoc_parent` always recognizes the trait method
    /// (preventing defaulted trait methods like `Drop::drop` from misresolving to themselves).
    fn lang_trait_fn(&self, trait_: LangItem, name: &str) -> Option<ItemKey> {
        let tr = self.made_lang(trait_)?;
        if let Some(filed) = self.front.keys.filed_member(tr, MemberKind::Fn, name) {
            return Some(filed);
        }
        let names = self.front.names;
        let lib = self.front.keys.library_in(names, tr)?;
        let mut declared = false;
        names.each_member_matching(
            lib,
            &mut |kind, mname| {
                if kind == blaze_surface::ItemKind::Function && mname == Some(name) {
                    crate::front2::source::MemberWant::NameOnly
                } else {
                    crate::front2::source::MemberWant::Skip
                }
            },
            &mut |_| declared = true,
        );
        if !declared {
            return None;
        }
        let tr = self.front.keys.item(lib).unwrap_or(tr);
        Some(self.front.keys.member(tr, MemberKind::Fn, name).unwrap_or_else(|_| crate::front2::keys::member_key_of(tr, MemberKind::Fn, name)))
    }

    fn termination_report(&self) -> Option<ItemKey> {
        let lib = self.front.index.lang(crate::front2::test_entry::TERMINATION_LANG)?;
        let tr = checker_of(lib);
        if let Some(filed) = self.front.keys.filed_member(tr, MemberKind::Fn, "report") {
            return Some(filed);
        }
        let mut declared = false;
        self.front.names.each_member_matching(
            lib,
            &mut |kind, mname| {
                if kind == blaze_surface::ItemKind::Function && mname == Some("report") {
                    crate::front2::source::MemberWant::NameOnly
                } else {
                    crate::front2::source::MemberWant::Skip
                }
            },
            &mut |_| declared = true,
        );
        if !declared {
            return None;
        }
        let tr = self.front.keys.item(lib).unwrap_or(tr);
        Some(self.front.keys.member(tr, MemberKind::Fn, "report").unwrap_or_else(|_| crate::front2::keys::member_key_of(tr, MemberKind::Fn, "report")))
    }

    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        self.front.index.lang("format_argument").map(checker_of)
    }

    /// As `Front2Program::fmt_argument_new`: the answer `check_one` asked for the body's
    /// placeholders (fill.rs `fmt_rows`), over the solved names or the records alike.
    fn fmt_argument_new(&self, trait_: tc::FmtTrait) -> Option<ItemKey> {
        crate::front2::fmt_template::argument_new_answered(&self.front.index, self.buckets.as_ref(), trait_)
    }

    // (4) Types and items.

    /// An ADT whose row is not made yet (a type the build met that no checked body's types
    /// named: a field's type grounded at an instance's arguments, a projection normalized at
    /// them) is a NEED, not a refusal: its head is noted for the build's `make_asked`, as a
    /// world's question notes what it found unmade, and the build's `NoAdt` makes it and builds
    /// again (run.rs `asks_again`). Only a key of a struct, an enum or a union is noted (by
    /// `kind_of_key`, the one reading of what a key names): a question about any other key is
    /// no need, and stays unanswered.
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        let Some(a) = self.store.adts.get(&key) else {
            self.head_unmade(key);
            return None;
        };
        // The head store's own table, which holds every head's types: `types()` is a fork of it
        // taken at the last `check_one`, which lacks a row made after (by `make_asked`), and
        // agrees with it on every row made before. Every reader grounds a field's type from
        // `Adt::types` alone (blaze-build `ground`).
        Some(Adt { kind: a.kind, generics: a.generics, variants: &a.variants, fields: &a.fields, types: self.store.tys.view() })
    }

    /// The row's `#[repr(..)]`. No row yet: a NEED, as [`Self::adt`]'s (its head noted for
    /// `make_asked`), answered `Missing`, never a default `repr(Rust)`: a packed, `simd` or
    /// niche-hiding ADT asked before its head would otherwise be laid out by what was asked
    /// first (D194).
    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, blaze_build::layout::Missing> {
        match self.store.adts.get(&key) {
            Some(a) => Ok(a.repr),
            None => Err(self.head_unmade(key)),
        }
    }

    /// The row's valid range; no row yet: `Missing`, its head noted, as [`Self::repr`].
    fn valid_range(&self, key: ItemKey) -> Result<blaze_build::layout::ValidRange, blaze_build::layout::Missing> {
        match self.store.adts.get(&key) {
            Some(a) => Ok(a.valid),
            None => Err(self.head_unmade(key)),
        }
    }

    /// The row's value of the variant; no row yet: `Missing`, its head noted, as
    /// [`Self::repr`] (never `None`, which numbers the variants by index).
    fn discriminant(&self, adt: ItemKey, variant: u32) -> Result<Option<i128>, blaze_build::layout::Missing> {
        match self.store.adts.get(&adt) {
            Some(a) => Ok(usize::try_from(variant).ok().and_then(|i| a.discrs.as_slice().get(i).copied())),
            None => Err(self.head_unmade(adt)),
        }
    }

    fn ctor_of(&self, key: ItemKey) -> Option<(ItemKey, u32)> {
        let adt = self.store.ctors.get(&key)?.adt;
        let variant = self.store.adts.get(&adt)?.variants.iter().position(|v| v.key == key)?;
        Some((adt, u32::try_from(variant).ok()?))
    }

    fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> {
        let filed = crate::front2::rpitit::filed_as(&self.store, opaque);
        self.store.opaques.get(&filed).copied()
    }

    fn opaque_filed(&self, opaque: ItemKey) -> ItemKey {
        crate::front2::rpitit::filed_as(&self.store, opaque)
    }

    fn opaque_head(&mut self, opaque: ItemKey) -> Result<bool, crate::run::RunError> {
        self.ensure_opaque(opaque).map_err(|e| crate::run::RunError::Front2(Front2Refusal::Lazy(e)))
    }

    fn alias_definer(&self, alias: ItemKey) -> Result<ItemKey, crate::front2::tait::DefinerMiss> {
        let names = self.front.names;
        let lib = self.front.keys.library_in(names, alias).ok_or(crate::front2::tait::DefinerMiss::NoLibraryKey)?;
        crate::front2::tait::defining_fn(&self.definers, names, lib).map(crate::front2::keys::checker_of)
    }

    /// The table made for a principal the checked bodies name (fill.rs `body_objects`, a
    /// prefetch) or that a build asked for by name ([`FrontEnd::object_table`]), as
    /// `Front2Program::object_trait`.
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
        use crate::front2::keys::Origin;
        match self.front.keys.origin(method)? {
            Origin::Member { container, kind: MemberKind::Fn, .. } => Some(*container),
            Origin::Member { kind: MemberKind::Const | MemberKind::Type | MemberKind::Ctor | MemberKind::Anon, .. }
            | Origin::Item(_) => None,
        }
    }

    /// fill.rs `object_asked`: `t`'s table from its head and its supertraits' heads, so an
    /// instance's vtable never waits on another body's check (D194).
    fn object_table(&mut self, t: ItemKey) -> Result<bool, crate::run::RunError> {
        self.object_asked(t).map_err(|e| crate::run::RunError::Front2(Front2Refusal::Lazy(e)))
    }

    /// fill.rs `site_heads_asked`: each head enclosing a body-local owner, made before its build
    /// (D194).
    fn site_heads(&mut self, owner: ItemKey) -> Result<(), crate::run::RunError> {
        self.site_heads_asked(owner).map_err(|e| crate::run::RunError::Front2(Front2Refusal::Lazy(e)))
    }

    /// `crate::module::Name`, over the source's questions (module path, name).
    fn item_named(&self, key: ItemKey) -> Option<Box<str>> {
        // The one printer of an item (front2 item_shown.rs, rule 30): a member by its trait's or
        // impl's path (an impl by its header, `<impl Display for Arguments<'_>>`, which this
        // printed as no path before: every fn of an impl), a variant by its enum's.
        self.item_shown(key).path().map(Box::from)
    }

    /// A run leaves nothing out: a fn that does not check is `check_one`'s refusal.
    fn left_out(&self, _key: ItemKey) -> Option<&str> {
        None
    }

    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        Some(self)
    }

    // (5) Literals: of the live body of `owner`.

    fn int_lit(&self, owner: ItemKey, e: ExprId) -> Option<u128> {
        let s = &self.lits_of(owner)?.ints;
        let i = s.binary_search_by_key(&e.0, |(x, _)| x.0).ok()?;
        Some(s.get(i)?.1)
    }

    fn int_pat(&self, owner: ItemKey, p: PatId) -> Option<u128> {
        let s = &self.lits_of(owner)?.int_pats;
        let i = s.binary_search_by_key(&p.0, |(x, _)| x.0).ok()?;
        Some(s.get(i)?.1)
    }

    fn string(&self, owner: ItemKey, e: ExprId) -> Option<&[u8]> {
        let s = &self.lits_of(owner)?.strings;
        let i = s.binary_search_by_key(&e.0, |(x, _)| x.0).ok()?;
        Some(&*s.get(i)?.1)
    }

    fn float_lit(&self, owner: ItemKey, e: ExprId) -> Option<(u64, u32)> {
        let s = &self.lits_of(owner)?.floats;
        let i = s.binary_search_by_key(&e.0, |(x, _)| x.0).ok()?;
        Some(s.get(i)?.1)
    }

    fn float_pat(&self, owner: ItemKey, p: PatId) -> Option<(u64, u32)> {
        let s = &self.lits_of(owner)?.float_pats;
        let i = s.binary_search_by_key(&p.0, |(x, _)| x.0).ok()?;
        Some(s.get(i)?.1)
    }

    fn str_pat(&self, owner: ItemKey, p: PatId) -> Option<&[u8]> {
        let s = &self.lits_of(owner)?.str_pats;
        let i = s.binary_search_by_key(&p.0, |(x, _)| x.0).ok()?;
        Some(&*s.get(i)?.1)
    }

    fn format_template(&self, owner: ItemKey, e: ExprId) -> Option<&[blaze_build::FmtPiece<'_>]> {
        let s = &self.lits_of(owner)?.templates;
        let i = s.binary_search_by_key(&e.0, |(x, _)| x.0).ok()?;
        Some(s.get(i)?.1.pieces())
    }

    // (6) Constants and statics.

    fn const_record(&self, item: ItemKey) -> Option<&DataRecord<Global>> {
        let at = self.const_values.binary_search_by_key(&item, |(k, _)| *k).ok()?;
        Some(&self.const_values.as_slice().get(at)?.1)
    }

    /// As `Front2Program::const_at`: the evaluator the program keeps checks any body and makes
    /// any impl row the value needs.
    fn const_at(&mut self, need: crate::front2::const_at::ConstNeed, from: tc::PTys<'_>, args: &[tc::PTy], build: crate::front2::const_at::BuildFacts<'_>) -> Result<DataRecord<Global>, crate::front2::const_at::ConstAtWhy> {
        let shared = self.shared();
        let refuse = |error: LazyRefusal| {
            crate::front2::const_at::ConstAtWhy::Eval(crate::front2::consts::ConstFail::Eval(
                error.to_string().into_boxed_str(),
            ))
        };
        let can_share = args.is_empty() && self.store.maps.const_proofs.is_none();
        let mut probed_shared = false;
        if let Some(shared) = shared.as_ref().filter(|_| can_share) {
            match need {
                crate::front2::const_at::ConstNeed::Item(item) => {
                    probed_shared = true;
                    if let Some(cached) = shared.get_pure_const(item) {
                        self.locate_record_statics(&cached).map_err(refuse)?;
                        return Ok(cached);
                    }
                }
                crate::front2::const_at::ConstNeed::Block { owner, .. }
                | crate::front2::const_at::ConstNeed::Promoted { owner, .. }
                    if !super::shared::is_body_local(owner) && self.spec_orig(owner).is_none() =>
                {
                    if let Some((_, _, key)) = self.store.fns.get(&owner).and_then(|h| need.in_body(h.text)) {
                        probed_shared = true;
                        if let Some(cached) = shared.get_pure_const(shared_in_body_const_key(key)) {
                            self.locate_record_statics(&cached).map_err(refuse)?;
                            return Ok(cached);
                        }
                    }
                }
                crate::front2::const_at::ConstNeed::Block { .. }
                | crate::front2::const_at::ConstNeed::Promoted { .. } => {}
            }
        }
        // Locate cold constants or cold const-block/promoted owners before evaluating so
        // `self.front.keys` holds their `Origin` even when the caller was read from a cached
        // typed record.
        if self.spec_orig(need.item()).is_none() {
            self.locate(need.item()).map_err(refuse)?;
        }
        if let crate::front2::const_at::ConstNeed::Block { .. } | crate::front2::const_at::ConstNeed::Promoted { .. } = need {
            let owner = need.item();
            if !self.store.fns.contains_key(&owner) && !self.store.fn_gaps.contains_key(&owner) {
                let want = match crate::front2::heads::member_head_want(self.front.names, &self.front.keys, owner) {
                    Some(want) => Some(want),
                    None if self.front.keys.library_in(self.front.names, owner).is_some() => {
                        Some(crate::front2::fill::want_of_key(self.front.names, &self.front.keys, owner)
                            .map_err(|why| refuse(LazyRefusal::Head {
                                item: self.refused_shown(owner),
                                why: why.to_string().into_boxed_str(),
                            }))?)
                    }
                    None => None,
                };
                if let Some(want) = want {
                    self.make_want(want, owner, "const_at (body owner)").map_err(refuse)?;
                }
            }
        }
        let body_need = match need {
            crate::front2::const_at::ConstNeed::Item(_) => None,
            crate::front2::const_at::ConstNeed::Block { .. } | crate::front2::const_at::ConstNeed::Promoted { .. } => {
                let owner = need.item();
                let in_body = self.store.fns.get(&owner).and_then(|h| need.in_body(h.text));
                let Some((owner, root, key)) = in_body else {
                    return Err(crate::front2::const_at::ConstAtWhy::Eval(crate::front2::consts::ConstFail::Body { item: owner, error: BodyError::NoHead(owner) }));
                };
                Some((owner, root, key))
            }
        };
        let share_key = if !can_share {
            None
        } else {
            match body_need {
                None => Some(need.item()),
                Some((owner, _, key)) if !super::shared::is_body_local(owner) && self.spec_orig(owner).is_none() => {
                    Some(shared_in_body_const_key(key))
                }
                Some(_) => None,
            }
        };
        if let Some(cached) = share_key.filter(|_| !probed_shared)
            .and_then(|key| shared.as_ref()?.get_pure_const(key)) {
            self.locate_record_statics(&cached).map_err(refuse)?;
            return Ok(cached);
        }
        // When reusing a cached `PrecheckedBody` without re-running `check_body`, locate any
        // constant or static referenced by `checked` whose `Origin` (e.g. inherent associated
        // const `char::MAX_LEN_UTF8` whose `body_consts` hit `SharedLazyFront::pure_consts`, or
        // a static whose `make_static_value` hit `pure_statics`) is not yet registered in this
        // worker's `front.keys` / `store.statics`.
        let checked_row = body_need.and_then(|(owner, _, _)| {
            let checked_rows = build.checked?;
            let row = self.rows.index_of(owner)?;
            Some((owner, row, checked_rows.get(row)?.as_ref()?))
        });
        if let Some((owner, _, checked)) = checked_row {
            for d in checked.expr_defs.column::<1>() {
                match *d {
                    tc::Def::Const(k) => {
                        if self.front.keys.origin(k).is_none() && self.front.keys.library_in(self.front.names, k).is_none() {
                            self.prepare_local(k, &[owner]);
                            let _ = self.locate(k);
                        }
                        if !self.store.fns.contains_key(&k) && !self.store.fn_gaps.contains_key(&k) {
                            if let Some(want) = crate::front2::heads::member_head_want(self.front.names, &self.front.keys, k) {
                                let _ = self.make_want(want, k, "const_at (prechecked const head)");
                            }
                        }
                    }
                    tc::Def::Static(k, _) => {
                        if !self.store.statics.contains_key(&k) {
                            self.prepare_local(k, &[owner]);
                            if self.locate(k).is_ok() {
                                if let Ok(want) = crate::front2::fill::want_of_key(self.front.names, &self.front.keys, k) {
                                    let _ = self.make_want(want, k, "const_at (prechecked static head)");
                                }
                            }
                        }
                    }
                    tc::Def::Fn(_) | tc::Def::Ctor { .. } | tc::Def::Adt(_) | tc::Def::Trait(_)
                    | tc::Def::TyParam(_) | tc::Def::Prim(_) | tc::Def::SelfTy | tc::Def::Alias(_) => {}
                }
            }
            for d in checked.pat_defs.column::<1>() {
                if let tc::Def::Const(k) = *d {
                    if self.front.keys.origin(k).is_none()
                        && self.front.keys.library_in(self.front.names, k).is_none()
                    {
                        self.prepare_local(k, &[owner]);
                        let _ = self.locate(k);
                    }
                    if !self.store.fns.contains_key(&k) && !self.store.fn_gaps.contains_key(&k) {
                        if let Some(want) = crate::front2::heads::member_head_want(self.front.names, &self.front.keys, k) {
                            let _ = self.make_want(want, k, "const_at (prechecked pat const head)");
                        }
                    }
                }
            }
            for &k in checked.default_fields.column::<2>() {
                if self.front.keys.origin(k).is_none() && self.front.keys.library_in(self.front.names, k).is_none() {
                    self.prepare_local(k, &[owner]);
                    let _ = self.locate(k);
                }
                if !self.store.fns.contains_key(&k) && !self.store.fn_gaps.contains_key(&k) {
                    if let Some(want) = crate::front2::heads::member_head_want(self.front.names, &self.front.keys, k) {
                        let _ = self.make_want(want, k, "const_at (prechecked default field const head)");
                    }
                }
            }
        }
        let prepared = self.prepared;
        let alloc = self.store.tys.alloc();
        let mut records = Records {
            names: self.front.names,
            keys: &mut self.front.keys,
            index: &self.front.index,
            store: &mut self.store,
            buckets: &mut self.buckets,
            order: BuildOrder::AsAsked,
            consts: None,
        };
        let made = match body_need {
            None => self.consts.value_with_args(&mut records, prepared, need.item(), from, args, Some(build), alloc),
            Some((owner, root, key)) => {
                let prechecked = checked_row.and_then(|(_, row, checked)| {
                    let slot = usize::try_from((*self.rows.cols.lives().get(row)?)?).ok()?;
                    let live = self.live.as_slice().get(slot)?.as_ref()?;
                    Some(crate::front2::consts::PrecheckedBody { owner, body: &live.made, checked })
                });
                self.consts.body_value_prechecked(&mut records, prepared, owner, root, key, from, args, Some(build), prechecked, alloc)
            }
        };
        let record = made.map(crate::front2::const_at::data_record).map_err(crate::front2::const_at::ConstAtWhy::Eval)?;
        if let (Some(cache_key), Some(shared)) = (share_key, shared.as_ref()) {
            if !self.record_has_foreign_static(&record) {
                shared.put_pure_const(cache_key, &record);
            }
        }
        Ok(record)
    }

    /// As `Front2Program::const_fn_instance`: the record of the evaluator the program keeps
    /// names the instance of each of its fn words (consts.rs `Consts::fn_instance`), whether the
    /// value was made when its reader's body was checked (`const_record`) or pulled at an
    /// instance's arguments (`const_at`).
    fn const_fn_instance(&self, key: blaze_build::InstanceKey, ground: &mut tc::PortableTys<'_>, scratch: blaze_own::Alloc<'_>) -> Option<blaze_build::Instance> {
        self.consts.fn_instance(key, ground, scratch)
    }

    fn const_vtable_ref(&self, key: blaze_build::vtable::VtableKey, ground: &mut tc::PortableTys<'_>, scratch: blaze_own::Alloc<'_>) -> Option<blaze_build::vtable::VtableRef> {
        self.consts.vtable_ref(key, ground, scratch)
    }

    fn evaluates_at_args(&self) -> bool {
        true
    }

    /// A static a checked body named (fill.rs `body_statics`), as `Front2Program::static_item`.
    fn static_item(&self, key: ItemKey) -> Option<StaticItem> {
        self.statics.kind(key)
    }

    fn foreign_static(&self, key: ItemKey) -> Option<&str> {
        self.statics.foreign(key)
    }

    /// The statics made so far, sorted by key: each one's own data record.
    fn static_records(&self) -> &[(ItemKey, DataRecord<Global>)] {
        &self.statics.values
    }

    fn shared_front(&self) -> Option<crate::front2::program::lazy::SharedLazyFrontHandle> {
        self.shared.borrow().clone()
    }

    fn can_share_resolve(&self, item: ItemKey, resolved: Option<ItemKey>) -> bool {
        if !self.export_override_crates.is_empty() {
            return false;
        }
        let is_program_bound = |key: ItemKey| -> bool {
            if let Some(c) = self.fn_index(key) {
                let Some(f) = self.function(c) else { return true };
                if f.kind == FnKind::Foreign || f.export.is_some() || !f.symbol.is_empty() {
                    return true;
                }
            }
            if self.store.fns.get(&key).is_some_and(|head| head.container.is_none() && !head.has_body) {
                return true;
            }
            false
        };
        if is_program_bound(item) {
            return false;
        }
        if let Some(hit) = resolved {
            if is_program_bound(hit) {
                return false;
            }
            if hit == item {
                // An unfiled key (neither in `keys.origin` nor a top-level library item) must
                // never poison the shared resolve cache with an identity resolution.
                if self.front.keys.origin(item).is_none()
                    && self.front.keys.library_in(self.front.names, item).is_none()
                {
                    return false;
                }
                // A bodiless trait method must never poison the shared resolve cache with an
                // identity resolution (`hit == item`).
                if self.store.fns.get(&item).is_some_and(|head| !head.has_body) {
                    return false;
                }
                // A trait method with a default body (e.g. `core::ops::Drop::drop`) may only
                // share an identity resolution when the trait definition and method head were
                // genuinely loaded in this worker (never an unresolved bypass).
                if let Some(crate::front2::keys::Origin::Member { container, .. }) = self.front.keys.origin(item) {
                    if crate::front2::heads::is_trait_container(self.front.names, &self.front.keys, &self.store, *container)
                        && (self.store.trait_defs.probe(*container).loaded().is_none() || !self.store.fns.contains_key(&item))
                    {
                        return false;
                    }
                }
            }
            if hit != item {
                let is_trait_assoc = matches!(
                    self.front.keys.origin(item),
                    Some(crate::front2::keys::Origin::Member { container, .. })
                        if crate::front2::heads::is_trait_container(self.front.names, &self.front.keys, &self.store, *container)
                );
                if !is_trait_assoc {
                    return false;
                }
            }
        }
        true
    }

    fn set_clock(&mut self, clock: blaze_core::wait::Monotonic) {
        LazyProgram::set_clock(self, clock);
    }

    fn take_check_timings(&mut self) -> crate::seam::CheckTimings {
        LazyProgram::take_check_timings(self)
    }

    fn key_origin(
        &self,
        key: ItemKey,
        alloc: blaze_own::SharedAlloc<'static>,
    ) -> Option<super::shared::SharedKeyOrigin> {
        if self.front.keys.local_kind(key).is_some() || self.spec_orig(key).is_some() {
            return None;
        }
        match self.front.keys.origin(key) {
            Some(crate::front2::keys::Origin::Item(lib)) => {
                if super::shared::is_body_local(key)
                    || lib.is_inner()
                    || crate::front2::keys::checker_of(*lib) != key
                {
                    return None;
                }
                Some(super::shared::SharedKeyOrigin::Item(*lib))
            }
            Some(crate::front2::keys::Origin::Member { container, kind, name }) => {
                if super::shared::is_body_local(*container)
                    || self.front.keys.local_kind(*container).is_some()
                    || self.spec_orig(*container).is_some()
                {
                    return None;
                }
                let container_lib = self.front.keys.library_in(self.front.names, *container)?;
                if container_lib.is_inner() {
                    return None;
                }
                let origin = super::shared::SharedKeyOrigin::member_in(container_lib, *kind, name, alloc);
                origin.matches_key(key).then_some(origin)
            }
            None => {
                if super::shared::is_body_local(key) {
                    return None;
                }
                let lib = self.front.keys.library_in(self.front.names, key)?;
                if lib.is_inner()
                    || crate::front2::keys::checker_of(lib) != key
                {
                    return None;
                }
                Some(super::shared::SharedKeyOrigin::Item(lib))
            }
        }
    }

    fn ensure_key_origin(
        &mut self,
        key: ItemKey,
        origin: &super::shared::SharedKeyOrigin,
    ) -> bool {
        if origin.is_body_local() || !origin.matches_key(key) {
            return false;
        }
        match origin {
            super::shared::SharedKeyOrigin::Item(lib) => {
                if self.front.names.crate_of(*lib).is_none() {
                    return false;
                }
                if self.front.names.kind_of_item(*lib).is_none()
                    && self.front.names.variant_of(*lib).is_none()
                    && self.front.names.member_owner(*lib).is_none()
                {
                    return false;
                }
                self.front.keys.item(*lib).is_ok()
            }
            super::shared::SharedKeyOrigin::Member { container, kind, name } => {
                if self.front.names.crate_of(*container).is_none()
                    || self.front.names.kind_of_item(*container).is_none()
                {
                    return false;
                }
                let Ok(container_ck) = self.front.keys.item(*container) else {
                    return false;
                };
                self.front.keys.member(container_ck, *kind, name.as_str()).is_ok()
            }
        }
    }

    fn has_inline_for(&self, i: usize) -> bool {
        self.live_of(i).is_some_and(|l| !l.made.typeck.inline_fors.is_empty())
    }
}

impl<'n, S: NamesSource<'n>> blaze_build::type_name::TypeNames for LazyProgram<'n, S> {
    fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
        crate::front2::type_name::item_path(self.front.names, &self.front.keys, &self.store, item, out)
    }

    fn assoc_type_name(&self, trait_: ItemKey, name: blaze_typeck::Name, out: &mut dyn FnMut(&str)) -> bool {
        crate::front2::type_name::assoc_type_name(self.front.names, &self.front.keys, trait_, name, out)
    }

    fn variant_name(&self, adt: ItemKey, variant: u32, out: &mut dyn FnMut(&str)) -> bool {
        crate::front2::type_name::variant_name(self.front.names, &self.front.keys, adt, variant, out)
    }

    fn field_name(&self, adt: ItemKey, variant: u32, field: u32, out: &mut dyn FnMut(&str)) -> bool {
        crate::front2::type_name::field_name(self.front.names, &self.front.keys, adt, variant, field, out)
    }
}
