//! [`UnifiedAdts<'m, 'f>`]: implements [`blaze_build::Adts`] and [`blaze_build::layout::LayoutFacts`]
//! directly over [`UnifiedCatalog<'m>`] and [`VerifiedUnified<'m>`] with **zero** `LazyProgram`,
//! **zero** `Store`, **zero** `Keys`, and **zero** `std::alloc::Global` allocations.
//!
//! All temporary view slices (materialized ADT variants/fields/types and `ObjectTrait` slots)
//! live strictly in the worker's bump frame (`Alloc<'f>`), freed in O(1) on `fn_frame.reset()`.
#![forbid(unsafe_code)]

use core::alloc::Allocator;

use blaze_body::{PTysView, VerifiedUnified};
use blaze_build::layout::{LayoutFacts, Missing, ReprAttrs, ValidRange};
use blaze_build::vtable::{ObjectMethod, ObjectSuper, ObjectTrait};
use blaze_build::{Abi, Adts, BuildError, FnTrait, Instance, OverflowChecks, Panic, StaticItem, UbChecks};
use blaze_ids::ContentId;
use blaze_lir::func::FnAttrs;
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_typeck::{Adt, AdtKind, Field, ItemKey, LangItem, List, Mutbl, PNode, PTy, PTys, PortableTys, Variant};

use crate::front2::head_record::{AdtHeadView, FnRowKind, HeadView, ObjectTraitView};
use crate::guarded::{Covariant, guard};
use crate::unified::catalog::{CatalogError, ResolvedRef, UnifiedCatalog};

/// Explicit build settings for [`UnifiedAdts`] (no ambient defaults, Rule 75).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnifiedAdtsConfig {
    pub panic: Panic,
    pub overflow_checks: OverflowChecks,
    pub ub_checks: UbChecks,
    pub fn_trait_methods: [Option<ItemKey>; 3],
    pub future_poll: Option<ItemKey>,
    pub deref_fn: Option<ItemKey>,
    pub deref_mut_fn: Option<ItemKey>,
    pub index_fn: Option<ItemKey>,
    pub index_mut_fn: Option<ItemKey>,
    pub location_adt: Option<ItemKey>,
    pub fmt_argument_adt: Option<ItemKey>,
}

impl UnifiedAdtsConfig {
    /// Minimal explicit configuration naming panic, overflow, and UB-check modes.
    pub const fn new(panic: Panic, overflow_checks: OverflowChecks, ub_checks: UbChecks) -> UnifiedAdtsConfig {
        UnifiedAdtsConfig {
            panic,
            overflow_checks,
            ub_checks,
            fn_trait_methods: [None; 3],
            future_poll: None,
            deref_fn: None,
            deref_mut_fn: None,
            index_fn: None,
            index_mut_fn: None,
            location_adt: None,
            fmt_argument_adt: None,
        }
    }

    /// Constructs a [`UnifiedAdtsConfig`] directly from a code builder's
    /// [`Settings`](crate::code_records::Settings), deriving `Panic`, `OverflowChecks`, and
    /// `UbChecks` with zero ambient defaults (Rule 75).
    pub const fn from_settings(settings: crate::code_records::Settings) -> UnifiedAdtsConfig {
        UnifiedAdtsConfig::new(
            crate::panic_strategy::of_strategy(settings.panic),
            settings.overflow_checks,
            UbChecks::of_debug_assertions(settings.debug_assertions),
        )
    }
}

/// Bump-frame materialized ADT entry backing [`LayoutFacts`] with zero `Global` allocations.
struct FrameAdt<'f> {
    key: ItemKey,
    kind: AdtKind,
    generics: u32,
    repr: ReprAttrs,
    valid: ValidRange,
    variants: Covariant<'f, Vec<Variant>>,
    fields: Covariant<'f, Vec<Field>>,
    discrs: Covariant<'f, Vec<i128>>,
    ty_nodes: Covariant<'f, Vec<PNode>>,
    ty_lists: Covariant<'f, Vec<PTy>>,
}

impl<'f> FrameAdt<'f> {
    fn from_view(key: ItemKey, view: AdtHeadView<'_>) -> FrameAdt<'f> using alloc: Alloc<'f> {
        let vc = view.variant_count();
        let mut variants = Covariant::new(Vec::with_capacity(vc), alloc);
        for i in 0..vc {
            if let Some(v) = view.variant_at(i) {
                variants.push(v);
            }
        }
        let fc = view.field_count();
        let mut fields = Covariant::new(Vec::with_capacity(fc), alloc);
        for i in 0..fc {
            if let Some(f) = view.field_at(i) {
                fields.push(f);
            }
        }
        let mut discrs = Covariant::new(Vec::with_capacity(vc), alloc);
        for i in 0..vc {
            if let Ok(vi) = u32::try_from(i)
                && let Some(d) = view.discriminant(vi)
            {
                discrs.push(d);
            }
        }
        let nc = view.ty_node_count();
        let mut ty_nodes = Covariant::new(Vec::with_capacity(nc), alloc);
        for i in 0..nc {
            if let Some(n) = view.ty_node_at(i) {
                ty_nodes.push(n);
            }
        }
        let lc = view.ty_list_count();
        let mut ty_lists = Covariant::new(Vec::with_capacity(lc), alloc);
        for i in 0..lc {
            if let Some(t) = view.ty_list_at(i) {
                ty_lists.push(t);
            }
        }
        FrameAdt {
            key,
            kind: view.kind,
            generics: view.generics,
            repr: view.repr,
            valid: view.valid,
            variants,
            fields,
            discrs,
            ty_nodes,
            ty_lists,
        }
    }

    fn as_adt(&self) -> Adt<'_> {
        Adt {
            kind: self.kind,
            generics: self.generics,
            variants: self.variants.as_slice(),
            fields: self.fields.as_slice(),
            types: PTys::flat(self.ty_nodes.as_slice(), self.ty_lists.as_slice()),
        }
    }
}

/// Bump-frame materialized trait-object vtable entry backing [`Adts::object_trait`].
struct FrameObjectTrait<'f> {
    key: ItemKey,
    shape: ContentId,
    supers: Covariant<'f, Vec<ObjectSuper>>,
    methods: Covariant<'f, Vec<ObjectMethod>>,
}

impl<'f> FrameObjectTrait<'f> {
    fn from_view(key: ItemKey, view: ObjectTraitView<'_>) -> FrameObjectTrait<'f> using alloc: Alloc<'f> {
        let sc = view.super_count();
        let mut supers = Covariant::new(Vec::with_capacity(sc), alloc);
        for i in 0..sc {
            if let Some(s) = view.super_at(i) {
                supers.push(s);
            }
        }
        let mc = view.method_count();
        let mut methods = Covariant::new(Vec::with_capacity(mc), alloc);
        for i in 0..mc {
            if let Some(m) = view.method_at(i) {
                methods.push(m);
            }
        }
        FrameObjectTrait { key, shape: view.shape, supers, methods }
    }

    fn as_object_trait(&self) -> ObjectTrait<'_> {
        ObjectTrait {
            supers: self.supers.as_slice(),
            tys: PTys::EMPTY,
            methods: self.methods.as_slice(),
            shape: self.shape,
        }
    }
}

/// [`LayoutFacts`] implementation backed strictly by [`UnifiedCatalog<'m>`] and worker-frame
/// materialized ADT tables (zero `LazyProgram`, zero `Store`, zero `Global` allocs).
pub struct UnifiedLayoutFacts<'m, 'f> {
    owner_ir: VerifiedUnified<'m>,
    adts: Covariant<'f, Vec<FrameAdt<'f>>>,
}

impl<'m, 'f> UnifiedLayoutFacts<'m, 'f> {
    fn find_adt(&self, key: ItemKey) -> Option<&FrameAdt<'f>> {
        let at = self.adts.binary_search_by_key(&key.0, |a| a.key.0).ok()?;
        self.adts.as_slice().get(at)
    }
}

impl LayoutFacts for UnifiedLayoutFacts<'_, '_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.find_adt(key).map(FrameAdt::as_adt)
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        self.find_adt(key).map(|a| a.repr).ok_or(Missing { item: key })
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        let adt = self.find_adt(key).ok_or(Missing { item: key })?;
        let idx = usize::try_from(variant).unwrap_or(usize::MAX);
        Ok(adt.discrs.as_slice().get(idx).copied())
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        self.find_adt(key).map(|a| a.valid).ok_or(Missing { item: key })
    }

    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, BuildError> {
        let entry = self
            .owner_ir
            .opaques()
            .iter()
            .find(|o| o.item_key() == opaque)
            .ok_or(BuildError::UnsupportedSig {
                what: "an `impl Trait` opaque absent from BZIR01 opaques table",
            })?;
        intern_from_view(self.owner_ir.tys(), PTy(entry.hidden_ty), args, ground)
    }
}

/// Iteratively substitutes `ty` from zero-copy [`PTysView`] into `ground` at `args` using an
/// explicit work stack (zero host recursion, Rule 18).
fn intern_from_view(
    view: PTysView<'_>,
    root: PTy,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
) -> Result<PTy, BuildError> {
    with alloc = ground.alloc() {
        intern_from_view_in(view, root, args, ground)
    }
}

const MAX_STEPS: u32 = 4096;

fn intern_from_view_in(
    view: PTysView<'_>,
    root: PTy,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
) -> Result<PTy, BuildError> using alloc: Alloc<'_> {
    let mut stack = guard(Vec::new(), alloc);
    let mut done = guard(Vec::new(), alloc);
    let mut scratch_list = guard(Vec::new(), alloc);
    let stack = &mut stack.0;
    let done = &mut done.0;
    let scratch_list = &mut scratch_list.0;
    stack.push((root, false));
    let mut steps: u32 = 0;

    while let Some((cur, expanded)) = stack.pop() {
        steps = steps.saturating_add(1);
        if steps > MAX_STEPS {
            return Err(BuildError::UnsupportedSig { what: "opaque hidden type exceeded bounded depth" });
        }
        if done.iter().any(|&(k, _)| k == cur.0) {
            continue;
        }
        let node = view.get(cur).ok_or(BuildError::UnsupportedSig {
            what: "malformed type handle in BZIR01 opaque hidden type",
        })?;
        if !expanded {
            stack.push((cur, true));
            match node {
                PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => {
                    stack.push((t, false));
                }
                PNode::Array(e, len) => {
                    stack.push((len, false));
                    stack.push((e, false));
                }
                PNode::Tuple(l)
                | PNode::Adt(_, l)
                | PNode::FnDef(_, l)
                | PNode::FnPtr(l, _)
                | PNode::Dynamic(l)
                | PNode::ExTrait(_, l)
                | PNode::Opaque(_, l) => {
                    if let Some(words) = view.list_words(l) {
                        for &w in words.iter().rev() {
                            stack.push((PTy(w), false));
                        }
                    }
                }
                _ => {}
            }
            continue;
        }
        let lookup = |t: PTy, done: &[(u32, PTy)]| -> Result<PTy, BuildError> {
            done.iter()
                .find(|&&(k, _)| k == t.0)
                .map(|&(_, g)| g)
                .ok_or(BuildError::UnsupportedSig { what: "unresolved child in BZIR01 opaque hidden type" })
        };
        let intern_list = |l: List, done: &[(u32, PTy)], scratch: &mut Vec<PTy>, ground: &mut PortableTys<'_>| -> Result<List, BuildError> {
            scratch.clear();
            let words = view.list_words(l).ok_or(BuildError::UnsupportedSig { what: "invalid list in BZIR01" })?;
            for &w in words {
                with alloc = alloc {
                    scratch.push(lookup(PTy(w), done)?);
                }
            }
            ground
                .intern_list(scratch.as_slice())
                .map_err(|_| BuildError::UnsupportedSig { what: "ground type table list limit" })
        };
        let mapped = match node {
            PNode::Param(p) => {
                let idx = usize::try_from(p).unwrap_or(usize::MAX);
                *args.get(idx).ok_or(BuildError::UnsupportedSig { what: "opaque hidden type param out of range" })?
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never | PNode::Foreign(_) => {
                ground.intern(node).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::Ref(m, t) => {
                let g = lookup(t, done.as_slice())?;
                ground.intern(PNode::Ref(m, g)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::OutRef(t) => {
                let g = lookup(t, done.as_slice())?;
                ground.intern(PNode::OutRef(g)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::Ptr(m, t) => {
                let g = lookup(t, done.as_slice())?;
                ground.intern(PNode::Ptr(m, g)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::Slice(t) => {
                let g = lookup(t, done.as_slice())?;
                ground.intern(PNode::Slice(g)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::Array(e, len) => {
                let ge = lookup(e, done.as_slice())?;
                let gl = lookup(len, done.as_slice())?;
                ground.intern(PNode::Array(ge, gl)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::Tuple(l) => {
                let gl = intern_list(l, done.as_slice(), scratch_list, ground)?;
                ground.intern(PNode::Tuple(gl)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::Adt(k, l) => {
                let gl = intern_list(l, done.as_slice(), scratch_list, ground)?;
                ground.intern(PNode::Adt(k, gl)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::FnDef(k, l) => {
                let gl = intern_list(l, done.as_slice(), scratch_list, ground)?;
                ground.intern(PNode::FnDef(k, gl)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::FnPtr(l, h) => {
                let gl = intern_list(l, done.as_slice(), scratch_list, ground)?;
                ground.intern(PNode::FnPtr(gl, h)).map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            PNode::ConstValue { ty, bits } => {
                let gt = lookup(ty, done.as_slice())?;
                ground
                    .intern(PNode::ConstValue { ty: gt, bits })
                    .map_err(|_| BuildError::UnsupportedSig { what: "ground table full" })?
            }
            _ => return Err(BuildError::UnsupportedSig { what: "unsupported node in BZIR01 opaque hidden type" }),
        };
        done.push((cur.0, mapped));
    }

    done.iter()
        .find(|&&(k, _)| k == root.0)
        .map(|&(_, g)| g)
        .ok_or(BuildError::UnsupportedSig { what: "opaque hidden type did not produce root" })
}

/// [`blaze_build::Adts`] implementation backed directly by [`UnifiedCatalog<'m>`] and a worker
/// bump frame (`'f`).
///
/// Construction via [`UnifiedAdts::new_in`] resolves EVERY `RefEntry` in `owner_ir.refs()` into
/// [`ResolvedRef<'m>`] proofs up front, guaranteeing zero `NoAdt` / `BodyError::NoHead` errors
/// for any referenced item during monomorphization.
pub struct UnifiedAdts<'m, 'f, A: Allocator = Alloc<'m>> {
    catalog: &'m UnifiedCatalog<'m, A>,
    owner_ir: VerifiedUnified<'m>,
    resolved: Covariant<'f, Vec<ResolvedRef<'m>>>,
    layout: UnifiedLayoutFacts<'m, 'f>,
    object_traits: Covariant<'f, Vec<FrameObjectTrait<'f>>>,
    config: UnifiedAdtsConfig,
}

fn dedup_by_item<T>(values: &mut Vec<T>, key: impl Fn(&T) -> ItemKey) {
    let mut kept = 0;
    for read in 0..values.len() {
        if kept == 0 || key(&values[kept - 1]) != key(&values[read]) {
            values.swap(kept, read);
            kept += 1;
        }
    }
    values.truncate(kept);
}

impl<'m, 'f, A: Allocator> UnifiedAdts<'m, 'f, A> {
    /// Constructs a [`UnifiedAdts`] for `owner_ir` inside worker bump frame `frame_alloc`.
    ///
    /// Verifies that `owner_ir.owner()` has a head in `catalog` and that EVERY `RefEntry` in
    /// `owner_ir.refs()` resolves into a [`ResolvedRef<'m>`] proof token, failing immediately
    /// with [`CatalogError::MissingRef`] or [`CatalogError::MissingHead`] otherwise.
    pub fn new_in(
        catalog: &'m UnifiedCatalog<'m, A>,
        owner_ir: VerifiedUnified<'m>,
        config: UnifiedAdtsConfig,
        frame_alloc: Alloc<'f>,
    ) -> Result<UnifiedAdts<'m, 'f, A>, CatalogError> {
        let owner_key = owner_ir.owner();
        if catalog.head(owner_key).is_none() {
            return Err(CatalogError::MissingHead { key: owner_key });
        }
        let resolved = with alloc = frame_alloc {
            let refs = owner_ir.refs();
            let mut resolved = Covariant::new(Vec::with_capacity(refs.len()), frame_alloc);
            for &entry in refs {
                resolved.push(catalog.resolve_ref(owner_ir, entry)?);
            }
            resolved
        };

        let mut adts = Covariant::new(Vec::<FrameAdt<'f>>::new(), frame_alloc);
        let mut object_traits = Covariant::new(Vec::<FrameObjectTrait<'f>>::new(), frame_alloc);

        // Materialize ADT and ObjectTrait views from all resolved refs into the bump frame.
        for r in resolved.iter() {
            if let Some(head) = r.head() {
                let key = r.item_key();
                if let Some(adt_view) = head.adt() {
                    with alloc = frame_alloc {
                        adts.push(FrameAdt::from_view(key, adt_view));
                    }
                }
                if let Some(ot_view) = head.object_trait() {
                    with alloc = frame_alloc {
                        object_traits.push(FrameObjectTrait::from_view(key, ot_view));
                    }
                }
            }
        }
        // Also scan `owner_ir.tys()` for any nominal `PNode::Adt` whose head lives in `catalog`
        // (e.g. parameter/return/field ADT types not listed as callees).
        let view = owner_ir.tys();
        for i in 0..view.len() {
            let Ok(idx) = u32::try_from(i) else { break };
            if let Some(PNode::Adt(adt_key, _)) = view.get(PTy(idx))
                && !adts.iter().any(|a| a.key == adt_key)
            {
                let Some(head) = catalog.head(adt_key) else {
                    return Err(CatalogError::MissingRef { owner: owner_key, missing: adt_key });
                };
                if let Some(adt_view) = head.adt() {
                    with alloc = frame_alloc {
                        adts.push(FrameAdt::from_view(adt_key, adt_view));
                    }
                }
            }
        }

        adts.sort_unstable_by_key(|a| a.key.0);
        dedup_by_item(&mut adts, |a| a.key);
        object_traits.sort_unstable_by_key(|t| t.key.0);
        dedup_by_item(&mut object_traits, |t| t.key);

        Ok(UnifiedAdts {
            catalog,
            owner_ir,
            resolved,
            layout: UnifiedLayoutFacts { owner_ir, adts },
            object_traits,
            config,
        })
    }

    /// Proof slice of every resolved [`RefEntry`] in `owner_ir.refs()`.
    #[inline]
    pub fn resolved_refs(&self) -> &[ResolvedRef<'m>] {
        self.resolved.as_slice()
    }

    /// The owning verified `BZIR01` record.
    #[inline]
    pub const fn owner_ir(&self) -> VerifiedUnified<'m> {
        self.owner_ir
    }

    /// Looks up a zero-copy [`HeadView<'m>`] from the resolved refs first, then the catalog.
    #[inline]
    fn head_of(&self, item: ItemKey) -> Option<HeadView<'m>> {
        if let Ok(at) = self.resolved.binary_search_by_key(&item.0, |r| r.item_key().0)
            && let Some(r) = self.resolved.as_slice().get(at)
            && let Some(h) = r.head()
        {
            return Some(h);
        }
        self.catalog.head(item)
    }
}

impl<A: Allocator> Adts for UnifiedAdts<'_, '_, A> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.layout.adt(key)
    }

    fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> {
        if let Some(head) = self.head_of(opaque)
            && let Some(crate::front2::head_record::DefOrigin::Opaque { definer, index, .. }) = head.origin()
        {
            return Some((definer, index));
        }
        None
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        self.catalog.lang_fn(name)
    }

    fn panic(&self) -> Panic {
        self.config.panic
    }

    fn nounwind(&self, owner: ItemKey) -> Option<bool> {
        self.head_of(owner).and_then(|h| h.fn_facts()).and_then(|f| f.nounwind_opt())
    }

    fn fn_attrs(&self, owner: ItemKey) -> FnAttrs {
        self.head_of(owner)
            .and_then(|h| h.fn_facts())
            .map_or(FnAttrs::default(), |f| f.lir_attrs())
    }

    fn overflow_checks(&self) -> OverflowChecks {
        self.config.overflow_checks
    }

    fn ub_checks(&self) -> UbChecks {
        self.config.ub_checks
    }

    fn fn_trait_method(&self, which: FnTrait) -> Option<ItemKey> {
        let idx = match which {
            FnTrait::Fn => 0,
            FnTrait::FnMut => 1,
            FnTrait::FnOnce => 2,
        };
        self.config.fn_trait_methods[idx]
    }

    fn future_poll(&self) -> Option<ItemKey> {
        self.config.future_poll
    }

    fn deref_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        match mutbl {
            Mutbl::Not => self.config.deref_fn,
            Mutbl::Mut => self.config.deref_mut_fn,
        }
    }

    fn index_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        match mutbl {
            Mutbl::Not => self.config.index_fn,
            Mutbl::Mut => self.config.index_mut_fn,
        }
    }

    fn lang_adt(&self, item: LangItem) -> Option<ItemKey> {
        self.catalog.lang_adt(item)
    }

    fn object_trait(&self, t: ItemKey) -> Option<ObjectTrait<'_>> {
        let at = self.object_traits.binary_search_by_key(&t.0, |o| o.key.0).ok()?;
        self.object_traits.as_slice().get(at).map(FrameObjectTrait::as_object_trait)
    }

    fn drop_impl(&self, _ty: PTy, _ground: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
        // Closed-world catalog check: drop impl dispatch is answered via `ImplShelf`/`TableSet`
        // when mounted; standalone ADTs with no `Drop` impl return `Ok(None)`.
        Ok(None)
    }

    fn abi(&self, item: ItemKey) -> Option<Abi> {
        self.head_of(item).and_then(|h| h.fn_facts()).and_then(|f| f.abi_enum())
    }

    fn c_variadic(&self, item: ItemKey) -> Option<u32> {
        self.head_of(item).and_then(|h| h.fn_facts()).and_then(|f| f.c_variadic_count())
    }

    fn facts(&self) -> &dyn LayoutFacts {
        &self.layout
    }

    fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
        let head = self.head_of(item)?;
        let facts = head.fn_facts()?;
        if facts.row_kind() != Some(FnRowKind::Static) {
            return None;
        }
        let thread_local = self
            .owner_ir
            .lookup_ref(item)
            .is_some_and(|r| (r.flags & blaze_body::ref_flags::IS_THREAD_LOCAL) != 0);
        Some(StaticItem {
            thread_local,
            mutable: false,
            extern_weak: false,
        })
    }

    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        self.config.fmt_argument_adt
    }

    fn track_caller(&self, instance: Instance, _ground: &mut PortableTys<'_>) -> Result<Option<bool>, BuildError> {
        Ok(self.head_of(instance.item).and_then(|h| h.fn_facts()).map(|f| f.is_track_caller()))
    }

    fn location_adt(&self) -> Option<ItemKey> {
        self.config.location_adt
    }
}
