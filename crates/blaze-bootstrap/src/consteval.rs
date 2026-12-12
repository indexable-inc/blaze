//! Offline compile-time constant evaluation (`blaze-consteval`) and checked-body cache for
//! Stage-1 `blaze-bootstrap`.
//!
//! Drives `blaze_consteval::Settle` + `value_of` / `eval_discriminant` over cached checked bodies
//! (`CheckedBodyEntry`), caching evaluated `ConstRecord`s for `World::const_value`,
//! `World::const_holds`, `LayoutFacts::discriminant`, `Adts::const_record`,
//! `Adts::const_fn_instance`, `Adts::const_vtable_ref`, and static data emission.

use blaze_build::layout::{ClosureFacts as BuildClosureFacts, closure_facts};
use blaze_build::vtable::{VtableKey, VtableRef};
use blaze_build::{FnTrait, Instance, InstanceKey, instance_key};
use blaze_consteval::{ConstRecord, Lits, RecordKey};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::{ContentId, Hasher};
use blaze_own::{AString, AVec, Alloc};
use blaze_typeck::zir::TypeckBody;
use blaze_typeck::{
    BodyView, Checked, Expr, ExprId, ItemKey, List, PTy, Pat, PatId, PortableTys, Range,
};
use blaze_zir::body::ZirBody;

use crate::lower::code_id_of;

/// Upper bound on nested constant evaluation dependencies in `Settle`.
pub const MAX_CONST_DEPTH: u32 = 128;

/// Upper bound on total `Settle` driver iterations for one constant evaluation.
pub const MAX_CONST_STEPS: u32 = 2048;

/// Owned literal-spelling table extracted from a body's `ZirBodyView` for `blaze-consteval::Lits`.
pub struct OwnedLits<'a> {
    pub text: AString<'a>,
    pub expr_ids: AVec<'a, ExprId>,
    pub expr_ranges: AVec<'a, Range>,
    pub pat_ids: AVec<'a, PatId>,
    pub pat_ranges: AVec<'a, Range>,
}

impl<'a> OwnedLits<'a> {
    /// Extracts every literal expression and literal pattern spelling in sorted `ExprId`/`PatId`
    /// order so `Lits::expr` / `Lits::pat` binary searches succeed in O(log n).
    pub fn from_body(
        zir: &ZirBody<'_, '_>,
        tc_body: &TypeckBody<'_>,
        alloc: Alloc<'a>,
    ) -> Self {
        let view = zir.view();
        let mut text = AString::new_in(alloc);
        let mut expr_ids = AVec::new_in(alloc);
        let mut expr_ranges = AVec::new_in(alloc);
        let mut pat_ids = AVec::new_in(alloc);
        let mut pat_ranges = AVec::new_in(alloc);

        for (i, expr) in tc_body.exprs.iter().enumerate() {
            if matches!(expr, Expr::Lit(_)) {
                let eid = ExprId(u32::try_from(i).unwrap_or(u32::MAX));
                if let Ok(r) = view.expr_range(eid)
                    && let Ok(lit_text) = view.text_at(r)
                {
                    let start = u32::try_from(text.len()).unwrap_or(u32::MAX);
                    text.push_str(lit_text);
                    let end = u32::try_from(text.len()).unwrap_or(u32::MAX);
                    expr_ids.push(eid);
                    expr_ranges.push(Range { start, end });
                }
            }
        }

        for (i, pat) in tc_body.pats.iter().enumerate() {
            if matches!(pat, Pat::Lit(_) | Pat::NegLit(_)) {
                let pid = PatId(u32::try_from(i).unwrap_or(u32::MAX));
                if let Ok(r) = view.pat_range(pid)
                    && let Ok(lit_text) = view.text_at(r)
                {
                    let start = u32::try_from(text.len()).unwrap_or(u32::MAX);
                    text.push_str(lit_text);
                    let end = u32::try_from(text.len()).unwrap_or(u32::MAX);
                    pat_ids.push(pid);
                    pat_ranges.push(Range { start, end });
                }
            }
        }

        Self { text, expr_ids, expr_ranges, pat_ids, pat_ranges }
    }

    pub fn lend(&self) -> Lits<'_> {
        Lits {
            text: self.text.as_str(),
            exprs: (self.expr_ids.as_slice(), self.expr_ranges.as_slice()),
            pats: (self.pat_ids.as_slice(), self.pat_ranges.as_slice()),
        }
    }
}

/// Generic facts share the owner's portable type table. Each ground argument
/// list selects one split, including both its layout and its three functions.
pub(crate) struct Coroutine<'a> {
    pub env: PTy,
    pub output: PTy,
    pub instances: Map<AVec<'a, PTy>, blaze_build::BuiltCoroutine<Alloc<'a>>, FixedState, Alloc<'a>>,
}

/// Cached lowered + type-checked body for a single `ItemKey` (function, method, `const`, `static`,
/// or anonymous constant). Checked once and shared across monomorphization, closure facts,
/// opaque-type hidden facts, and `blaze-consteval`.
pub struct CheckedBodyEntry<'a> {
    pub text: &'a str,
    pub hash: ContentId,
    pub zir: ZirBody<'a, 'a>,
    pub body_tys: PortableTys<'a>,
    pub tc_body: TypeckBody<'a>,
    pub checked: Checked<'a>,
    pub lits: OwnedLits<'a>,
    /// Precomputed `blaze-build` closure facts `(kind, sig, env)` per closure ordinal in
    /// `capture_tys`, built via `blaze_build::layout::closure_facts`.
    pub build_closures: AVec<'a, Option<(FnTrait, PTy, PTy)>>,
    // Async closures use CLOSURE_BASE + closure ordinal, disjoint from async blocks.
    pub(crate) coroutines: Map<u32, Coroutine<'a>, FixedState, Alloc<'a>>,
    pub capture_tys: PortableTys<'a>,
}

impl<'a> CheckedBodyEntry<'a> {
    pub fn new(
        text: &'a str,
        zir: ZirBody<'a, 'a>,
        body_tys: PortableTys<'a>,
        tc_body: TypeckBody<'a>,
        checked: Checked<'a>,
        generics: u32,
        alloc: Alloc<'a>,
    ) -> Result<Self, blaze_build::BuildError> {
        let mut h = Hasher::new("blaze-bootstrap body text 1");
        h.update(text.as_bytes());
        let hash = h.finish();
        let lits = OwnedLits::from_body(&zir, &tc_body, alloc);

        let closure_count = checked.closures.len();
        let mut build_closures = AVec::with_capacity_in(closure_count, alloc);
        let mut capture_tys = PortableTys::new_in(alloc);
        let bv = tc_body.view(body_tys.view());
        if closure_count > 0 {
            for ord in 0..closure_count {
                let ord_u32 = u32::try_from(ord).unwrap_or(u32::MAX);
                let facts = closure_facts(
                    &bv,
                    &checked,
                    ord_u32,
                    generics,
                    &mut capture_tys,
                    alloc,
                )
                .ok();
                build_closures.push(facts);
            }
        }

        let mut coroutines = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        for (ordinal, _) in blaze_build::coroutines_in(&bv) {
            let (env, output) = blaze_build::coroutine_facts(
                &bv, &checked, ordinal, generics, &mut capture_tys, alloc,
            )?;
            coroutines.insert(ordinal, Coroutine {
                env, output,
                instances: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            });
        }

        Ok(Self {
            text,
            hash,
            zir,
            body_tys,
            tc_body,
            checked,
            lits,
            build_closures,
            coroutines,
            capture_tys,
        })
    }

    pub fn body_view(&self) -> BodyView<'_> {
        self.tc_body.view(self.body_tys.view())
    }

    pub fn build_closure_facts(&self, ordinal: u32) -> Option<BuildClosureFacts<'_>> {
        let (kind, sig, env) = self.build_closures.get(ordinal as usize).copied().flatten()?;
        Some(BuildClosureFacts {
            types: self.capture_tys.view(),
            kind,
            sig,
            env,
        })
    }
}

/// Evaluated constant/static record store shared between `World`, `ConstWorld`, `LayoutFacts`,
/// `Adts`, and `codegen`.
pub struct ConstStore<'a> {
    alloc: Alloc<'a>,
    /// Evaluated `ConstRecord`s keyed by `RecordKey::of(instance_key)`.
    pub records: Map<RecordKey, ConstRecord<Alloc<'a>>, FixedState, Alloc<'a>>,
    /// Evaluated scalar `u64` values for non-generic integer constants (`World::const_value`).
    pub scalar_u64: Map<ItemKey, u64, FixedState, Alloc<'a>>,
    /// Evaluated `bool` values for `where const` conditions keyed by `RecordKey`.
    pub const_bools: Map<RecordKey, bool, FixedState, Alloc<'a>>,
    /// Evaluated explicit enum variant discriminants `(adt_key, variant_idx) -> i128`.
    pub discriminants: Map<(ItemKey, u32), i128, FixedState, Alloc<'a>>,
    /// Synthetic anonymous const item key for each explicit enum discriminant `(adt, variant)`.
    pub explicit_discr_items: Map<(ItemKey, u32), ItemKey, FixedState, Alloc<'a>>,
    /// Function instances referenced by `DataTarget::Fn` relocations inside evaluated constants.
    pub fn_instances: Map<InstanceKey, Instance, FixedState, Alloc<'a>>,
    /// Vtable references referenced by `DataTarget::Vtable` relocations inside evaluated constants.
    pub vtable_refs: Map<VtableKey, VtableRef, FixedState, Alloc<'a>>,
}

impl<'a> ConstStore<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            records: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            scalar_u64: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            const_bools: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) }),
            discriminants: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            explicit_discr_items: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            fn_instances: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) }),
            vtable_refs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) }),
        }
    }

    /// Computes the canonical `RecordKey` for `(item, args)` over `ground`.
    pub fn key_of(
        item: ItemKey,
        args: List,
        ground: &PortableTys<'_>,
        scratch: Alloc<'_>,
    ) -> Option<RecordKey> {
        let ikey = instance_key(code_id_of(item), args, ground.view(), scratch).ok()?;
        Some(RecordKey::of(ikey))
    }

    /// Inserts an evaluated `ConstRecord`, indexing its fn instances, vtable refs, and scalar value.
    pub fn insert_record(&mut self, item: ItemKey, is_non_generic: bool, rec: ConstRecord<Alloc<'a>>) {
        let key = rec.key;
        for f in rec.fns.iter() {
            self.fn_instances.insert(f.key, f.instance);
        }
        for v in rec.vtables.iter() {
            self.vtable_refs.insert(v.key, v.vtable);
        }
        if is_non_generic && let Some(val) = decode_scalar_u64(&rec) {
            self.scalar_u64.insert(item, val);
        }
        if let Some(b) = decode_scalar_bool(&rec) {
            self.const_bools.insert(key, b);
        }
        self.records.insert(key, rec);
    }

    /// Looks up a previously evaluated record by `(item, args)` over `ground`.
    pub fn record_of_args(
        &self,
        item: ItemKey,
        args: &[PTy],
        ground: &PortableTys<'_>,
    ) -> Option<&ConstRecord<Alloc<'a>>> {
        let mut scratch_tys = ground.fork_in(self.alloc).ok()?;
        let list = scratch_tys.intern_list(args).ok()?;
        let key = Self::key_of(item, list, &scratch_tys, self.alloc)?;
        self.records.get(&key)
    }

    /// Looks up a previously evaluated non-generic record by `item` (empty args).
    pub fn record_of_item(
        &self,
        item: ItemKey,
        ground: &PortableTys<'_>,
    ) -> Option<&ConstRecord<Alloc<'a>>> {
        let key = Self::key_of(item, List::EMPTY, ground, self.alloc)?;
        self.records.get(&key)
    }
}

/// Decodes an integer scalar (1, 2, 4, or 8 bytes, no relocations) from a `ConstRecord`.
pub fn decode_scalar_u64<A: core::alloc::Allocator>(rec: &ConstRecord<A>) -> Option<u64> {
    let root = rec.data.allocs.first()?;
    if !root.relocs.is_empty() {
        return None;
    }
    let bytes = root.bytes.as_slice();
    match bytes.len() {
        1 => Some(u64::from(bytes[0])),
        2 => Some(u64::from(u16::from_le_bytes([bytes[0], bytes[1]]))),
        4 => Some(u64::from(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))),
        8 => Some(u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ])),
        _ => None,
    }
}

/// Decodes a `bool` scalar (1 byte `0` or `1`, no relocations) from a `ConstRecord`.
pub fn decode_scalar_bool<A: core::alloc::Allocator>(rec: &ConstRecord<A>) -> Option<bool> {
    let root = rec.data.allocs.first()?;
    if !root.relocs.is_empty() {
        return None;
    }
    match root.bytes.as_slice() {
        [0] => Some(false),
        [1] => Some(true),
        _ => None,
    }
}
