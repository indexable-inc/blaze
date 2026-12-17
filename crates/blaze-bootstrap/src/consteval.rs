//! Offline compile-time constant evaluation (`blaze-consteval`) and checked-body cache for
//! Stage-1 `blaze-bootstrap`.
//!
//! Drives `blaze_consteval::Settle` + `value_of` / `eval_discriminant` over cached checked bodies
//! (`CheckedBodyEntry`), caching evaluated `ConstRecord`s for `World::const_value`,
//! `World::const_holds`, `LayoutFacts::discriminant`, `Adts::const_record`,
//! `Adts::const_fn_instance`, `Adts::const_vtable_ref`, and static data emission.

use blaze_build::layout::{ClosureFacts as BuildClosureFacts, closure_facts};
use blaze_build::vtable::{VtableKey, VtableRef};
use blaze_build::{BuildError, FnTrait, Instance, InstanceKey, instance_key};
use blaze_consteval::{ConstRecord, Lits, RecordKey};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::ContentId;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith};
use blaze_typeck::zir::{Guarded, TypeckBody};
use blaze_typeck::{
    BodyView, Checked, Expr, ExprId, ItemKey, List, PTy, Pat, PatId, PortableTys, Range,
};
use blaze_zir::body::ZirBody;

use crate::front::arguments::Overlay;
use crate::guarded::Buffer;
use crate::lower::item_symbol_id;

/// Upper bound on nested constant evaluation dependencies in `Settle`.
pub const MAX_CONST_DEPTH: u32 = 128;

/// Upper bound on total `Settle` driver iterations for one constant evaluation.
pub const MAX_CONST_STEPS: u32 = 2048;

/// Owned literal-spelling table extracted from a body's `ZirBodyView` for `blaze-consteval::Lits`.
pub struct OwnedLits<'a> {
    alloc: Alloc<'a>,
    text: String,
    expr_ids: Vec<ExprId>,
    expr_ranges: Vec<Range>,
    pat_ids: Vec<PatId>,
    pat_ranges: Vec<Range>,
}

impl Drop for OwnedLits<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.text, String::new()).drop_with(self.alloc);
        with alloc = self.alloc {
            self.expr_ids.clear_and_free();
            self.expr_ranges.clear_and_free();
            self.pat_ids.clear_and_free();
            self.pat_ranges.clear_and_free();
        }
    }
}

impl<'a> OwnedLits<'a> {
    fn empty(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            text: String::new(),
            expr_ids: Vec::new(),
            expr_ranges: Vec::new(),
            pat_ids: Vec::new(),
            pat_ranges: Vec::new(),
        }
    }

    fn append(&mut self, literal: &str) -> Result<Range, BuildError> using alloc: Alloc<'_> {
        let what = "literal spelling table exceeds u32 offsets";
        let start = self.text.len();
        let end = start.checked_add(literal.len()).ok_or(BuildError::Malformed { what })?;
        let end = u32::try_from(end).map_err(|_| BuildError::Malformed { what })?;
        let start = u32::try_from(start).map_err(|_| BuildError::Malformed { what })?;
        self.text.push_str(literal);
        Ok(Range { start, end })
    }

    /// Extracts every literal expression and literal pattern spelling in sorted `ExprId`/`PatId`
    /// order so `Lits::expr` / `Lits::pat` binary searches succeed in O(log n).
    pub fn from_body(
        zir: &ZirBody<'_, '_>,
        tc_body: &TypeckBody,
    ) -> Result<Self, BuildError> using alloc: Alloc<'a> {
        let view = zir.view();
        let mut lits = Self::empty(alloc);

        for (i, expr) in tc_body.exprs.iter().enumerate() {
            if matches!(expr, Expr::Lit(_)) {
                let eid = ExprId(u32::try_from(i).map_err(|_| BuildError::Malformed {
                    what: "a literal expression index exceeds u32",
                })?);
                let r = view.expr_range(eid).map_err(|_| BuildError::NoLiteralValue { expr: eid })?;
                let text = view.text_at(r).map_err(|_| BuildError::NoLiteralValue { expr: eid })?;
                let range = lits.append(text)?;
                lits.expr_ids.push(eid);
                lits.expr_ranges.push(range);
            }
        }

        for (i, pat) in tc_body.pats.iter().enumerate() {
            if matches!(pat, Pat::Lit(_) | Pat::NegLit(_)) {
                let pid = PatId(u32::try_from(i).map_err(|_| BuildError::Malformed {
                    what: "a literal pattern index exceeds u32",
                })?);
                let r = view.pat_range(pid).map_err(|_| BuildError::NoPatValue { pat: pid })?;
                let text = view.text_at(r).map_err(|_| BuildError::NoPatValue { pat: pid })?;
                let range = lits.append(text)?;
                lits.pat_ids.push(pid);
                lits.pat_ranges.push(range);
            }
        }

        Ok(lits)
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
    /// World output and interior in the owner's capture_tys, with witness precision.
    pub world: Option<(PTy, PTy, blaze_typeck::InteriorIs)>,
    pub instances: Map<Buffer<'a, PTy>, blaze_build::BuiltCoroutine<Alloc<'a>>, FixedState, Alloc<'a>>,
}

/// Cached lowered + type-checked body for a single `ItemKey` (function, method, `const`, `static`,
/// or anonymous constant). Checked once and shared across monomorphization, closure facts,
/// opaque-type hidden facts, and `blaze-consteval`.
pub struct CheckedBodyEntry<'a> {
    pub text: &'a str,
    pub(crate) blaze_edition: Option<edition::BlazeEdition>,
    pub hash: ContentId,
    pub zir: ZirBody<'a, 'a>,
    pub body_tys: PortableTys<'a>,
    // The original columns must always be viewed together with their execution overlay.
    tc_body: Guarded<'a, TypeckBody>,
    pub(crate) arguments: Option<&'a Overlay<'a>>,
    pub checked: Checked<'a>,
    pub lits: OwnedLits<'a>,
    pub(crate) const_recipe: Option<crate::front::BodyConstRecipe<'a>>,
    /// Precomputed `blaze-build` closure facts `(kind, sig, env)` per closure ordinal in
    /// `capture_tys`, built via `blaze_build::layout::closure_facts`.
    pub build_closures: Buffer<'a, (FnTrait, PTy, PTy)>,
    // Async closures use CLOSURE_BASE + closure ordinal, disjoint from async blocks.
    pub(crate) coroutines: Map<u32, Coroutine<'a>, FixedState, Alloc<'a>>,
    pub capture_tys: PortableTys<'a>,
}

impl<'a> CheckedBodyEntry<'a> {
    pub(crate) fn new(
        text: &'a str,
        blaze_edition: Option<edition::BlazeEdition>,
        zir: ZirBody<'a, 'a>,
        body_tys: PortableTys<'a>,
        tc_body: Guarded<'a, TypeckBody>,
        checked: Checked<'a>,
        arguments: Option<&'a Overlay<'a>>,
        generics: u32,
        alloc: Alloc<'a>,
        scratch: Alloc<'_>,
    ) -> Result<Self, BuildError> {
        let hash = ContentId::of("blaze-bootstrap body text 1", text.as_bytes());
        // Count and extract in one pass. Only the exact column lengths and spelling
        // bytes survive in the body arena, including for sparse literal tables.
        let rows = with alloc = scratch { OwnedLits::from_body(&zir, &tc_body) }?;
        let mut lits = OwnedLits::empty(alloc);
        with alloc = alloc {
            // Keep completed columns guarded even if a later allocation fails.
            blaze_own::replace_linear(&mut lits.text, String::from_str(rows.text.as_str())).drop_with(alloc);
            lits.expr_ids.reserve_exact(rows.expr_ids.len());
            lits.expr_ids.extend_from_slice(&rows.expr_ids);
            lits.expr_ranges.reserve_exact(rows.expr_ranges.len());
            lits.expr_ranges.extend_from_slice(&rows.expr_ranges);
            lits.pat_ids.reserve_exact(rows.pat_ids.len());
            lits.pat_ids.extend_from_slice(&rows.pat_ids);
            lits.pat_ranges.reserve_exact(rows.pat_ranges.len());
            lits.pat_ranges.extend_from_slice(&rows.pat_ranges);
        }

        let closure_count = checked.closures.len();
        let mut build_closures = Buffer::with_capacity_in(closure_count, alloc);
        let mut capture_tys = PortableTys::new_in(alloc);
        let bv = execution_view(tc_body.view(body_tys.view()), blaze_edition, arguments);
        for ord in 0..closure_count {
            let ordinal = u32::try_from(ord).map_err(|_| BuildError::Malformed {
                what: "a closure ordinal exceeds u32",
            })?;
            let facts = closure_facts(&bv, &checked, ordinal, generics, &mut capture_tys, alloc)?;
            build_closures.push(facts);
        }

        let mut coroutines = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        {
            use blaze_typeck::{CoroutineWitness, InteriorIs};

            let exec = with alloc = scratch { blaze_typeck::project_exec(&bv, &checked) }
                .map_err(BuildError::Erasure)?;
            if let Some(exec) = exec {
                let exec_body = exec.body();
                let exec_types = exec.checked().types.view();
                for (ordinal, expr) in blaze_build::coroutines_in(&exec) {
                    let (env, output) = blaze_build::coroutine_facts(
                        &exec, ordinal, generics, &mut capture_tys, alloc,
                    )?;
                    let is = match exec.checked().coroutine_witness(expr) {
                        Some(CoroutineWitness::Complete) => Some(InteriorIs::Exact),
                        Some(CoroutineWitness::NeedsSavedLocals) => Some(InteriorIs::Superset),
                        Some(CoroutineWitness::NeedsCapturePlaces) | None => None,
                    };
                    let world = if let Some(is) = is {
                        let (_, w_output, w_interior) = exec.checked().coroutine_at(&exec_body, expr)
                            .map_err(BuildError::Erasure)?
                            .ok_or(BuildError::Malformed { what: "missing checked coroutine facts" })?;
                        let w_output = capture_tys.copy_from(exec_types, w_output, None)
                            .map_err(BuildError::Erasure)?;
                        let w_interior = capture_tys.copy_from(exec_types, w_interior, None)
                            .map_err(BuildError::Erasure)?;
                        Some((w_output, w_interior, is))
                    } else {
                        None
                    };
                    coroutines.insert(ordinal, Coroutine {
                        env, output, world,
                        instances: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                    });
                }
            }
        }

        Ok(Self {
            text,
            blaze_edition,
            hash,
            zir,
            body_tys,
            tc_body,
            arguments,
            checked,
            lits,
            const_recipe: None,
            build_closures,
            coroutines,
            capture_tys,
        })
    }

    pub fn body_view(&self) -> BodyView<'_> {
        execution_view(self.tc_body.view(self.body_tys.view()), self.blaze_edition, self.arguments)
    }

    pub(crate) fn ctfe_view(&self) -> BodyView<'_> {
        let mut body = self.body_view();
        if let Some(overlay) = self.arguments {
            overlay.apply_ctfe(&mut body);
        }
        body
    }

    pub fn build_closure_facts(&self, ordinal: u32) -> Option<BuildClosureFacts<'_>> {
        let &(kind, sig, env) = self.build_closures.get(crate::index(ordinal))?;
        Some(BuildClosureFacts {
            types: self.capture_tys.view(),
            kind,
            sig,
            env,
        })
    }
}

fn execution_view<'b>(
    mut body: BodyView<'b>,
    edition: Option<edition::BlazeEdition>,
    arguments: Option<&'b Overlay<'_>>,
) -> BodyView<'b> {
    body.blaze_edition = edition;
    if let Some(overlay) = arguments {
        overlay.apply(&mut body);
    }
    body
}

/// Evaluated constant/static record store shared between `World`, `ConstWorld`, `LayoutFacts`,
/// `Adts`, and `codegen`.
pub struct ConstStore<'a> {
    /// Evaluated `ConstRecord`s keyed by `RecordKey::of(instance_key)`.
    pub records: Map<RecordKey, ConstRecord<Alloc<'a>>, FixedState, Alloc<'a>>,
    /// Raw bits for non-generic scalar constants, at the full width of `PNode::ConstValue`.
    pub scalar_bits: Map<ItemKey, u128, FixedState, Alloc<'a>>,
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
            records: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            scalar_bits: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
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
        let ikey = instance_key(item_symbol_id(item), args, ground.view(), scratch).ok()?;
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
        if is_non_generic {
            if let Some(bits) = decode_scalar_u128(&rec) {
                self.scalar_bits.insert(item, bits);
            } else {
                self.scalar_bits.remove(&item);
            }
        }
        self.records.insert(key, rec);
    }
}

/// Static padding may be unwritten. The eight bytes of a relocated pointer
/// must all be initialized, including when it straddles two mask words.
pub(crate) fn decode_static_addend<A: core::alloc::Allocator>(
    rec: &ConstRecord<A>, index: usize, at: usize,
) -> Option<i64> {
    if rec.init_masks.len() != rec.data.allocs.len() {
        return None;
    }
    let bytes = rec.data.allocs.get(index)?.bytes.as_slice();
    let mask = rec.init_masks.get(index)?.as_slice();
    let end = at.checked_add(8)?;
    let word = bytes.get(at..end)?;
    let words = bytes.len() / 64 + if bytes.len() % 64 == 0 { 0 } else { 1 };
    if mask.len() != words {
        return None;
    }
    for i in at..end {
        if *mask.get(i / 64)? & (1u64 << (i % 64)) == 0 {
            return None;
        }
    }
    let mut bits = [0; 8];
    bits.copy_from_slice(word);
    Some(i64::from_le_bytes(bits))
}

/// Unwritten bytes are zero-filled for emission, but cannot supply scalar values.
fn initialized_scalar_bytes<A: core::alloc::Allocator>(rec: &ConstRecord<A>) -> Option<&[u8]> {
    let root = rec.data.allocs.first()?;
    let bytes = root.bytes.as_slice();
    if !root.relocs.is_empty() || !matches!(bytes.len(), 1 | 2 | 4 | 8 | 16) {
        return None;
    }
    if rec.init_masks.len() != rec.data.allocs.len() {
        return None;
    }
    let &[mask] = rec.init_masks.first()?.as_slice() else {
        return None;
    };
    let required = (1u64 << bytes.len()) - 1;
    if mask & required != required {
        return None;
    }
    Some(bytes)
}

/// Preserve the stored bits, including the declared width of negative signed values.
pub fn decode_scalar_u128<A: core::alloc::Allocator>(rec: &ConstRecord<A>) -> Option<u128> {
    let bytes = initialized_scalar_bytes(rec)?;
    let mut bits = [0u8; 16];
    bits.get_mut(..bytes.len())?.copy_from_slice(bytes);
    Some(u128::from_le_bytes(bits))
}

/// Narrow a scalar only for consumers that require a `u64`.
pub fn decode_scalar_u64<A: core::alloc::Allocator>(rec: &ConstRecord<A>) -> Option<u64> {
    decode_scalar_u128(rec).and_then(|v: u128| u64::try_from(v).ok())
}

/// Decodes a `bool` scalar (1 initialized byte `0` or `1`, no relocations).
pub fn decode_scalar_bool<A: core::alloc::Allocator>(rec: &ConstRecord<A>) -> Option<bool> {
    match initialized_scalar_bytes(rec)? {
        [0] => Some(false),
        [1] => Some(true),
        _ => None,
    }
}

#[cfg(test)]
fn scalar_record<'a>(bytes: &[u8], mask: u64, alloc: Alloc<'a>) -> ConstRecord<Alloc<'a>> {
    let mut init_masks = blaze_own::Vec::new_in(alloc);
    init_masks.push(blaze_own::Vec::from_slice_in(&[mask], alloc));
    ConstRecord {
        key: RecordKey(ContentId::of("test scalar", bytes)),
        data: blaze_consteval::DataRecord::literal(bytes, alloc),
        init_masks,
        mut_statics: blaze_own::Vec::new_in(alloc),
        reads: blaze_own::Vec::new_in(alloc),
        fns: blaze_own::Vec::new_in(alloc),
        vtables: blaze_own::Vec::new_in(alloc),
        type_ids: blaze_own::Vec::new_in(alloc),
    }
}

#[cfg(test)]
#[test]
fn static_addend_requires_only_the_pointer_bytes_across_mask_words() {
    let arena = blaze_own::HeapArena::new();
    let mut rec = scalar_record(&[0; 72], 0xf000_0000_0000_0000, arena.alloc());
    rec.init_masks[0].push(0xf);
    rec.data.allocs[0].bytes[60..68].copy_from_slice(&(-7i64).to_le_bytes());
    assert_eq!(decode_static_addend(&rec, 0, 60), Some(-7));
    rec.init_masks[0][1] = 7;
    assert_eq!(decode_static_addend(&rec, 0, 60), None);
    rec.init_masks[0].clear();
    assert_eq!(decode_static_addend(&rec, 0, 60), None);
}

#[cfg(test)]
#[test]
fn scalar_requires_each_byte_initialized_at_every_width() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    for width in [1usize, 2, 4, 8, 16] {
        let bits = (1u128 << (width * 8 - 1)) | 42;
        let full = (1u64 << width) - 1;
        let mut rec = scalar_record(&bits.to_le_bytes()[..width], full, alloc);
        assert_eq!(decode_scalar_u128(&rec), Some(bits));
        if width == 16 {
            assert_eq!(decode_scalar_u64(&rec), None);
        } else {
            assert_eq!(decode_scalar_u64(&rec).map(u128::from), Some(bits));
        }
        rec.init_masks[0][0] = 0;
        assert_eq!(decode_scalar_u128(&rec), None);
        for byte in 0..width {
            rec.init_masks[0][0] = full ^ (1u64 << byte);
            assert_eq!(decode_scalar_u128(&rec), None);
            assert_eq!(decode_scalar_u64(&rec), None);
        }
    }
}

#[cfg(test)]
#[test]
fn replacing_a_scalar_cannot_retain_bits_from_an_earlier_record() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let mut store = ConstStore::new_in(alloc);
    let item = ItemKey(1);
    store.insert_record(item, true, scalar_record(&[0], 1, alloc));
    assert_eq!(store.scalar_bits.get(&item), Some(&0));
    store.insert_record(item, true, scalar_record(&[0], 0, alloc));
    assert_eq!(store.scalar_bits.get(&item), None);
}

#[cfg(test)]
#[test]
fn scalar_rejects_malformed_mask_shapes() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let mut rec = scalar_record(&[0], 1, alloc);
    rec.init_masks[0].push(0);
    assert_eq!(decode_scalar_u128(&rec), None);
    assert_eq!(decode_scalar_bool(&rec), None);
    rec.init_masks[0].clear();
    assert_eq!(decode_scalar_u128(&rec), None);
    assert_eq!(decode_scalar_bool(&rec), None);
    rec.init_masks[0].push(1);
    rec.init_masks.push(blaze_own::Vec::new_in(alloc));
    assert_eq!(decode_scalar_u128(&rec), None);
    assert_eq!(decode_scalar_bool(&rec), None);
    rec.init_masks.clear();
    assert_eq!(decode_scalar_u128(&rec), None);
    assert_eq!(decode_scalar_bool(&rec), None);
}

#[cfg(test)]
#[test]
fn boolean_requires_one_unrelocated_zero_or_one() {
    use blaze_consteval::{DataReloc, DataTarget};

    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let mut rec = scalar_record(&[0], 0, alloc);
    assert_eq!(decode_scalar_bool(&rec), None);
    assert_eq!(decode_scalar_u128(&rec), None);
    rec.init_masks[0][0] = 1;
    assert_eq!(decode_scalar_bool(&rec), Some(false));
    rec.data.allocs[0].bytes[0] = 1;
    assert_eq!(decode_scalar_bool(&rec), Some(true));
    rec.data.allocs[0].bytes[0] = 2;
    assert_eq!(decode_scalar_bool(&rec), None);
    rec.data.allocs[0].bytes[0] = 0;
    rec.data.allocs[0].relocs.push(DataReloc { offset: 0, target: DataTarget::Local(0) });
    assert_eq!(decode_scalar_bool(&rec), None);
    assert_eq!(decode_scalar_u128(&rec), None);
    rec = scalar_record(&[1, 0], 3, alloc);
    assert_eq!(decode_scalar_bool(&rec), None);
    rec.data.allocs[0].bytes.clear();
    assert_eq!(decode_scalar_bool(&rec), None);
    rec.data.allocs.clear();
    assert_eq!(decode_scalar_bool(&rec), None);
}
