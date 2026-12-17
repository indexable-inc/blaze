//! Closed, empty-environment goals only. A Shape generally forgets arguments.
//! Admit only heads for which equality of Shape implies equality of Self.
//! A fingerprint is never evidence for a semantic verdict.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::Vec;
use crate::error::table_alloc;
use blaze_own::blaze_int::idx;

use crate::{
    ImplPolarity, IntTy, ItemKey, LangItem, PNode, Question, Reads, ResolveError, Shape,
    TraitDef, TraitFlags, UintTy, World,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitMatVerdict {
    /// Ordinal in this matrix's packed impl column. Resolve with `impl_key`.
    ProvenUnconditional(u32),
    ProvenUnsat,
    NeedFullSolver,
}

/// Requested bits outside both sets are proven. Unassigned bits stay residual.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ObligationFilter<M> {
    pub unsat: M,
    pub residual: M,
}

#[repr(C, align(16))]
#[derive(Clone, Copy, Default)]
struct Masks {
    unconditional_mask: [u64; 2],
    present_mask: [u64; 2],
}

const _: () = assert!(core::mem::size_of::<Masks>() == 32);
const _: () = assert!(core::mem::align_of::<Masks>() == 16);
const _: () = assert!(core::mem::size_of::<ObligationFilter<u64>>() == 16);
const _: () = assert!(core::mem::size_of::<ObligationFilter<[u64; 2]>>() == 32);
const _: () = assert!(core::mem::size_of::<BitMatVerdict>() == 8);

fn bit(slot: usize) -> (usize, u64) {
    (slot >> 6, 1u64 << (slot & 63))
}

impl Masks {
    #[inline]
    fn filter(&self, word: usize, want: u64, eligible: u64) -> ObligationFilter<u64> {
        let (Some(&unconditional), Some(&present)) =
            (self.unconditional_mask.get(word), self.present_mask.get(word))
        else {
            return ObligationFilter { unsat: 0, residual: want };
        };
        let proven = want & unconditional;
        if proven == want {
            return ObligationFilter { unsat: 0, residual: 0 };
        }
        let unsat = want & eligible & !present;
        ObligationFilter { unsat, residual: want & !(proven | unsat) }
    }
}

/// Borrow once per Self, then query by dense slot without any search.
#[derive(Clone, Copy)]
pub struct TraitBitRow<'a> {
    masks: Masks,
    eligible: [u64; 2],
    base: u32,
    impls: &'a [ItemKey],
}

impl TraitBitRow<'_> {
    #[inline]
    pub fn verdict(&self, slot: usize) -> BitMatVerdict {
        if slot >= 128 {
            return BitMatVerdict::NeedFullSolver;
        }
        let (word, flag) = bit(slot);
        let [lo, hi] = self.masks.unconditional_mask;
        let [eligible_lo, eligible_hi] = self.eligible;
        let [present_lo, present_hi] = self.masks.present_mask;
        let (mask, earlier, eligible, present) = if word == 0 {
            (lo, 0, eligible_lo, present_lo)
        } else {
            (hi, lo.count_ones(), eligible_hi, present_hi)
        };
        if mask & flag != 0 {
            // CSR rank: each earlier set bit contributes exactly one impl key.
            let rank = earlier + (mask & (flag - 1)).count_ones();
            return self.base.checked_add(rank).map_or(BitMatVerdict::NeedFullSolver, BitMatVerdict::ProvenUnconditional);
        }
        if flag & eligible & !present != 0 {
            return BitMatVerdict::ProvenUnsat;
        }
        BitMatVerdict::NeedFullSolver
    }

    pub fn impl_key(&self, ordinal: u32) -> Option<ItemKey> {
        self.impls.get(idx(ordinal)).copied()
    }

    #[inline]
    pub fn filter_obligations_mask(&self, want: u64) -> ObligationFilter<u64> {
        let [lo, _] = self.eligible;
        self.masks.filter(0, want, lo)
    }

    #[inline]
    pub fn filter_obligations_mask128(&self, want: [u64; 2]) -> ObligationFilter<[u64; 2]> {
        let [low, high] = want;
        let [_, eligible] = self.eligible;
        let lo = self.filter_obligations_mask(low);
        let hi = self.masks.filter(1, high, eligible);
        ObligationFilter { unsat: [lo.unsat, hi.unsat], residual: [lo.residual, hi.residual] }
    }
}

pub(crate) fn head(node: PNode) -> Option<Shape> {
    Some(match node {
        PNode::Bool => Shape::Bool,
        PNode::Char => Shape::Char,
        PNode::Str => Shape::Str,
        PNode::Never => Shape::Never,
        PNode::Int(IntTy::Bits(_)) | PNode::Uint(UintTy::Bits(_)) => return None,
        PNode::Int(i) => Shape::Int(i),
        PNode::Uint(u) => Shape::Uint(u),
        PNode::Float(f) => Shape::Float(f),
        PNode::Foreign(k) => Shape::Foreign(k),
        PNode::Tuple(l) if l == crate::List::EMPTY => Shape::Tuple(0),
        PNode::Adt(k, l) if l == crate::List::EMPTY => Shape::Adt(k),
        PNode::Tuple(_) | PNode::Adt(..) | PNode::Record(..) | PNode::Union(_)
        | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
        | PNode::Slice(_) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
        | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
        | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
        | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
        | PNode::ExAuto(_) => return None,
    })
}

// The portable trait reference erases lifetimes. Never infer their absence
// from the number of type arguments. Unknown lang items fail closed too.
fn ordinary(def: &TraitDef<'_>) -> bool {
    def.generics == 1
        && def.supertraits.is_empty()
        && !def.flags.has(TraitFlags::AUTO | TraitFlags::MARKER | TraitFlags::LIFETIME_PARAMS
            | TraitFlags::COINDUCTIVE | TraitFlags::DROP_WITH | TraitFlags::SELF_STATIC)
        && def.lang.is_none()
}

fn priority(def: &TraitDef<'_>) -> usize {
    if matches!(def.lang, Some(LangItem::Copy | LangItem::Clone | LangItem::Send
            | LangItem::Sync | LangItem::Sized | LangItem::Unpin | LangItem::Drop
            | LangItem::DropWith | LangItem::FmtDebug | LangItem::PartialEq | LangItem::Eq
            | LangItem::Hash | LangItem::From | LangItem::Deref | LangItem::DerefMut))
    {
        0
    } else if def.flags.has(TraitFlags::AUTO | TraitFlags::MARKER | TraitFlags::DROP_WITH) {
        1
    } else {
        2
    }
}

#[derive(Clone, Copy)]
struct Column {
    key: ItemKey,
    eligible: bool,
}

impl Masks {
    /// Callers have already excluded blankets. Even an unusable candidate
    /// blocks an absence proof. Never deduplicate a competing exact row.
    fn record<W: World>(
        &mut self, reads: &mut Reads<'_, '_, W>, key: ItemKey, shape: Shape, bucket: &[ItemKey], slot: usize,
    ) -> Result<Option<ItemKey>, ResolveError> {
        let (word, flag) = bit(slot);
        if !bucket.is_empty() {
            *self.present_mask.get_mut(word).ok_or(crate::CheckError::Limit(crate::Limit::Table))? |= flag;
        }
        let [imp] = bucket else { return Ok(None) };
        let h = reads.impl_header(*imp)?.ok_or(ResolveError::Missing(Question::ImplHeader(*imp)))?;
        if h.trait_ != Some(key) || h.polarity != ImplPolarity::Positive
            || h.generics != 0 || h.regions.is_some() || !h.assoc_types.is_empty()
            || !h.types.list(h.trait_args.list())?.is_empty()
            || head(h.types.node(h.self_ty)?) != Some(shape)
        {
            return Ok(None);
        }
        let predicates = reads.predicates(*imp)?;
        if predicates.regions.is_some() || !predicates.clauses.is_empty() || reads.holed() {
            return Ok(None);
        }
        *self.unconditional_mask.get_mut(word).ok_or(crate::CheckError::Limit(crate::Limit::Table))? |= flag;
        Ok(Some(*imp))
    }
}

/// Snapshot of explicitly requested heads and traits in one immutable World
/// scope. Do not reuse across scope changes or with local assumptions.
/// Rows are sorted by exact head, impl keys packed by row then slot.
#[blaze::linear]
pub struct TraitBitMatrix {
    slots: Map<ItemKey, usize>,
    heads: Vec<Shape>,
    rows: Vec<Masks>,
    bases: Vec<u32>,
    impls: Vec<ItemKey>,
    tracked: [u64; 2],
    blanket_or_wildcard_mask: [u64; 2],
}

impl DropWith<Alloc<'_>> for TraitBitMatrix {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slots.drop_with(alloc);
        self.heads.drop_with(alloc);
        self.rows.drop_with(alloc);
        self.bases.drop_with(alloc);
        self.impls.drop_with(alloc);
    }
}

impl TraitBitMatrix {
    /// Supply non-lang traits in priority order (e.g. Default, Iterator,
    /// AsRef and Into have no dedicated LangItem). Never enumerate the world.
    pub fn compile<'a, W: World>(
        world: &W, traits: &[ItemKey], selves: &[PNode], alloc: Alloc<'a>,
    ) -> Result<crate::zir::Guarded<'a, Self>, ResolveError> {
        let mut reads = Reads::new_in(world, alloc);
        let mut heads = crate::scratch_vec(alloc);
        for &node in selves {
            if let Some(shape) = head(node) {
                with alloc = alloc { heads.try_push(shape) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        heads.sort_unstable();
        heads.dedup();
        // infer::facts::fill_trait also identifies unary builtins by key
        // when a core path supplies the identity absent from TraitDef::lang.
        let builtins = [
            reads.lang_item(LangItem::TryAsDyn)?,
            reads.lang_item(LangItem::Eq)?,
            reads.lang_item(LangItem::Hash)?,
            reads.lang_item(LangItem::FmtDebug)?,
        ];
        // Three stable buckets preserve caller order within each priority.
        let mut definitions = core::array::from_fn::<_, 3, _>(|_| crate::scratch_vec::<(ItemKey, bool)>(alloc));
        for &key in traits {
            if let Some(def) = reads.trait_def(key)? {
                let builtin = builtins.contains(&Some(key));
                let rank = if builtin { 0 } else { priority(&def) };
                let bucket = definitions.get_mut(rank).ok_or(crate::CheckError::Limit(crate::Limit::Table))?;
                with alloc = alloc { bucket.try_push((key, !builtin && ordinary(&def))) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        let mut slots = LinearGuard::new(Map::<ItemKey, usize>::new(), |v| v.drop_with(alloc));
        let mut columns = crate::scratch_vec::<Column>(alloc);
        let mut tracked = [0; 2];
        let mut blanket_or_wildcard_mask = [0; 2];
        for &(key, ordinary) in definitions.iter().flat_map(|group| group.iter()) {
            if slots.len() == 128 {
                break;
            }
            if slots.contains_key(&key) {
                continue;
            }
            let eligible = ordinary && reads.impls_of(key, Shape::Param)?.is_empty();
            let slot = slots.len();
            let (word, flag) = bit(slot);
            *tracked.get_mut(word).ok_or(crate::CheckError::Limit(crate::Limit::Table))? |= flag;
            if !eligible {
                *blanket_or_wildcard_mask.get_mut(word).ok_or(crate::CheckError::Limit(crate::Limit::Table))? |= flag;
            }
            let _previous = with alloc = alloc { slots.try_insert(key, slot) }.map_err(|r| table_alloc(r.why))?;
            with alloc = alloc { columns.try_push(Column { key, eligible }) }.map_err(|r| table_alloc(r.why))?;
        }
        let mut rows = crate::scratch_vec(alloc);
        let mut bases = crate::scratch_vec(alloc);
        let mut impls = crate::scratch_vec(alloc);
        for &shape in heads.iter() {
            with alloc = alloc { bases.try_push(crate::table_index(impls.len())?) }.map_err(|r| table_alloc(r.why))?;
            let mut masks = Masks::default();
            for (slot, column) in columns.iter().enumerate() {
                if !column.eligible {
                    continue;
                }
                let bucket = reads.impls_of(column.key, shape)?;
                if let Some(imp) = masks.record(&mut reads, column.key, shape, bucket, slot)? {
                    if impls.len() >= idx(u32::MAX) {
                        return Err(crate::CheckError::Limit(crate::Limit::Table).into());
                    }
                    with alloc = alloc { impls.try_push(imp) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            with alloc = alloc { rows.try_push(masks) }.map_err(|r| table_alloc(r.why))?;
        }
        if let Some(q) = reads.first_hole() {
            return Err(ResolveError::Missing(q));
        }
        Ok(crate::zir::Guarded::new(Self {
            slots: LinearGuard::dismiss(slots),
            heads: LinearGuard::dismiss(heads),
            rows: LinearGuard::dismiss(rows),
            bases: LinearGuard::dismiss(bases),
            impls: LinearGuard::dismiss(impls),
            tracked,
            blanket_or_wildcard_mask,
        }, alloc))
    }

    pub fn slot(&self, key: ItemKey) -> Option<usize> {
        self.slots.get(&key).copied()
    }

    /// Unknown heads have no eligible bits, including for negative proofs.
    pub fn row(&self, node: PNode) -> TraitBitRow<'_> {
        let unknown = TraitBitRow { masks: Masks::default(), eligible: [0; 2], base: 0, impls: &[] };
        let Some(shape) = head(node) else { return unknown };
        let Ok(i) = self.heads.binary_search(&shape) else { return unknown };
        let (Some(&masks), Some(&base)) = (self.rows.get(i), self.bases.get(i)) else { return unknown };
        let [lo, hi] = self.tracked;
        let [blocked_lo, blocked_hi] = self.blanket_or_wildcard_mask;
        let eligible = [lo & !blocked_lo, hi & !blocked_hi];
        TraitBitRow { masks, eligible, base, impls: &self.impls }
    }

    /// Convenience lookup. Resolve the row and slot ahead of repeated probes.
    pub fn verdict(&self, trait_: ItemKey, args: &[PNode]) -> BitMatVerdict {
        let [node] = args else { return BitMatVerdict::NeedFullSolver };
        let Some(slot) = self.slot(trait_) else { return BitMatVerdict::NeedFullSolver };
        self.row(*node).verdict(slot)
    }
}

impl TraitBitMatrix {
    /// Written selection needs only a unique positive impl after the caller
    /// rules out blankets. Leave absence disabled. A semantic proof for
    /// `holds` would require extra world reads that can enqueue fills or gaps.
    pub(crate) fn single<'w, W: World>(
        reads: &mut Reads<'w, '_, W>, key: ItemKey, shape: Shape, bucket: &'w [ItemKey],
    ) -> Result<Option<TraitBitRow<'w>>, ResolveError> {
        let mut masks = Masks::default();
        if masks.record(reads, key, shape, bucket, 0)?.is_none() {
            return Ok(None);
        }
        // impl_header already read this definition for arity. Check it only
        // after a hit so an empty bucket never asks for an unrelated fact.
        let Some(def) = reads.trait_def(key)? else { return Ok(None) };
        if !ordinary(&def) || reads.holed() {
            return Ok(None);
        }
        Ok(Some(TraitBitRow { masks, eligible: [0; 2], base: 0, impls: bucket }))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ImplPolarity, ItemKey, LangItem, ObligationFilter, PNode, Question, ResolveError, Shape,
        TraitBitMatrix, idx,
    };
    use blaze_own::Vec;
    use super::BitMatVerdict::{NeedFullSolver, ProvenUnconditional, ProvenUnsat};
    use crate::fixture::Fx;
    use crate::{List, Name, PortableTys};
    use blaze_own::testing::heap;

    #[test]
    fn compare_with_unaccelerated_selection() -> Result<(), ResolveError> {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let b = fx.ty(PNode::Bool);
        let c = fx.ty(PNode::Char);
        let param = fx.param(0);
        let owner = fx.strukt("Unit", 0, &[]);
        let unit = Fx::adt(&mut fx, owner, &[]);
        let mut traits = [ItemKey(0); 9];
        for key in &mut traits {
            *key = fx.tr("Trait", 1, Default::default(), &[]);
        }
        let [plain, absent, blanket, conditional, negative, reservation, duplicate, mixed, generic] = traits;
        let plain_b = fx.imp("bool", 0, b, Some((plain, &[])), &[], Default::default());
        let plain_unit = fx.imp("Unit", 0, unit, Some((plain, &[])), &[], Default::default());
        fx.imp("inherent", 0, b, None, &[], Default::default());
        fx.imp("blanket", 1, param, Some((blanket, &[])), &[], Default::default());
        fx.imp("specific", 0, b, Some((blanket, &[])), &[], Default::default());
        let clause = fx.bound(absent, &[c]);
        fx.imp("where", 0, b, Some((conditional, &[])), &[], [clause].into());
        for (tr, polarity) in [(negative, ImplPolarity::Negative), (reservation, ImplPolarity::Reservation),
            (mixed, ImplPolarity::Negative)]
        {
            let k = fx.imp("nonpositive", 0, b, Some((tr, &[])), &[], Default::default());
            fx.set_polarity(k, polarity);
        }
        for tr in [duplicate, duplicate, mixed] {
            fx.imp("overlap", 0, b, Some((tr, &[])), &[], Default::default());
        }
        fx.imp("generic", 1, b, Some((generic, &[])), &[], Default::default());
        fx.finish();

        let nodes = [PNode::Bool, PNode::Char, PNode::Adt(owner, List::EMPTY)];
        let matrix = TraitBitMatrix::compile(&fx, &traits, &nodes, alloc)?;
        let mut ground = PortableTys::new_in(alloc);
        for node in nodes {
            let arg = ground.intern(node)?;
            let row = matrix.row(node);
            for tr in traits {
                let full = crate::instance::select_impl(&fx, tr, &[arg], &mut ground, alloc);
                assert_eq!(crate::select_impl(&fx, tr, &[arg], &mut ground, alloc), full);
                let verdict = matrix.verdict(tr, &[node]);
                match verdict {
                    ProvenUnconditional(i) => {
                        let Some(key) = row.impl_key(i) else { panic!("missing impl at ordinal {i}") };
                        assert_eq!(full, Ok(Some((key, List::EMPTY))));
                        assert_eq!(key, if node == PNode::Bool { plain_b } else { plain_unit });
                        assert!(crate::holds(&fx, tr, &[arg], &ground, alloc)?);
                    }
                    ProvenUnsat => {
                        assert_eq!(full, Ok(None));
                        assert!(!crate::holds(&fx, tr, &[arg], &ground, alloc)?);
                    }
                    NeedFullSolver => assert!(tr == blanket || (node == PNode::Bool && tr != plain && tr != absent)),
                }
            }
        }
        assert_eq!(matrix.verdict(plain, &[PNode::Bool]), ProvenUnconditional(0));
        assert_eq!(matrix.verdict(absent, &[PNode::Bool]), ProvenUnsat);
        for tr in [blanket, conditional, negative, reservation, duplicate, mixed, generic] {
            assert_eq!(matrix.verdict(tr, &[PNode::Bool]), NeedFullSolver);
        }
        Ok(())
    }

    #[test]
    fn unknowns_synthesis_and_parameters_are_residual() -> Result<(), ResolveError> {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let plain = fx.tr("Plain", 1, Default::default(), &[]);
        let auto = fx.tr("Auto", 1, Default::default(), &[]);
        fx.auto(auto);
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let generic = fx.tr("Generic", 2, Default::default(), &[]);
        let b = fx.ty(PNode::Bool);
        fx.imp("arg", 0, b, Some((generic, &[b])), &[], Default::default());
        let owner = fx.strukt("Wrap", 1, &[]);
        let list = fx.list(&[b]);
        fx.finish();
        let unknown = [
            PNode::Infer, PNode::Param(0), PNode::Error, PNode::ConstParam(0),
            PNode::Alias { trait_: plain, name: Name::of("Out"), args: list },
            PNode::Opaque(owner, list), PNode::Adt(owner, list), PNode::Slice(b),
        ];
        let traits = [plain, auto, sized, generic, plain];
        let mut nodes = Vec::new_in(alloc);
        nodes.extend_from_slice(&unknown);
        nodes.push(PNode::Bool);
        let matrix = TraitBitMatrix::compile(&fx, &traits, &nodes, alloc)?;
        assert_eq!(matrix.heads.as_slice(), &[Shape::Bool]);
        assert_eq!(matrix.slot(plain), Some(2));
        for node in unknown {
            assert_eq!(matrix.verdict(plain, &[node]), NeedFullSolver);
            assert_eq!(matrix.row(node).filter_obligations_mask128([!0, !0]),
                ObligationFilter { unsat: [0; 2], residual: [!0; 2] });
        }
        for tr in [auto, sized, generic] {
            assert_eq!(matrix.verdict(tr, &[PNode::Bool]), NeedFullSolver);
        }
        assert_eq!(matrix.verdict(plain, &[]), NeedFullSolver);
        assert_eq!(matrix.verdict(generic, &[PNode::Bool, PNode::Bool]), NeedFullSolver);
        assert_eq!(matrix.row(PNode::Bool).filter_obligations_mask(!0),
            ObligationFilter { unsat: 4, residual: !4 });
        Ok(())
    }

    #[test]
    fn wide_bucket_needs_the_inner_type() -> Result<(), ResolveError> {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let tr = fx.tr("Wide", 1, Default::default(), &[]);
        let mut keys = Vec::new_in(alloc);
        for _ in 0..96 {
            let item = fx.strukt("Leaf", 0, &[]);
            let leaf = Fx::adt(&mut fx, item, &[]);
            let slice = fx.ty(PNode::Slice(leaf));
            let imp = fx.imp("slice", 0, slice, Some((tr, &[])), &[], Default::default());
            keys.push((slice, imp));
        }
        fx.finish();
        let mut ground = PortableTys::new_in(alloc);
        for i in [0, 47, 95] {
            let (ty, imp) = keys[i];
            let arg = ground.copy_from(fx.t.view(), ty, None)?;
            let node = ground.view().node(arg)?;
            let matrix = TraitBitMatrix::compile(&fx, &[tr], &[node], alloc)?;
            assert_eq!(matrix.verdict(tr, &[node]), NeedFullSolver);
            let full = crate::instance::select_impl(&fx, tr, &[arg], &mut ground, alloc);
            assert_eq!(full, Ok(Some((imp, List::EMPTY))));
            assert_eq!(crate::select_impl(&fx, tr, &[arg], &mut ground, alloc), full);
        }
        Ok(())
    }

    #[test]
    fn synthesized_traits_keep_hot_slots_without_negative_proofs() -> Result<(), ResolveError> {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let mut traits = Vec::new_in(alloc);
        for _ in 0..130 {
            traits.push(fx.tr("Other", 1, Default::default(), &[]));
        }
        for lang in [LangItem::Copy, LangItem::Clone, LangItem::Send, LangItem::Sync,
            LangItem::Sized, LangItem::Unpin, LangItem::FmtDebug, LangItem::Eq, LangItem::Hash, LangItem::Drop]
        {
            let key = fx.tr("Builtin", 1, Default::default(), &[]);
            fx.lang(lang, key);
            traits.push(key);
        }
        fx.finish();
        let matrix = TraitBitMatrix::compile(&fx, &traits, &[PNode::Bool], alloc)?;
        for (slot, &key) in traits[130..].iter().enumerate() {
            assert_eq!(matrix.slot(key), Some(slot));
            assert_eq!(matrix.verdict(key, &[PNode::Bool]), NeedFullSolver);
        }
        assert_eq!(matrix.row(PNode::Bool).filter_obligations_mask(0x7ff),
            ObligationFilter { unsat: 0x400, residual: 0x3ff });
        Ok(())
    }

    #[test]
    fn dense_words_rank_and_overflow() -> Result<(), ResolveError> {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let b = fx.ty(PNode::Bool);
        let c = fx.ty(PNode::Char);
        let mut traits = Vec::new_in(alloc);
        let mut winners = Vec::new_in(alloc);
        for i in 0..130 {
            let tr = fx.tr("Dense", 1, Default::default(), &[]);
            traits.push(tr);
            winners.push(fx.imp("yes", 0, b, Some((tr, &[])), &[], Default::default()));
            if i == 63 || i == 64 {
                fx.imp("yes", 0, c, Some((tr, &[])), &[], Default::default());
            }
            if i == 0 || i == 127 {
                let k = fx.imp("no", 0, c, Some((tr, &[])), &[], Default::default());
                fx.set_polarity(k, ImplPolarity::Negative);
            }
        }
        fx.finish();
        let matrix = TraitBitMatrix::compile(&fx, &traits, &[PNode::Char, PNode::Bool, PNode::Bool], alloc)?;
        let all = matrix.row(PNode::Bool);
        assert_eq!(all.filter_obligations_mask(!0), ObligationFilter { unsat: 0, residual: 0 });
        assert_eq!(all.filter_obligations_mask128([!0; 2]),
            ObligationFilter { unsat: [0; 2], residual: [0; 2] });
        for ordinal in 0u32..128 {
            let i = idx(ordinal);
            assert_eq!(matrix.slot(traits[i]), Some(i));
            assert_eq!(all.verdict(i), ProvenUnconditional(ordinal));
            assert_eq!(all.impl_key(ordinal), Some(winners[i]));
        }
        for i in [128, 129] {
            assert_eq!(matrix.slot(traits[i]), None);
            assert_eq!(matrix.verdict(traits[i], &[PNode::Bool]), NeedFullSolver);
            assert_eq!(all.verdict(i), NeedFullSolver);
        }
        let mixed = matrix.row(PNode::Char);
        let high = 1u64 << 63;
        assert_eq!(mixed.verdict(63), ProvenUnconditional(128));
        assert_eq!(mixed.verdict(64), ProvenUnconditional(129));
        assert_eq!(mixed.filter_obligations_mask128([!0; 2]),
            ObligationFilter { unsat: [!(high | 1); 2], residual: [1, high] });
        assert_eq!(mixed.filter_obligations_mask(high | 3), ObligationFilter { unsat: 2, residual: 1 });
        Ok(())
    }

    #[test]
    fn unread_predicates_cannot_prove_a_candidate() {
        let alloc = heap().alloc();
        let mut fx = Fx::new();
        let tr = fx.tr("Missing", 1, Default::default(), &[]);
        let b = fx.ty(PNode::Bool);
        let imp = fx.imp("candidate", 0, b, Some((tr, &[])), &[], Default::default());
        fx.finish();
        let question = Question::Predicates(imp);
        fx.withhold(question);
        assert!(matches!(TraitBitMatrix::compile(&fx, &[tr], &[PNode::Bool], alloc),
            Err(ResolveError::Missing(q)) if q == question));
        let mut ground = PortableTys::new_in(alloc);
        let arg = crate::tests::success(ground.intern(PNode::Bool));
        assert_eq!(crate::select_impl(&fx, tr, &[arg], &mut ground, alloc), Err(ResolveError::Missing(question)));
    }
}
