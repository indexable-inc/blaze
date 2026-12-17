//! An ADT's `Drop` impl, found by the type's head alone ([`adt_drop_impl`]).
//!
//! Only a struct, enum or union can implement `Drop` (E0120: "the Drop trait may only be
//! implemented for structs, enums, and unions"; the Reference, "Destructors": "If T implements
//! Drop ... then ... the destructor of T"; a closure, tuple, array, pointer or trait object drops
//! only its parts), and a `Drop` impl applies to EVERY instance of its ADT: it may not be
//! specialized (E0366/E0367: the impl must have the ADT's own generic parameters and bounds).
//! So which impl drops a value is a question of the ADT's item alone: the arguments are never
//! imported, and nothing is selected by the solver (a closure among them would need its owner's
//! checked record, which the run path's world need not hold).

use crate::ids::ItemKey;
use crate::instance::ResolveError;
use crate::portable::PNode;
use crate::world::{ImplHeader, ImplPolarity, Question, Reads, Shape, World};
use blaze_own::Alloc;

/// A header can be present even when its trait's arity check met a hole.
pub(crate) fn checked_header<'w, W: World>(
    reads: &mut Reads<'w, '_, W>, imp: ItemKey,
) -> Result<ImplHeader<'w>, ResolveError> {
    let header = reads.impl_header(imp)?;
    if let Some(q) = reads.first_hole() {
        return Err(ResolveError::Missing(q));
    }
    header.ok_or(ResolveError::Missing(Question::ImplHeader(imp)))
}

pub(crate) fn matches_drop(h: &ImplHeader<'_>, tr: ItemKey, adt: ItemKey) -> Result<bool, ResolveError> {
    Ok(h.trait_ == Some(tr) && h.polarity == ImplPolarity::Positive
        && matches!(h.types.node(h.self_ty)?, PNode::Adt(k, _) if k == adt))
}

/// The one positive impl of the `drop` lang trait `drop_trait` whose self type is the ADT
/// `adt` (any arguments), from the impls in the bucket `Shape::Adt(adt)`; `Ok(None)` when the
/// ADT has none. Two such impls are a malformed library (coherence refuses the second):
/// [`ResolveError::Overlap`] naming both. An impl the world lists but cannot describe is
/// [`ResolveError::Missing`] naming its header.
pub fn adt_drop_impl<W: World>(world: &W, drop_trait: ItemKey, adt: ItemKey, alloc: Alloc<'_>) -> Result<Option<ItemKey>, ResolveError> {
    let mut reads = Reads::new_in(world, alloc);
    // An unmade bucket is a hole whose stand-in lists no impl: "no `Drop`" is no answer then.
    let impls = reads.impls_of(drop_trait, Shape::Adt(adt))?;
    if let Some(q) = reads.first_hole() {
        return Err(ResolveError::Missing(q));
    }
    if let [imp] = impls {
        if let (Some(cache), Some(scope)) = (world.obligation_cache(), world.impl_scope_fingerprint()) {
            return cache.drop_header(&mut reads, scope, drop_trait, adt, *imp);
        }
    }
    let mut found: Option<ItemKey> = None;
    for &imp in impls {
        let h = checked_header(&mut reads, imp)?;
        if !matches_drop(&h, drop_trait, adt)? {
            continue;
        }
        if let Some(first) = found {
            return Err(ResolveError::Overlap { trait_: drop_trait, first, second: imp });
        }
        found = Some(imp);
    }
    Ok(found)
}

/// Returns all positive impl keys of `drop_with_trait` (`#[blaze::drop_with]`) matching `shape`,
/// ensuring every impl's header and predicates are loaded (returning `Err(ResolveError::Missing)`
/// if any bucket, header, or predicate set is not yet made so the driver can fulfill it).
pub fn drop_with_impls<'a, W: World>(
    world: &W,
    drop_with_trait: ItemKey,
    shape: Shape,
    alloc: Alloc<'a>,
) -> Result<blaze_own::Vec<ItemKey, Alloc<'a>>, ResolveError> {
    let mut reads = Reads::new_in(world, alloc);
    let impls = reads.impls_of(drop_with_trait, shape)?;
    if let Some(q) = reads.first_hole() {
        return Err(ResolveError::Missing(q));
    }
    let mut out = blaze_own::Vec::new_in(alloc);
    for &imp in impls {
        let h = checked_header(&mut reads, imp)?;
        if h.trait_ != Some(drop_with_trait) || h.polarity != ImplPolarity::Positive {
            continue;
        }
        let _ = reads.predicates(imp)?;
        if let Some(q) = reads.first_hole() {
            return Err(ResolveError::Missing(q));
        }
        out.try_push(imp).map_err(|r| crate::error::table_alloc(r.why))?;
    }
    Ok(out)
}
