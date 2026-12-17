//! Two facts of an ADT the borrow check's lowering asks (blaze-borrow `Facts`), lane B11:
//!
//! - [`freeze_field_regions`]: each field's regions (`Facts::field_regions`), taken from the
//!   field's REGION COLUMN in the ADT's head (D148: `RegionFacts::field`, laid by piece L1b's
//!   `adt_regions`), never read again from its text. THE RULE (the Reference, "Generic
//!   parameters", "Lifetime elision"): a field's type is its declared type at the value's
//!   arguments, so each lifetime it writes IS one of the ADT's lifetime parameters
//!   (`Region::Param(i)`, declaration order: an ADT has no container and elides nothing, E0106),
//!   or `'static`; a lifetime a fn pointer's binder binds is `Region::Late`; each type parameter
//!   it names stands for every position of that argument. The column is in the one counter's
//!   pre-order (blaze-typeck regions.rs `region_arity`), which is the lowering's position order
//!   (`npos`) at every node the lowering gives positions to; a trait object's one position is
//!   its own slot, and the slots of its traits (and a fn item's arguments) are no position of
//!   the lowering's, so [`field_row`] steps over them by the same counter. A column that does
//!   not line up with the walk of the field's erased type is refused by name, never indexed.
//! - [`copy_args_of`]: which type arguments the ADT's one `Copy` impl needs to be `Copy`
//!   (`Facts::copy_args`), read from the impl's own clauses: `T: Copy` asks it; `T: Sized`
//!   asks nothing the ADT's own well-formedness does not (when the ADT bounds that parameter by
//!   `Sized` too); `T: Clone` beside `T: Copy` asks nothing more (`Copy: Clone`). Any other
//!   clause, a self type that is not the ADT over distinct bare parameters, or not exactly one
//!   impl: no row (`None`: every argument must be `Copy`, the derive's rule).
//!
//! An unknown fact is `None`, never a guess (rule 3); what each answer was read from is in the
//! ADT's frozen head and the reads made while freezing it (rule 21).

use blaze_hash::cap::Map;
use blaze_typeck::borrow_air::FieldRegion;
use blaze_zir::body::{ZirBodyView, form as lf, head};
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_typeck as tc;
use blaze_typeck::region_facts::RegionFacts;
use blaze_typeck::regions::{Arity, Region, RegionError, Unknown, region_arity};

use crate::front2::adt_outlives::{OutlivesRefusal, Required as _};
use crate::front2::borrow_reads::{
    drop_adt_read, field_alias_blanket_read, field_alias_super_read, inst_drop_adt_read, inst_drop_impl_read,
    inst_drop_trait_read,
};
use super::FactUnread;
use crate::front2::borrows_unmade::AdtUnmade;
use crate::front2::buckets::shape_of;
use crate::front2::check::{Records, answer_impls};
use crate::front2::heads::{Store, Want};
use crate::front2::keys::{Keys, checker_of};
use crate::front2::reads::Read;
use crate::front2::source::NamesSource;
use crate::front2::tables::view::BodyHeadFacts;
use crate::front2::types::{HeadsArity, Why};
use crate::guarded::{Covariant, dedup_sorted};

/// A field with no row in `at` (its regions not known).
pub const NO_ROW: (u32, u32) = (u32::MAX, 0);

/// The most nodes one field's type may have walked (rule 18): past it, no row.
const MOST_NODES: u32 = 4096;

/// Limit speculative reservation from head and type-table lengths. Vectors can still grow.
const MAX_INITIAL_ROWS: usize = 4096;

/// The declaration-order count is independent of whether the richer field lifetime analysis
/// succeeds. Recursive references use this fact as soon as the ADT's generics have been made.
pub(crate) fn declared_lifetimes(v: &ZirBodyView<'_>) -> Result<u32, Why> {
    let mut count = 0;
    for &row in v.rows(v.list(head::GENERICS))? {
        count += u32::from(matches!(lf::GenericParam::decode(row)?, lf::GenericParam::Lifetime { .. }));
    }
    Ok(count)
}

/// Build the region rows alongside the erased fields from the very same lowered declaration,
/// each from the field's column in the head of `adt` (its checker key: `RegionFacts::field`,
/// filed by heads.rs from `adt_regions` before this is called). Flatten variant fields in
/// declaration order. A known empty field and an unread field have distinct entries,
/// including after serialization. A field whose column is not filed (the ADT's regions were
/// refused or not made) or whose type has a position no [`FieldRegion`] names has no row; a
/// column that does not line up with its field's type is refused by name ([`Unlaid::Shape`]).
#[expect(clippy::too_many_arguments, reason = "the head's names, keys, store, checker key, lowered syntax, kind, erased fields and allocator")]
pub(crate) fn freeze_field_regions<'n, 'a, S: NamesSource<'n>>(
    names: S,
    keys: &Keys,
    store: &Store<'n>,
    adt: tc::ItemKey,
    v: &ZirBodyView<'_>,
    kind: tc::AdtKind,
    fields: &[tc::Field],
    alloc: Alloc<'a>,
) -> Result<(u32, Covariant<'a, Vec<(u32, u32)>>, Covariant<'a, Vec<FieldRegion>>), Why> {
    let lifetimes = declared_lifetimes(v)?;
    // Each field's (variant, field within it, written type), in the erased fields' order: the
    // key its column is filed under (heads_regions.rs `FieldAt`; a struct's and a union's
    // fields are variant 0's).
    let mut written = Covariant::new(Vec::new(), alloc);
    let rows = v.rows(v.list(head::FIELDS))?;
    let key = |i: usize| u32::try_from(i).map_err(|_| Why::Unsupported("the ADT has more fields than a region column is keyed by", blaze_surface::Range::new(0, u32::try_from(v.item().len()).unwrap_or(u32::MAX))));
    if kind == tc::AdtKind::Enum {
        for (vi, &row) in rows.iter().enumerate() {
            for (fi, &f) in v.rows(lf::Variant::decode(row)?.fields)?.iter().enumerate() {
                with alloc = alloc { written.push((key(vi)?, key(fi)?, lf::Field::decode(f)?.ty)) };
            }
        }
    } else {
        for (fi, &f) in rows.iter().enumerate() {
            with alloc = alloc { written.push((0, key(fi)?, lf::Field::decode(f)?.ty)) };
        }
    }
    if written.len() != fields.len() {
        return Err(Why::Unsupported("the ADT's erased fields differ in count from its declared fields", blaze_surface::Range::new(0, u32::try_from(v.item().len()).unwrap_or(u32::MAX))));
    }
    let tys = store.tys.view();
    // The one region counter's facts: each declared count the names' (D155), what the column
    // was laid by in every store.
    let arity = HeadsArity { heads: &store.maps, opaques: &[], names };
    let reader = store.regions.reader(store.work_alloc());
    let mut at = Covariant::new(with alloc = alloc { Vec::with_capacity(fields.len().min(MAX_INITIAL_ROWS)) }, alloc);
    let mut list = Covariant::new(Vec::new(), alloc);
    for (field, &(variant, index, written_ty)) in fields.iter().zip(written.iter()) {
        let start = list.len();
        let Ok(col) = reader.field(adt, variant, index) else {
            with alloc = alloc { at.push(NO_ROW) };
            continue;
        };
        if col.ty() != field.ty {
            return Err(Why::Unsupported("a field's region column is not laid over the field's erased type", v.site(v.type_range(written_ty)?)?));
        }
        let row = with alloc = alloc {
            field_row(tys, field.ty, &arity, col.as_slice(), lifetimes, |region| list.push(region))
        };
        match row {
            Ok(()) => {
                if list.len() >= blaze_own::blaze_int::idx(u32::MAX) {
                    return Err(Why::Unsupported("the ADT has too many field region positions for its frozen head", v.site(v.type_range(written_ty)?)?));
                }
                with alloc = alloc { at.push((key(start)?, key(list.len() - start)?)) };
            }
            Err(Unlaid::Unnamed) => {
                list.truncate(start);
                with alloc = alloc { at.push(NO_ROW) };
            }
            // A head the counter needs and the store has not made: ask for it (the head is
            // made again after it), as for any head a head names.
            Err(Unlaid::Count(RegionError::NotKnown(n))) => {
                let item = match n.what {
                    Unknown::AdtLifetimes(k) | Unknown::OpaqueCaptures(k) | Unknown::TraitLifetimes(k) => k,
                    Unknown::AliasLifetimes { trait_, .. } => trait_,
                };
                let lib = keys.library_in(names, item).ok_or_else(|| Why::Unsupported(
                    "an item a field's type names has no library key for its lifetime count",
                    blaze_surface::Range::new(0, u32::try_from(v.item().len()).unwrap_or(u32::MAX)),
                ))?;
                return Err(Why::Need(lib));
            }
            Err(Unlaid::Count(_)) => {
                return Err(Why::Unsupported("a field's type could not be counted by the region counter", v.site(v.type_range(written_ty)?)?));
            }
            Err(Unlaid::Shape(what)) => return Err(Why::Unsupported(what, v.site(v.type_range(written_ty)?)?)),
        }
    }
    Ok((lifetimes, at, list))
}

/// Why [`field_row`] gave no row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unlaid {
    /// The type has a position no [`FieldRegion`] names (a projection, an opaque type, a body
    /// type, an inference or error node), or passed [`MOST_NODES`]: no row.
    Unnamed,
    /// The region counter could not count a node (a fact not filed, the table unreadable).
    Count(RegionError),
    /// The column does not line up with the type (its length, or a lifetime the ADT does not
    /// declare): a broken head, refused by name.
    Shape(&'static str),
}

impl From<tc::regions::NotKnown> for Unlaid {
    fn from(n: tc::regions::NotKnown) -> Unlaid {
        Unlaid::Count(RegionError::NotKnown(n))
    }
}

/// The next slot of the column as the field's region: `'static`; the ADT's lifetime `i` (of
/// `lifetimes`); a lifetime bound by a fn pointer of the field's type, numbered within the
/// field by first appearance of its `(binder, var)` (`late`), so two binders' variables are
/// two existentials.
fn take(col: &[Region], taken: &mut usize, lifetimes: u32, late: &mut Vec<(u32, u32)>, out: &mut impl FnMut(FieldRegion)) -> Result<(), Unlaid> using alloc: Alloc<'_> {
    let &r = col.get(*taken).ok_or(Unlaid::Shape("a field's region column has fewer slots than its type has positions"))?;
    *taken += 1;
    out(match r {
        Region::Static => FieldRegion::Static,
        Region::Param(i) if i < lifetimes => FieldRegion::Lifetime(i),
        Region::Param(_) => return Err(Unlaid::Shape("a field's region column names a lifetime parameter its ADT does not declare")),
        Region::Late { binder, var } => {
            let n = match late.iter().position(|&x| x == (binder, var)) {
                Some(n) => n,
                None => {
                    late.push((binder, var));
                    late.len() - 1
                }
            };
            FieldRegion::Bound(u32::try_from(n).map_err(|_| Unlaid::Unnamed)?)
        }
    });
    Ok(())
}

/// Walks the field's erased type `root` in the lowering's position order (pre-order, a node's
/// own positions before its children's, children left to right; an ADT's lifetimes before its
/// arguments), the order the column `col` is laid in: each node's own slots (the one counter,
/// `region_arity`) become its positions' regions, each type parameter `p` pushes `Arg(p)`,
/// onto `out`. A trait object's one position is its own slot; its traits' slots and a fn
/// item's arguments' are no position of the lowering's and are stepped over by the counter
/// (`slots`). Every slot must be taken, none past the column.
fn field_row<'a, F: Arity + ?Sized>(tys: tc::PTys<'_>, root: tc::PTy, arity: &F, col: &[Region], lifetimes: u32, mut out: impl FnMut(FieldRegion)) -> Result<(), Unlaid> using alloc: Alloc<'a> {
    let mut stack = Covariant::new(Vec::new(), alloc);
    let mut late = Covariant::new(Vec::new(), alloc);
    stack.push(root);
    let (mut taken, mut steps) = (0usize, 0u32);
    while let Some(t) = stack.pop() {
        steps += 1;
        if steps > MOST_NODES {
            return Err(Unlaid::Unnamed);
        }
        let node = *tys.region_node(t).map_err(Unlaid::Count)?;
        // Nodes whose positions no `FieldRegion` names, before the counter is asked of them.
        // `PNode::Alias` IS laid in pre-order (matching `RegionSlots` for unnormalized aliases
        // such as `Hit::root: &'b K::Root` and `Lazy::started: Option<Started<'a, F::Start, ...>>`),
        // while `FieldAliasGuard` in `borrows.rs` suppresses any field whose alias may normalize
        // in a specific body (preventing both `FieldRegionsUnaligned` and unsound slot remapping).
        if matches!(
            node,
            tc::PNode::Opaque(..)
                | tc::PNode::Closure { .. }
                | tc::PNode::Future(..)
                | tc::PNode::Coroutine { .. }
                | tc::PNode::Infer
                | tc::PNode::Error
        ) {
            return Err(Unlaid::Unnamed);
        }
        for _ in 0..region_arity(t, node, arity)? {
            take(col, &mut taken, lifetimes, &mut late, &mut out)?;
        }
        match node {
            tc::PNode::Ref(_, inner) | tc::PNode::OutRef(inner) | tc::PNode::Ptr(_, inner) | tc::PNode::Slice(inner) | tc::PNode::Pat(inner, _) | tc::PNode::Array(inner, _) => stack.push(inner),
            // Pre-order child walk matching `RegionCol` / `RegionSlots` (`blaze_borrow::Columns`).
            tc::PNode::Tuple(l)
            | tc::PNode::Record(_, l)
            | tc::PNode::Union(l)
            | tc::PNode::FnPtr(l, _)
            | tc::PNode::Adt(_, l)
            | tc::PNode::Alias { args: l, .. }
            | tc::PNode::Dynamic(l)
            | tc::PNode::FnDef(_, l)
            | tc::PNode::ExTrait(_, l) => {
                for &a in tys.region_list(l).map_err(Unlaid::Count)?.iter().rev() {
                    stack.push(a);
                }
            }
            tc::PNode::ExProj { args, term, .. } => {
                stack.push(term);
                for &a in tys.region_list(args).map_err(Unlaid::Count)?.iter().rev() {
                    stack.push(a);
                }
            }
            tc::PNode::Param(p) => out(FieldRegion::Arg(p)),
            tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Str
            | tc::PNode::Never
            | tc::PNode::ConstValue { .. }
            | tc::PNode::ConstParam(_)
            | tc::PNode::ExAuto(_)
            | tc::PNode::Opaque(..)
            | tc::PNode::Closure { .. }
            | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. }
            | tc::PNode::Infer
            | tc::PNode::Error
            // An extern type has no generics, so no region position.
            | tc::PNode::Foreign(_) => {}
        }
    }
    if taken != col.len() {
        return Err(Unlaid::Shape("a field's region column has more slots than its type has positions"));
    }
    Ok(())
}

/// Which of `adt`'s arguments its one `Copy` impl needs to be `Copy`, pushed onto `need` (one
/// per argument of the record's list); `Ok(Some((start, len)))` into `need`, `Ok(None)` when
/// the impl is of no form the rule reads (not exactly one impl, another clause: every argument
/// must then be `Copy`, the derive's rule), nothing left pushed. `copy_answered` is the
/// selection's `Copy` answer: only a YES is read. A head or fact that could not be read is the
/// error, never "no row" (that asked every argument to be `Copy` on no answer, refusing a valid
/// copy as a move).
pub fn copy_args_of<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: super::BorrowLangs,
    adt: tc::ItemKey,
    copy_answered: Option<bool>,
    need: &mut Covariant<'a, Vec<bool>>,
    alloc: Alloc<'a>,
) -> Result<Option<(u32, u32)>, FactUnread> {
    let mut scratch = Covariant::new(Vec::new(), alloc);
    let known = with alloc = alloc {
        copy_requirements(r, langs, adt, copy_answered, &mut scratch)?
    };
    if !known {
        return Ok(None);
    }
    let limit = |_| FactUnread::Bound { item: adt, what: "the Copy argument column", most: u32::MAX };
    let start = u32::try_from(need.len()).map_err(limit)?;
    let len = u32::try_from(scratch.len()).map_err(limit)?;
    if start.checked_add(len).is_none() {
        return Err(FactUnread::Bound { item: adt, what: "the Copy argument column", most: u32::MAX });
    }
    with alloc = need.get().1 { need.extend_from_slice(&scratch) };
    Ok(Some((start, len)))
}

fn copy_requirements<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: super::BorrowLangs,
    adt: tc::ItemKey,
    copy_answered: Option<bool>,
    need: &mut Vec<bool>,
) -> Result<bool, FactUnread> using alloc: Alloc<'_> {
    if copy_answered != Some(true) {
        return Ok(false);
    }
    let Some(copy) = langs.copy else { return Ok(false) };
    let Some(impls) = answer_impls(r, copy, tc::Shape::Adt(adt)) else { return Ok(false) };
    let &[imp] = impls.as_slice() else { return Ok(false) };
    if !r.store.impls.contains_key(&imp) {
        let lib = r.keys.library_in(r.names, imp).ok_or(FactUnread::Unmade { item: imp, why: AdtUnmade::NoLibraryKey, what: "a `Copy` impl's head" })?;
        super::ensure_fact(r, imp, Want::Impl(lib), "a `Copy` impl's head")?;
    }
    Ok(read_copy_impl(&*r.store, langs, adt, imp, need)?.is_some())
}

/// [`copy_args_of`]'s read of `Copy` impl `imp` of `adt`: `Ok(None)` for a form the rule does
/// not read, the error for a row or column that did not read.
fn read_copy_impl(
    store: &Store<'_>,
    langs: super::BorrowLangs,
    adt: tc::ItemKey,
    imp: tc::ItemKey,
    need: &mut Vec<bool>,
) -> Result<Option<()>, FactUnread> using alloc: Alloc<'_> {
    let Some(copy) = langs.copy else { return Ok(None) };
    let tys = store.tys.view();
    let table = |error| FactUnread::Table { item: Some(imp), what: "a `Copy` impl's header and clauses", error };
    let unmade = |item, what| FactUnread::Unmade { item, why: AdtUnmade::NoRow, what };
    let head = store.impls.get(&imp).ok_or(unmade(imp, "a `Copy` impl's head"))?;
    let tc::PNode::Adt(k, l) = tys.node(head.self_ty).map_err(table)? else { return Ok(None) };
    if k != adt {
        return Ok(None);
    }
    let args = tys.list(l).map_err(table)?;
    // Per argument: the impl's type or const parameter it is (distinct).
    let mut param_of = Covariant::new(Vec::new(), alloc);
    let mut const_of = Covariant::new(Vec::new(), alloc);
    for &a in args {
        match tys.node(a).map_err(table)? {
            tc::PNode::Param(p) => {
                if param_of.contains(&Some(p)) {
                    return Ok(None);
                }
                param_of.push(Some(p));
                const_of.push(None);
            }
            tc::PNode::ConstParam(cp) => {
                param_of.push(None);
                const_of.push(Some(cp));
            }
            tc::PNode::ConstValue { .. } => {
                param_of.push(None);
                const_of.push(None);
            }
            tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
            | tc::PNode::Never | tc::PNode::Tuple(..) | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::Ref(..)
            | tc::PNode::OutRef(..) | tc::PNode::Ptr(..) | tc::PNode::Array(..) | tc::PNode::Slice(..)
            | tc::PNode::Pat(..) | tc::PNode::Adt(..) | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..)
            | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. }
            | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error | tc::PNode::Dynamic(..)
            | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..) => return Ok(None),
        }
    }
    let start = need.len();
    for _ in args {
        need.push(false);
    }
    let mut cloned = Covariant::new(Vec::new(), alloc);
    let [sized, meta_sized, pointee_sized, destruct] = langs.relates_nothing;
    let sized = sized.or_else(|| store.sized.map(checker_of));
    let adt_preds = store.preds.get(&adt).ok_or(unmade(adt, "the predicates of an ADT with a `Copy` impl"))?;
    // Always verify that `imp`'s self-type ADT lifetime slots are unconstrained (distinct
    // `Region::Param`s). If the impl fixes `'static` (e.g. `Copy for StaticToken<'static, T>`),
    // equates two lifetimes (e.g. `Copy for SamePair<'a, 'a, T>`), or constrains lifetimes nested
    // inside type arguments (e.g. `Copy for NestedRef<'a, &'a u8>`), return `Ok(None)` so
    // region-aware `inst_is_copy` enforces the exact lifetime obligations.
    let adt_lts = blaze_own::blaze_int::idx(store.adts.get(&adt).ok_or(unmade(adt, "an ADT with a `Copy` impl"))?.lifetimes);
    let mut lt_map = Covariant::new(Vec::new(), alloc);
    {
        let reader = store.regions.reader(store.work_alloc());
        match reader.impl_header(imp) {
            Ok((self_col, _)) => {
                let self_slice = self_col.as_slice();
                if self_slice.len() != adt_lts {
                    return Ok(None);
                }
                for (j, &r) in self_slice.iter().enumerate() {
                    let Region::Param(imp_p) = r else {
                        return Ok(None);
                    };
                    let pi = blaze_own::blaze_int::idx(imp_p);
                    if lt_map.len() <= pi {
                        lt_map.resize(pi + 1, None);
                    }
                    if let Some(entry) = lt_map.as_mut_slice().get_mut(pi) {
                        if entry.is_some() {
                            return Ok(None);
                        }
                        *entry = Some(u32::try_from(j).map_err(|_| FactUnread::Malformed { item: imp, what: "a Copy impl's lifetime index" })?);
                    }
                }
            }
            Err(unread) if adt_lts > 0 => {
                return Err(FactUnread::Regions { what: "a `Copy` impl's self type, for its lifetime bounds", unread });
            }
            Err(_) => {}
        }
    }
    for c in store.preds.get(&imp).ok_or(unmade(imp, "a `Copy` impl's predicates"))?.clauses.iter() {
        if let tc::PClause::RegionOutlives { long, short } = *c {
            let map_reg = |r: Region| -> Option<Region> {
                match r {
                    Region::Static => Some(Region::Static),
                    Region::Param(p) => lt_map.as_slice().get(blaze_own::blaze_int::idx(p)).copied().flatten().map(Region::Param),
                    Region::Late { .. } => None,
                }
            };
            let (Some(adt_long), Some(adt_short)) = (map_reg(long), map_reg(short)) else { return Ok(None) };
            if adt_long == Region::Static
                || adt_long == adt_short
                || adt_preds.clauses.iter().any(|ac| {
                    matches!(*ac, tc::PClause::RegionOutlives { long: al, short: as_ } if al == adt_long && as_ == adt_short)
                })
            {
                continue;
            }
            return Ok(None);
        }
        if let tc::PClause::TypeOutlives { ty, region } = *c {
            // A `T: 'r` clause already required by the ADT's own predicates (e.g.
            // `struct ReflectVtable<T: 'static, A>` with `impl<T: 'static, A> Copy`) is
            // implied by well-formedness of any value of the ADT.
            let implied = if let tc::PNode::Param(p) = tys.node(ty).map_err(table)? {
                param_of.iter().position(|&q| q == Some(p))
            } else {
                None
            }
            .is_some_and(|j| {
                adt_preds.clauses.iter().any(|ac| {
                    matches!(
                        *ac,
                        tc::PClause::TypeOutlives { ty: aty, region: ar }
                            if ar == region && matches!(tys.node(aty), Ok(tc::PNode::Param(q)) if blaze_own::blaze_int::idx(q) == j)
                    )
                })
            });
            if implied {
                continue;
            }
            return Ok(None);
        }
        let tc::PClause::Trait { trait_, args: cargs } = *c else { return Ok(None) };
        // `PointeeSized` and `Destruct` hold for every type and ask nothing of the arguments.
        if Some(trait_) == pointee_sized || Some(trait_) == destruct {
            continue;
        }
        // Any trait clause already required by the ADT's own predicates (with impl params mapped
        // to the ADT's) is implied by well-formedness of any value of the ADT.
        if trait_clause_in_preds(tys, trait_, cargs, &param_of, &const_of, &adt_preds.clauses) {
            continue;
        }
        let &[self_ty] = tys.list(cargs).map_err(table)? else { return Ok(None) };
        let tc::PNode::Param(p) = tys.node(self_ty).map_err(table)? else { return Ok(None) };
        let Some(j) = param_of.iter().position(|&q| q == Some(p)) else { return Ok(None) };
        if trait_ == copy {
            let Some(slot) = need.as_mut_slice().get_mut(start + j) else { return Ok(None) };
            *slot = true;
        } else if Some(trait_) == meta_sized {
            // `Sized: MetaSized`: if the ADT bounds param `j` by `Sized`, `MetaSized` holds.
            let bounded = sized.is_some_and(|s| adt_param_has_trait(tys, &adt_preds.clauses, s, j));
            if !bounded {
                return Ok(None);
            }
        } else if langs.clone == Some(trait_) {
            cloned.push(j);
        } else {
            return Ok(None);
        }
    }
    // `T: Clone` asks nothing more only beside `T: Copy`.
    if cloned.iter().any(|&j| need.as_slice().get(start + j) != Some(&true)) {
        return Ok(None);
    }
    Ok(Some(()))
}

fn adt_param_has_trait(tys: tc::PTys<'_>, clauses: &[tc::PClause], want_trait: tc::ItemKey, j: usize) -> bool {
    let Ok(j_u32) = u32::try_from(j) else { return false };
    clauses.iter().any(|ac| match *ac {
        tc::PClause::Trait { trait_, args } if trait_ == want_trait => match tys.list(args) {
            Ok(&[t]) => matches!(tys.node(t), Ok(tc::PNode::Param(q)) if q == j_u32),
            Ok(_) | Err(_) => false,
        },
        tc::PClause::Trait { .. } | tc::PClause::Projection { .. } | tc::PClause::Const { .. } | tc::PClause::ForFields { .. }
        | tc::PClause::RowLacks { .. } | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. } => false,
    })
}

fn trait_clause_in_preds(
    tys: tc::PTys<'_>,
    want_trait: tc::ItemKey,
    want_args: tc::List,
    param_of: &[Option<u32>],
    const_of: &[Option<u32>],
    adt_clauses: &[tc::PClause],
) -> bool {
    let Ok(w_list) = tys.list(want_args) else { return false };
    for ac in adt_clauses {
        let tc::PClause::Trait { trait_, args } = *ac else { continue };
        if trait_ != want_trait {
            continue;
        }
        let Ok(a_list) = tys.list(args) else { continue };
        if w_list.len() != a_list.len() {
            continue;
        }
        let mut budget = 64u32;
        if w_list.iter().zip(a_list.iter()).all(|(&w, &a)| mapped_pty_eq(tys, w, a, param_of, const_of, &mut budget)) {
            return true;
        }
    }
    false
}

fn mapped_pty_eq(
    tys: tc::PTys<'_>,
    imp_ty: tc::PTy,
    adt_ty: tc::PTy,
    param_of: &[Option<u32>],
    const_of: &[Option<u32>],
    budget: &mut u32,
) -> bool {
    let mut stack = [(tc::PTy(0), tc::PTy(0)); 64];
    let mut top = 1usize;
    if let Some(first) = stack.first_mut() {
        *first = (imp_ty, adt_ty);
    }
    let push = |stack: &mut [(tc::PTy, tc::PTy); 64], top: &mut usize, pair: (tc::PTy, tc::PTy)| -> bool {
        let Some(slot) = stack.get_mut(*top) else { return false };
        *slot = pair;
        *top += 1;
        true
    };
    while top > 0 {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        top -= 1;
        let Some(&(it, at)) = stack.get(top) else { return false };
        let (Ok(in_), Ok(an)) = (tys.node(it), tys.node(at)) else { return false };
        match (in_, an) {
            (tc::PNode::Param(p), tc::PNode::Param(q)) => {
                if usize::try_from(q).ok().and_then(|qi| param_of.get(qi)).copied() != Some(Some(p)) {
                    return false;
                }
            }
            (tc::PNode::ConstParam(p), tc::PNode::ConstParam(q)) => {
                if usize::try_from(q).ok().and_then(|qi| const_of.get(qi)).copied() != Some(Some(p)) {
                    return false;
                }
            }
            (tc::PNode::Adt(k1, l1), tc::PNode::Adt(k2, l2)) if k1 == k2 => {
                let (Ok(a), Ok(b)) = (tys.list(l1), tys.list(l2)) else { return false };
                if a.len() != b.len() {
                    return false;
                }
                for (&x, &y) in a.iter().zip(b.iter()) {
                    if !push(&mut stack, &mut top, (x, y)) {
                        return false;
                    }
                }
            }
            (tc::PNode::Tuple(l1), tc::PNode::Tuple(l2)) => {
                let (Ok(a), Ok(b)) = (tys.list(l1), tys.list(l2)) else { return false };
                if a.len() != b.len() {
                    return false;
                }
                for (&x, &y) in a.iter().zip(b.iter()) {
                    if !push(&mut stack, &mut top, (x, y)) {
                        return false;
                    }
                }
            }
            (tc::PNode::Ref(m1, i1), tc::PNode::Ref(m2, i2)) if m1 == m2 => {
                if !push(&mut stack, &mut top, (i1, i2)) {
                    return false;
                }
            }
            (tc::PNode::Ptr(m1, i1), tc::PNode::Ptr(m2, i2)) if m1 == m2 => {
                if !push(&mut stack, &mut top, (i1, i2)) {
                    return false;
                }
            }
            (tc::PNode::Slice(i1), tc::PNode::Slice(i2)) => {
                if !push(&mut stack, &mut top, (i1, i2)) {
                    return false;
                }
            }
            (tc::PNode::Array(i1, c1), tc::PNode::Array(i2, c2)) => {
                if !push(&mut stack, &mut top, (c1, c2)) || !push(&mut stack, &mut top, (i1, i2)) {
                    return false;
                }
            }
            (a, b)
                if a == b
                    && !matches!(
                        a,
                        tc::PNode::Param(_)
                            | tc::PNode::ConstParam(_)
                            | tc::PNode::Adt(..)
                            | tc::PNode::Tuple(_)
                            | tc::PNode::Ref(..)
                            | tc::PNode::Ptr(..)
                            | tc::PNode::Slice(_)
                            | tc::PNode::Array(..)
                    ) => {}
            (tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
            | tc::PNode::Never | tc::PNode::Tuple(..) | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::Ref(..)
            | tc::PNode::OutRef(..) | tc::PNode::Ptr(..) | tc::PNode::Array(..) | tc::PNode::Slice(..)
            | tc::PNode::Pat(..) | tc::PNode::Adt(..) | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..)
            | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Param(..)
            | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error
            | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..)
            | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..), _) => return false,
        }
    }
    true
}

/// The most ADTs one structural `needs_drop` walk visits (rule 18): past it, the root is taken
/// as unconditionally needing drop (conservative, never unsound).
const MOST_DROP_ADTS: usize = 256;
const MOST_DROP_NODES: u32 = 4096;

/// Whether `adt` implements `Copy` unconditionally (for every well-formed instantiation, so
/// `Copy` implies no `Drop` impl and no dropping fields, rustc E0184/E0204).
fn is_uncond_copy<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: super::BorrowLangs,
    adt: tc::ItemKey,
    copy_answered: Option<bool>,
    scratch: &mut Vec<bool>,
    alloc: Alloc<'a>,
) -> Result<bool, FactUnread> {
    scratch.clear();
    with alloc = alloc {
        Ok(copy_requirements(r, langs, adt, copy_answered, scratch)?
            && scratch.iter().all(|&needs_copy| !needs_copy))
    }
}

/// Structural drop summary for an ADT ([`drop_facts_of`]).
pub(super) struct DropFactsSummary {
    pub(super) needs_drop: bool,
    pub(super) drop_args: Option<(u32, u32)>,
    pub(super) drop_strict: Option<(u32, u32)>,
    pub(super) drop_lifetimes: Option<(u32, u32)>,
}

fn all_param_bits(generics: u32) -> u64 {
    if generics >= 64 { u64::MAX } else { (1u64 << generics) - 1 }
}

/// Bitmask of `adt`'s generic arguments (`0..generics`) that are NOT marked `#[may_dangle]` on
/// `adt`'s unique `Drop` impl (RFC 1327): bit `j` set means dropping `adt` may inspect arbitrary
/// lifetimes inside argument `j`. `all_param_bits(generics)` (every argument strict, Rust's
/// default without `#[may_dangle]`) when the impl's header gives no mask; the impl's head not
/// made is the body's refusal, kept in `unread` (before, a dropped `bool`).
fn drop_impl_strict_mask<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: super::BorrowLangs,
    adt: tc::ItemKey,
    generics: u32,
    unread: &mut Option<FactUnread>,
) -> u64 {
    let all = all_param_bits(generics);
    if generics == 0 || generics > 64 {
        return all;
    }
    let Some(drop_tr) = langs.drop else { return all };
    let Some(impls) = answer_impls(r, drop_tr, tc::Shape::Adt(adt)) else { return all };
    let &[imp] = impls.as_slice() else { return all };
    if !r.store.impls.contains_key(&imp) {
        let what = "an ADT's `Drop` impl, for its `#[may_dangle]` arguments";
        let Some(lib) = r.keys.library_in(r.names, imp) else {
            super::note_unread(unread, FactUnread::Unmade { item: imp, why: AdtUnmade::NoLibraryKey, what });
            return all;
        };
        if super::noted(unread, super::ensure_fact(r, imp, Want::Impl(lib), what)).is_none() {
            return all;
        }
    }
    let Some(lib) = r.keys.library_in(r.names, imp) else { return all };
    let Some(item) = r.names.signature_text_of(lib) else { return all };
    if !item.text.contains("may_dangle") {
        return all;
    }
    let Some(krate) = r.names.crate_of(lib) else { return all };
    let edition = r.names.edition_of(krate).unwrap_or(blaze_surface::Edition::E2024);
    let Ok(md_mask) = blaze_zir::impl_may_dangle_params(item.text, edition) else {
        return all;
    };
    if md_mask == 0 {
        return all;
    }
    let tys = r.store.tys.view();
    let Some(head) = r.store.impls.get(&imp) else { return all };
    let Ok(tc::PNode::Adt(k, l)) = tys.node(head.self_ty) else { return all };
    if k != adt {
        return all;
    }
    let Ok(args) = tys.list(l) else { return all };
    let mut strict = all;
    for (j, &a) in args.iter().enumerate() {
        if j < 64 {
            if let Ok(tc::PNode::Param(p)) = tys.node(a) {
                if p < 64 && (md_mask & (1u64 << p)) != 0 {
                    strict &= !(1u64 << j);
                }
            }
        }
    }
    strict
}

/// Collects every `PNode::Param(p)` appearing anywhere inside `root` (even behind references or
/// pointers) into `strict_params` (RFC 1327: a strict `Drop` impl can inspect any lifetime inside
/// its non-`#[may_dangle]` argument).
fn collect_strict_params(
    tys: tc::PTys<'_>,
    root: tc::PTy,
    generics: u32,
    strict_params: &mut u64,
    scratch: &mut Vec<tc::PTy>,
) -> bool using alloc: Alloc<'_> {
    scratch.clear();
    scratch.push(root);
    let mut steps = 0u32;
    while let Some(ty) = scratch.pop() {
        steps += 1;
        if steps > MOST_DROP_NODES {
            *strict_params = all_param_bits(generics);
            return false;
        }
        match tys.node(ty) {
            Ok(tc::PNode::Param(p)) => {
                if p < generics && p < 64 {
                    *strict_params |= 1u64 << p;
                }
            }
            Ok(
                tc::PNode::Ref(_, i)
                | tc::PNode::Ptr(_, i)
                | tc::PNode::Slice(i)
                | tc::PNode::Array(i, _)
                | tc::PNode::Pat(i, _),
            ) => scratch.push(i),
            Ok(
                tc::PNode::Tuple(l)
                | tc::PNode::Record(_, l)
                | tc::PNode::Union(l)
                | tc::PNode::FnPtr(l, _)
                | tc::PNode::Adt(_, l)
                | tc::PNode::Opaque(_, l)
                | tc::PNode::FnDef(_, l)
                | tc::PNode::Dynamic(l)
                | tc::PNode::ExTrait(_, l),
            ) => {
                if let Ok(es) = tys.list(l) {
                    scratch.extend_from_slice(es);
                }
            }
            Ok(tc::PNode::Alias { args, .. }) => {
                if let Ok(es) = tys.list(args) {
                    scratch.extend_from_slice(es);
                }
            }
            Ok(tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
            | tc::PNode::Never | tc::PNode::OutRef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. } | tc::PNode::Infer | tc::PNode::Error | tc::PNode::ConstValue { .. }
            | tc::PNode::ConstParam(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..)) | Err(_) => {}
        }
    }
    true
}

/// Marks every `Region::Param(lp)` with `lp < lifetimes` appearing in `slice` into `mask`.
fn mark_region_params(slice: &[Region], lifetimes: u32, mask: &mut u64) {
    for &r in slice {
        if let Region::Param(lp) = r {
            if lp < lifetimes && lp < 64 {
                *mask |= 1u64 << lp;
            }
        }
    }
}

/// Counts total region slots occupied by `root` in pre-order (matching `RegionCol`), using
/// `region_arity` per node. Returns `None` if any node cannot be counted or exceeds `MOST_DROP_NODES`.
fn subtree_region_count(tys: tc::PTys<'_>, root: tc::PTy, arity: &impl Arity, scratch: &mut Vec<tc::PTy>) -> Option<usize> using alloc: Alloc<'_> {
    scratch.clear();
    scratch.push(root);
    let mut total = 0usize;
    let mut steps = 0u32;
    while let Some(t) = scratch.pop() {
        steps += 1;
        if steps > MOST_DROP_NODES {
            return None;
        }
        let node = tys.node(t).ok()?;
        let own = usize::try_from(region_arity(t, node, arity).ok()?).ok()?;
        total = total.checked_add(own)?;
        match node {
            tc::PNode::Ref(_, i) | tc::PNode::Ptr(_, i) | tc::PNode::Slice(i) | tc::PNode::Pat(i, _) | tc::PNode::Array(i, _) => scratch.push(i),
            tc::PNode::Tuple(l)
            | tc::PNode::Record(_, l)
            | tc::PNode::Union(l)
            | tc::PNode::FnPtr(l, _)
            | tc::PNode::Adt(_, l)
            | tc::PNode::Alias { args: l, .. }
            | tc::PNode::Dynamic(l)
            | tc::PNode::FnDef(_, l)
            | tc::PNode::Opaque(_, l)
            | tc::PNode::ExTrait(_, l) => {
                scratch.extend_from_slice(tys.list(l).ok()?);
            }
            tc::PNode::ExProj { args, term, .. } => {
                scratch.push(term);
                scratch.extend_from_slice(tys.list(args).ok()?);
            }
            tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
            | tc::PNode::Never | tc::PNode::OutRef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. } | tc::PNode::Param(..) | tc::PNode::Infer | tc::PNode::Error
            | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..) => {}
        }
    }
    Some(total)
}

struct DropNode {
    key: tc::ItemKey,
    fixed: Option<(bool, u64)>,
    generics: u32,
    lifetimes: u32,
    uncond: bool,
    params: u64,
    has_drop_impl: bool,
    strict_params: u64,
    drop_lts: u64,
}

/// Single classification of one ADT node during [`drop_facts_of`]'s fixed-point walk.
/// Both `fixed` (`needs_drop`) and `init_drop_lts` (`drop_lts`) derive from this enum so an
/// explicit `Drop` impl (or unmade / overflowed ADT) always takes precedence over the
/// plain-union field exemption.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DropNodeClass {
    /// Inert (`ManuallyDrop`, `PhantomData`) or unconditionally `Copy`: no drop glue, no drop lifetimes.
    InertOrCopy,
    /// Explicit `Drop` impl, unknown `Drop` impl, unmade head, or >64 type/const generics:
    /// unconditionally needs drop and conservatively observes all declared lifetimes.
    ConservativeDrop,
    /// Plain `union` without an explicit `Drop` impl: fields are never dropped.
    PlainUnion,
    /// Struct or enum without an explicit `Drop` impl: drop glue and lifetimes derive from fields.
    Structural,
}

fn classify_drop_node(
    inert: bool,
    uncond_copy: bool,
    made: bool,
    union: bool,
    generics: u32,
    drop_impl: Option<bool>,
) -> DropNodeClass {
    if inert || uncond_copy {
        DropNodeClass::InertOrCopy
    } else if !made || drop_impl != Some(false) {
        DropNodeClass::ConservativeDrop
    } else if union {
        DropNodeClass::PlainUnion
    } else if generics > 64 {
        DropNodeClass::ConservativeDrop
    } else {
        DropNodeClass::Structural
    }
}

fn drop_node_initial(class: DropNodeClass, lifetimes: u32) -> (Option<(bool, u64)>, u64) {
    match class {
        DropNodeClass::InertOrCopy | DropNodeClass::PlainUnion => (Some((false, 0)), 0),
        DropNodeClass::ConservativeDrop => (Some((true, 0)), all_param_bits(lifetimes)),
        DropNodeClass::Structural => {
            let init_lts = if lifetimes > 64 { all_param_bits(lifetimes) } else { 0 };
            (None, init_lts)
        }
    }
}

/// Structural drop summary for `adt`: `needs_drop`, `drop_args`, `drop_strict` (RFC 1327), and
/// `drop_lifetimes` (which declared lifetime parameters of `adt` are actually observed by drop).
/// Computes a bounded fixed point over ADTs reachable from `adt`'s fields in dropping positions
/// and files a `BorrowAdt` (`DROP_ADT_DETAIL`) read row for each nested ADT inspected (rule 21).
#[expect(clippy::too_many_arguments, reason = "the ADT's already-queried Copy/Drop facts and output buffers")]
pub(super) fn drop_facts_of<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: super::BorrowLangs,
    adt: tc::ItemKey,
    adt_drop_impl: Option<bool>,
    adt_uncond_copy: bool,
    need: &mut Covariant<'a, Vec<bool>>,
    strict_need: &mut Covariant<'a, Vec<bool>>,
    lt_need: &mut Covariant<'a, Vec<bool>>,
    reads: &mut Covariant<'a, Vec<Read>>,
    unread: &mut Option<FactUnread>,
    alloc: Alloc<'a>,
) -> DropFactsSummary {
    let is_inert = |k: tc::ItemKey| langs.manually_drop == Some(k) || langs.phantom_data == Some(k);
    if is_inert(adt) || adt_uncond_copy {
        let (generics, lifetimes) = BodyHeadFacts::new(&*r.store, r.names).adt(adt).map_or((0, 0), |row| (row.generics, row.lifetimes));
        let (needs_drop, drop_args) = push_drop_mask(generics, 0, need);
        let drop_strict = push_bool_mask(generics, 0, strict_need);
        let drop_lifetimes = if lifetimes <= 64 { push_bool_mask(lifetimes, 0, lt_need) } else { None };
        return DropFactsSummary { needs_drop, drop_args, drop_strict, drop_lifetimes };
    }
    let Some(root_row) = BodyHeadFacts::new(&*r.store, r.names).adt(adt) else {
        return DropFactsSummary { needs_drop: true, drop_args: None, drop_strict: None, drop_lifetimes: None };
    };
    let root_generics = root_row.generics;
    let root_lifetimes = root_row.lifetimes;
    if adt_drop_impl == Some(true) {
        let strict_mask = drop_impl_strict_mask(r, langs, adt, root_generics, unread);
        let drop_strict = if root_generics <= 64 { push_bool_mask(root_generics, strict_mask, strict_need) } else { None };
        return DropFactsSummary { needs_drop: true, drop_args: None, drop_strict, drop_lifetimes: None };
    }
    if adt_drop_impl != Some(false) {
        return DropFactsSummary { needs_drop: true, drop_args: None, drop_strict: None, drop_lifetimes: None };
    }
    if root_row.kind == tc::AdtKind::Union {
        let (needs_drop, drop_args) = push_drop_mask(root_generics, 0, need);
        let drop_strict = push_bool_mask(root_generics, 0, strict_need);
        let drop_lifetimes = if root_lifetimes <= 64 { push_bool_mask(root_lifetimes, 0, lt_need) } else { None };
        return DropFactsSummary { needs_drop, drop_args, drop_strict, drop_lifetimes };
    }
    if root_generics > 64 {
        return DropFactsSummary { needs_drop: true, drop_args: None, drop_strict: None, drop_lifetimes: None };
    }

    // Discover reachable ADTs in dropping positions (BFS, bounded by MOST_DROP_ADTS).
    let mut nodes = Covariant::new(Vec::new(), alloc);
    with alloc = alloc {
        nodes.push(DropNode {
            key: adt,
            fixed: None,
            generics: root_generics,
            lifetimes: root_lifetimes,
            uncond: false,
            params: 0,
            has_drop_impl: false,
            strict_params: 0,
            drop_lts: 0,
        });
    }
    let mut cursor = 0usize;
    let mut capped = false;
    let mut field_tys = Covariant::new(Vec::new(), alloc);
    let mut field_spans = Covariant::new(Vec::new(), alloc);
    let mut ty_stack = Covariant::new(Vec::new(), alloc);
    let mut lt_stack = Covariant::new(Vec::new(), alloc);
    let mut strict_stack = Covariant::new(Vec::new(), alloc);
    let mut copy_scratch = Covariant::new(Vec::new(), alloc);

    while let Some(key) = nodes.as_slice().get(cursor).map(|n| n.key) {
        let is_root = cursor == 0;
        let inert = is_inert(key);
        // A nested ADT's head and its `Copy` and `Drop` answers: one not read is the body's
        // refusal (`unread`), the walk going on under the conservative answer only so every
        // read row is filed (before, each was dropped and the summary decided without it).
        if !is_root && !r.store.adts.contains_key(&key) {
            match r.keys.library_in(r.names, key) {
                Some(lib) => {
                    super::noted(unread, super::ensure_fact(r, key, Want::Adt(lib), "an ADT a drop summary reaches"));
                }
                None => super::note_unread(unread, FactUnread::Unmade { item: key, why: AdtUnmade::NoLibraryKey, what: "an ADT a drop summary reaches" }),
            }
        }
        let uncond_copy = if is_root {
            adt_uncond_copy
        } else if inert {
            false
        } else {
            let copy_impl = match super::has_impl(r, langs.copy, key) {
                Ok(has) => Some(has),
                Err(super::ImplsUnknown::NoLangItem) => Some(false),
                Err(why) => {
                    super::note_unread(unread, FactUnread::Impls { adt: key, fact: "Copy", why });
                    None
                }
            };
            super::noted(unread, is_uncond_copy(r, langs, key, copy_impl, &mut copy_scratch, alloc)).unwrap_or(false)
        };
        let drop_impl = if is_root {
            adt_drop_impl
        } else if inert || uncond_copy || langs.drop.is_none() {
            Some(false)
        } else {
            match super::has_impl(r, langs.drop, key) {
                Ok(has) => Some(has),
                Err(why) => {
                    super::note_unread(unread, FactUnread::Impls { adt: key, fact: "Drop", why });
                    None
                }
            }
        };
        let (made, union, generics, lifetimes) = match BodyHeadFacts::new(&*r.store, r.names).adt(key) {
            Some(row) => (true, row.kind == tc::AdtKind::Union, row.generics, row.lifetimes),
            None => (false, false, 0, 0),
        };
        let impl_strict = if drop_impl == Some(true) {
            drop_impl_strict_mask(r, langs, key, generics, unread)
        } else if !made || generics > 64 || drop_impl.is_none() {
            all_param_bits(generics)
        } else {
            0
        };
        let fields_start = field_tys.len();
        let mut fhash = tc::StableHasher::new("blaze-ladder front2 borrow drop fields v3");
        fhash.u64(impl_strict);
        fhash.u32(lifetimes);
        if let Some(row) = BodyHeadFacts::new(&*r.store, r.names).adt(key) {
            let tys = r.store.tys.view();
            let reader = r.store.regions.reader(r.store.work_alloc());
            fhash.u32(u32::try_from(row.fields.len()).unwrap_or(u32::MAX));
            for (vi, v) in row.variants.iter().enumerate() {
                let Some(fields) = row.fields.as_slice().get(v.fields.range()) else {
                    super::note_unread(unread, FactUnread::Malformed { item: key, what: "ADT variant field range" });
                    fhash.tag(0xff);
                    break;
                };
                for (fi, f) in fields.iter().enumerate() {
                    let v_idx = u32::try_from(vi).unwrap_or(u32::MAX);
                    let f_idx = u32::try_from(fi).unwrap_or(u32::MAX);
                    with alloc = alloc { field_tys.push((f.ty, v_idx, f_idx)) };
                    let mut hb = MOST_DROP_NODES;
                    with alloc = alloc {
                        hash_pty_for_drop(tys, f.ty, &mut fhash, &mut hb, &mut ty_stack);
                    }
                    if lifetimes > 0 {
                        match reader.field(key, v_idx, f_idx) {
                            Ok(col) if col.ty() == f.ty => {
                                fhash.tag(1);
                                fhash.u32(u32::try_from(col.as_slice().len()).unwrap_or(u32::MAX));
                                for &reg in col.as_slice() {
                                    match reg {
                                        Region::Static => fhash.tag(0),
                                        Region::Param(p) => {
                                            fhash.tag(1);
                                            fhash.u32(p);
                                        }
                                        Region::Late { binder, var } => {
                                            fhash.tag(2);
                                            fhash.u32(binder);
                                            fhash.u32(var);
                                        }
                                    }
                                }
                            }
                            Ok(_) | Err(_) => fhash.tag(0),
                        }
                    }
                }
            }
        }
        let fields_end = field_tys.len();
        with alloc = alloc { field_spans.push((fields_start, fields_end)) };
        if !is_root {
            with alloc = reads.get().1 { reads.push(drop_adt_read(key.0, made, union, inert, uncond_copy, drop_impl, generics, fhash.finish())) };
        }

        let class = classify_drop_node(inert, uncond_copy, made, union, generics, drop_impl);
        let (fixed, init_drop_lts) = drop_node_initial(class, lifetimes);
        if let Some(node) = nodes.as_mut_slice().get_mut(cursor) {
            node.generics = generics;
            node.lifetimes = lifetimes;
            node.fixed = fixed;
            node.has_drop_impl = drop_impl == Some(true);
            node.strict_params = impl_strict;
            node.drop_lts = init_drop_lts;
            if let Some((u, p)) = fixed {
                node.uncond = u;
                node.params = p;
            }
        }
        if fixed.is_none() {
            // Enqueue ADTs mentioned in this node's fields (stopping at Ref / Ptr).
            let tys = r.store.tys.view();
            ty_stack.clear();
            if let Some(slice) = field_tys.as_slice().get(fields_start..fields_end) {
                for &(fty, _, _) in slice {
                    with alloc = alloc { ty_stack.push(fty) };
                }
            }
            let mut steps = 0u32;
            while let Some(t) = ty_stack.pop() {
                steps += 1;
                if steps > MOST_DROP_NODES {
                    capped = true;
                    break;
                }
                match tys.node(t) {
                    Ok(tc::PNode::Tuple(l)) => {
                        if let Ok(es) = tys.list(l) {
                            with alloc = alloc { ty_stack.extend_from_slice(es) };
                        }
                    }
                    Ok(tc::PNode::Array(elem, _) | tc::PNode::Pat(elem, _)) => with alloc = alloc { ty_stack.push(elem) },
                    Ok(tc::PNode::Adt(nested, args)) => {
                        if !nodes.iter().any(|n| n.key == nested) {
                            if nodes.len() >= MOST_DROP_ADTS {
                                capped = true;
                                break;
                            }
                            with alloc = alloc {
                                nodes.push(DropNode {
                                    key: nested,
                                    fixed: None,
                                    generics: 0,
                                    lifetimes: 0,
                                    uncond: false,
                                    params: 0,
                                    has_drop_impl: false,
                                    strict_params: 0,
                                    drop_lts: 0,
                                });
                            }
                        }
                        if let Ok(es) = tys.list(args) {
                            with alloc = alloc { ty_stack.extend_from_slice(es) };
                        }
                    }
                    Ok(tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..)
                    | tc::PNode::Str | tc::PNode::Never | tc::PNode::Record(..) | tc::PNode::Union(..)
                    | tc::PNode::Ref(..) | tc::PNode::OutRef(..) | tc::PNode::Ptr(..) | tc::PNode::Slice(..)
                    | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. }
                    | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Param(..)
                    | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error
                    | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::Dynamic(..)
                    | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..)
                    | tc::PNode::Foreign(..)) | Err(_) => {}
                }
            }
        }
        cursor += 1;
    }

    // Past the bound (`capped`), the ADTs not reached are absent from `nodes`, and each walk
    // below takes an absent one at its strictest: the field walk sets `uncond` and collects its
    // parameters as strict, the lifetime walk marks every lifetime parameter in its slots.
    // `needs_drop`, `drop_args` and `drop_strict` are then not answered (the summary's `None`s
    // below); `drop_lifetimes` still is, since a part whose slots hold no lifetime parameter of
    // the ADT cannot observe one when dropped (the Reference, "Destructors": dropping a value
    // drops its fields; a field's type that names no lifetime `'t` puts no drop-outlives
    // constraint on `'t`). Before, a capped walk answered no lifetime row, so `struct S<'t> {
    // r: &'t mut L, http: Http }` (bstd's `Http` reaches more than `MOST_DROP_ADTS` ADTs
    // through its `Io`) kept `'t` live to the struct's drop at its scope's end: a false "move
    // out of a value while it is borrowed" (blaze-cli store_http_tests.rs, take_http_tests.rs).

    // Monotone fixed point over `nodes`: each pass only sets `uncond = true` or sets bits in
    // `params` / `strict_params` / `drop_lts`. Not settled within `max_iters` passes: every
    // answer is a lower bound only, so none is given (`converged`).
    let tys = r.store.tys.view();
    let arity = HeadsArity { heads: &r.store.maps, opaques: &[], names: r.names };
    let reader = r.store.regions.reader(r.store.work_alloc());
    let max_iters = nodes.len().saturating_add(2);
    let mut converged = false;
    for _ in 0..max_iters {
        let mut changed = false;
        for idx in 0..nodes.len() {
            let Some((node_key, fixed, generics, lifetimes, old_uncond, old_params, old_strict, old_lts)) =
                nodes.as_slice().get(idx).map(|n| (n.key, n.fixed, n.generics, n.lifetimes, n.uncond, n.params, n.strict_params, n.drop_lts))
            else {
                continue;
            };
            if fixed.is_some() {
                continue;
            }
            let Some(&(fs, fe)) = field_spans.as_slice().get(idx) else { continue };
            let mut uncond = old_uncond;
            let mut params = old_params;
            let mut strict_params = old_strict;
            let mut drop_lts = old_lts;
            ty_stack.clear();
            if let Some(slice) = field_tys.as_slice().get(fs..fe) {
                for &(fty, _, _) in slice {
                    with alloc = alloc { ty_stack.push(fty) };
                }
            }
            let mut steps = 0u32;
            while let Some(t) = ty_stack.pop() {
                steps += 1;
                if steps > MOST_DROP_NODES {
                    uncond = true;
                    strict_params = all_param_bits(generics);
                    break;
                }
                match tys.node(t) {
                    Ok(
                        tc::PNode::Bool
                        | tc::PNode::Char
                        | tc::PNode::Int(_)
                        | tc::PNode::Uint(_)
                        | tc::PNode::Float(_)
                        | tc::PNode::Never
                        | tc::PNode::Ptr(..)
                        | tc::PNode::Ref(..)
                        | tc::PNode::FnDef(..)
                        | tc::PNode::FnPtr(..)
                        | tc::PNode::ConstValue { .. }
                        | tc::PNode::ConstParam(_),
                    ) => {}
                    Ok(tc::PNode::Param(p)) => {
                        if p < generics && p < 64 {
                            params |= 1u64 << p;
                        } else {
                            uncond = true;
                        }
                    }
                    Ok(tc::PNode::Tuple(l)) => match tys.list(l) {
                        Ok(es) => with alloc = alloc { ty_stack.extend_from_slice(es) },
                        Err(error) => {
                            // A list of the store's table not read: the body's refusal; the
                            // conservative answer only keeps the walk going (rule 21).
                            super::note_unread(unread, FactUnread::Table { item: Some(node_key), what: "a field's tuple, for a drop summary", error });
                            uncond = true;
                            strict_params = all_param_bits(generics);
                            break;
                        }
                    },
                    Ok(tc::PNode::Array(elem, _) | tc::PNode::Pat(elem, _)) => with alloc = alloc { ty_stack.push(elem) },
                    Ok(tc::PNode::Adt(nested, args)) => {
                        let Some(target) = nodes.iter().find(|n| n.key == nested) else {
                            uncond = true;
                            with alloc = alloc {
                                collect_strict_params(tys, t, generics, &mut strict_params, &mut strict_stack);
                            }
                            continue;
                        };
                        let target_uncond = target.uncond;
                        let target_params = target.params;
                        let target_strict = target.strict_params;
                        let target_has_drop = target.has_drop_impl;
                        if target_uncond {
                            uncond = true;
                        }
                        let es = match tys.list(args) {
                            Ok(es) => es,
                            Err(error) => {
                                super::note_unread(unread, FactUnread::Table { item: Some(node_key), what: "a field ADT's arguments, for a drop summary", error });
                                uncond = true;
                                strict_params = all_param_bits(generics);
                                break;
                            }
                        };
                        for (j, &arg) in es.iter().enumerate() {
                            let is_strict = j >= 64 || (target_strict & (1u64 << j)) != 0;
                            if is_strict {
                                with alloc = alloc {
                                    collect_strict_params(tys, arg, generics, &mut strict_params, &mut strict_stack);
                                }
                            } else if target_has_drop || target_uncond || (target_params & (1u64 << j)) != 0 {
                                // `#[may_dangle]` on `Drop` or structural glue: recurse into `arg`.
                                with alloc = alloc { ty_stack.push(arg) };
                            }
                        }
                    }
                    Ok(tc::PNode::Str | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::OutRef(..) | tc::PNode::Slice(..)
                    | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. }
                    | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error
                    | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
                    | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..)) | Err(_) => {
                        uncond = true;
                        with alloc = alloc {
                            collect_strict_params(tys, t, generics, &mut strict_params, &mut strict_stack);
                        }
                    }
                }
            }
            // Per-lifetime drop liveness: walk each field in lockstep with its region column,
            // stopping at non-dropping types (`&T`, `*const T`, `fn(..)`, scalars, inert args).
            if lifetimes > 0 && lifetimes <= 64 && drop_lts != all_param_bits(lifetimes) {
                for &(fty, v_idx, f_idx) in field_tys.as_slice().get(fs..fe).unwrap_or(&[]) {
                    if drop_lts == all_param_bits(lifetimes) {
                        break;
                    }
                    let Ok(col) = reader.field(node_key, v_idx, f_idx) else {
                        drop_lts = all_param_bits(lifetimes);
                        break;
                    };
                    if col.ty() != fty {
                        drop_lts = all_param_bits(lifetimes);
                        break;
                    }
                    let regs = col.as_slice();
                    lt_stack.clear();
                    with alloc = alloc { lt_stack.push((fty, 0, regs.len())) };
                    let mut lt_steps = 0u32;
                    while let Some((t, c_start, c_len)) = lt_stack.pop() {
                        lt_steps += 1;
                        if lt_steps > MOST_DROP_NODES {
                            drop_lts = all_param_bits(lifetimes);
                            break;
                        }
                        let Some(sub_regs) = regs.get(c_start..c_start + c_len) else {
                            drop_lts = all_param_bits(lifetimes);
                            break;
                        };
                        match tys.node(t) {
                            Ok(
                                tc::PNode::Bool
                                | tc::PNode::Char
                                | tc::PNode::Int(_)
                                | tc::PNode::Uint(_)
                                | tc::PNode::Float(_)
                                | tc::PNode::Never
                                | tc::PNode::Ptr(..)
                                | tc::PNode::Ref(..)
                                | tc::PNode::FnDef(..)
                                | tc::PNode::FnPtr(..)
                                | tc::PNode::ConstValue { .. }
                                | tc::PNode::ConstParam(_)
                                | tc::PNode::Param(_),
                            ) => {}
                            Ok(tc::PNode::Array(elem, _) | tc::PNode::Pat(elem, _)) => {
                                with alloc = alloc { lt_stack.push((elem, c_start, c_len)) };
                            }
                            Ok(tc::PNode::Tuple(l)) => {
                                let es = match tys.list(l) {
                                    Ok(es) => es,
                                    Err(error) => {
                                        super::note_unread(unread, FactUnread::Table { item: Some(node_key), what: "a field's tuple, for its drop lifetimes", error });
                                        mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                                        continue;
                                    }
                                };
                                let mut cur = c_start;
                                let mut ok = true;
                                for &el in es {
                                    let Some(n) = (with alloc = alloc { subtree_region_count(tys, el, &arity, &mut strict_stack) }) else {
                                        ok = false;
                                        break;
                                    };
                                    if cur + n > c_start + c_len {
                                        ok = false;
                                        break;
                                    }
                                    with alloc = alloc { lt_stack.push((el, cur, n)) };
                                    cur += n;
                                }
                                if !ok {
                                    mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                                }
                            }
                            Ok(tc::PNode::Adt(nested, args)) => {
                                let Some(target) = nodes.iter().find(|n| n.key == nested) else {
                                    mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                                    continue;
                                };
                                let Ok(t_lts) = usize::try_from(target.lifetimes) else {
                                    mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                                    continue;
                                };
                                if t_lts > c_len {
                                    mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                                    continue;
                                }
                                for j in 0..t_lts {
                                    if j >= 64 || (target.drop_lts & (1u64 << j)) != 0 {
                                        if let Some(&Region::Param(lp)) = regs.get(c_start + j) {
                                            if lp < lifetimes && lp < 64 {
                                                drop_lts |= 1u64 << lp;
                                            }
                                        }
                                    }
                                }
                                let es = match tys.list(args) {
                                    Ok(es) => es,
                                    Err(error) => {
                                        super::note_unread(unread, FactUnread::Table { item: Some(node_key), what: "a field ADT's arguments, for its drop lifetimes", error });
                                        mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                                        continue;
                                    }
                                };
                                let mut cur = c_start + t_lts;
                                let mut ok = true;
                                for (j, &arg) in es.iter().enumerate() {
                                    let Some(n) = (with alloc = alloc { subtree_region_count(tys, arg, &arity, &mut strict_stack) }) else {
                                        ok = false;
                                        break;
                                    };
                                    if cur + n > c_start + c_len {
                                        ok = false;
                                        break;
                                    }
                                    let is_strict = j >= 64 || (target.strict_params & (1u64 << j)) != 0;
                                    if is_strict {
                                        if let Some(arg_regs) = regs.get(cur..cur + n) {
                                            mark_region_params(arg_regs, lifetimes, &mut drop_lts);
                                        }
                                    } else if target.has_drop_impl || target.uncond || (target.params & (1u64 << j)) != 0 {
                                        with alloc = alloc { lt_stack.push((arg, cur, n)) };
                                    }
                                    cur += n;
                                }
                                if !ok {
                                    mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                                }
                            }
                            Ok(tc::PNode::Str | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::OutRef(..)
                            | tc::PNode::Slice(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
                            | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. }
                            | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error
                            | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
                            | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..)) | Err(_) => {
                                mark_region_params(sub_regs, lifetimes, &mut drop_lts);
                            }
                        }
                    }
                }
            }
            if uncond != old_uncond || params != old_params || strict_params != old_strict || drop_lts != old_lts {
                if let Some(node) = nodes.as_mut_slice().get_mut(idx) {
                    node.uncond = uncond;
                    node.params = params;
                    node.strict_params = strict_params;
                    node.drop_lts = drop_lts;
                    changed = true;
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return DropFactsSummary { needs_drop: true, drop_args: None, drop_strict: None, drop_lifetimes: None };
    }

    match nodes.first() {
        Some(root) if capped => {
            let drop_lifetimes = if root.lifetimes <= 64 { push_bool_mask(root.lifetimes, root.drop_lts, lt_need) } else { None };
            DropFactsSummary { needs_drop: true, drop_args: None, drop_strict: None, drop_lifetimes }
        }
        Some(root) => {
            let (needs_drop, drop_args) = if !root.uncond {
                push_drop_mask(root_generics, root.params, need)
            } else {
                (true, None)
            };
            let drop_strict = push_bool_mask(root_generics, root.strict_params, strict_need);
            let drop_lifetimes = if root.lifetimes <= 64 { push_bool_mask(root.lifetimes, root.drop_lts, lt_need) } else { None };
            DropFactsSummary { needs_drop, drop_args, drop_strict, drop_lifetimes }
        }
        None => DropFactsSummary { needs_drop: true, drop_args: None, drop_strict: None, drop_lifetimes: None },
    }
}

fn push_bool_mask(generics: u32, mask: u64, out: &mut Covariant<'_, Vec<bool>>) -> Option<(u32, u32)> {
    let start = u32::try_from(out.len()).ok()?;
    for j in 0..generics {
        with alloc = out.get().1 { out.push(j < 64 && (mask & (1u64 << j)) != 0) };
    }
    Some((start, generics))
}

fn push_drop_mask(generics: u32, mask: u64, need: &mut Covariant<'_, Vec<bool>>) -> (bool, Option<(u32, u32)>) {
    match push_bool_mask(generics, mask, need) {
        Some(span) => (false, Some(span)),
        None => (true, None),
    }
}

fn hash_pty_for_drop(tys: tc::PTys<'_>, root: tc::PTy, h: &mut tc::StableHasher, budget: &mut u32, stack: &mut Vec<tc::PTy>) using alloc: Alloc<'_> {
    stack.clear();
    stack.push(root);
    while let Some(ty) = stack.pop() {
        if *budget == 0 {
            h.tag(0xff);
            stack.clear();
            return;
        }
        *budget -= 1;
        match tys.node(ty) {
            Ok(tc::PNode::Bool) => h.tag(1),
            Ok(tc::PNode::Char) => h.tag(2),
            Ok(tc::PNode::Int(_)) => h.tag(3),
            Ok(tc::PNode::Uint(_)) => h.tag(4),
            Ok(tc::PNode::Float(_)) => h.tag(5),
            Ok(tc::PNode::Never) => h.tag(6),
            Ok(tc::PNode::Ptr(..)) => h.tag(7),
            Ok(tc::PNode::Ref(..)) => h.tag(8),
            Ok(tc::PNode::FnDef(..)) => h.tag(9),
            Ok(tc::PNode::FnPtr(..)) => h.tag(10),
            Ok(tc::PNode::ConstValue { .. }) => h.tag(11),
            Ok(tc::PNode::ConstParam(cp)) => {
                h.tag(12);
                h.u32(cp);
            }
            Ok(tc::PNode::Param(p)) => {
                h.tag(13);
                h.u32(p);
            }
            Ok(tc::PNode::Tuple(l)) => {
                h.tag(14);
                if let Ok(es) = tys.list(l) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Array(elem, _)) => {
                h.tag(15);
                stack.push(elem);
            }
            Ok(tc::PNode::Pat(elem, _)) => {
                h.tag(16);
                stack.push(elem);
            }
            Ok(tc::PNode::Adt(k, args)) => {
                h.tag(17);
                h.u128(k.0);
                if let Ok(es) = tys.list(args) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Str | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::OutRef(..) | tc::PNode::Slice(..)
            | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. }
            | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error | tc::PNode::Dynamic(..)
            | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..)) | Err(_) => h.tag(18),
        }
    }
}

/// Bounds for instantiated structural drop-glue evaluation ([`InstDropEval`], rule 18).
const MOST_INST_DROP_STEPS: u32 = 16384;
const MOST_INST_DROP_DEPTH: u32 = 32;
const MOST_INST_NORM_DEPTH: u32 = 16;
const MOST_INST_DROP_CANDIDATES: usize = 2048;

#[derive(Clone, Copy)]
struct InstAdtInfo {
    made: bool,
    is_union: bool,
    inert: bool,
    uncond_copy: bool,
    drop_impl: Option<bool>,
}

/// Owned result of [`InstDropEval::eval_body_copy`].
pub(super) enum InstCopyOwned<'a> {
    Yes,
    No,
    IfOutlives(Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>),
    Unknown,
}

#[derive(Clone, Copy)]
enum ReqRegs<'r> {
    Exact(&'r [Region]),
    Mapped { mapped: &'r [Option<u32>], self_slot_base: Option<u32> },
    Unchecked,
}

enum ImplMatch<'a> {
    Selected {
        imp: tc::ItemKey,
        subst: Covariant<'a, Vec<tc::PTy>>,
        trait_arg_count: usize,
        imp_lt_map: Covariant<'a, Vec<Option<Option<u32>>>>,
    },
    SelectedIfOutlives {
        imp: tc::ItemKey,
        subst: Covariant<'a, Vec<tc::PTy>>,
        trait_arg_count: usize,
        outlives: Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>,
        imp_lt_map: Covariant<'a, Vec<Option<Option<u32>>>>,
    },
    None,
    OutlivesUnproven,
    Unknown,
}

fn push_slot_eq(obs: &mut Vec<blaze_typeck::borrow_air::CopyOutlives>, a: Option<u32>, b: Option<u32>) using alloc: Alloc<'_> {
    match (a, b) {
        (None, None) => {}
        (None, Some(s)) | (Some(s), None) => {
            let ob = blaze_typeck::borrow_air::CopyOutlives::SlotEqOwner { slot: s, owner_region: u32::MAX };
            if !obs.contains(&ob) {
                obs.push(ob);
            }
        }
        (Some(s1), Some(s2)) if s1 != s2 => {
            let ob1 = blaze_typeck::borrow_air::CopyOutlives::Region { long: s1, short: s2 };
            let ob2 = blaze_typeck::borrow_air::CopyOutlives::Region { long: s2, short: s1 };
            if !obs.contains(&ob1) {
                obs.push(ob1);
            }
            if !obs.contains(&ob2) {
                obs.push(ob2);
            }
        }
        (Some(_), Some(_)) => {}
    }
}

fn bind_imp_lt_slot(
    imp_lt_map: &mut Vec<Option<Option<u32>>>,
    obs: &mut Vec<blaze_typeck::borrow_air::CopyOutlives>,
    imp_p: u32,
    slot: Option<u32>,
) -> bool using alloc: Alloc<'_> {
    let Ok(pi) = usize::try_from(imp_p) else {
        return false;
    };
    if imp_lt_map.len() <= pi {
        imp_lt_map.resize(pi + 1, None);
    }
    if let Some(entry) = imp_lt_map.as_mut_slice().get_mut(pi) {
        match *entry {
            None => *entry = Some(slot),
            Some(prev) => push_slot_eq(obs, prev, slot),
        }
        true
    } else {
        false
    }
}

enum Truth<'a> {
    True,
    TrueIfOutlives(Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>),
    False,
    OutlivesUnproven,
    Unknown,
}

fn hash_region(h: &mut tc::StableHasher, r: Region) {
    match r {
        Region::Static => h.tag(0),
        Region::Param(p) => {
            h.tag(1);
            h.u32(p);
        }
        Region::Late { binder, var } => {
            h.tag(2);
            h.u32(binder);
            h.u32(var);
        }
    }
}

/// Bounded, sound instantiated drop-glue and conditional-`Copy` evaluator for concrete `PTy`s.
pub(super) struct InstDropEval<'a, 'f> {
    tys: tc::PortableTys<'a>,
    memo: Covariant<'a, Vec<(tc::PTy, Option<bool>)>>,
    active: Covariant<'a, Vec<tc::PTy>>,
    active_goals: Covariant<'a, Vec<(tc::ItemKey, tc::PTy)>>,
    adt_cache: Covariant<'a, Vec<(tc::ItemKey, InstAdtInfo)>>,
    adt_facts: Option<&'f crate::front2::adt_facts::AdtFactsTable<'a>>,
    strict_outlives: bool,
    owner_loaded: Option<tc::ItemKey>,
    owner_clauses_incomplete: bool,
    owner_traits: Covariant<'a, Vec<(tc::ItemKey, Covariant<'a, Vec<tc::PTy>>, Option<Covariant<'a, Vec<Region>>>)>>,
    owner_projs: Covariant<'a, Vec<(tc::ItemKey, tc::Name, Covariant<'a, Vec<tc::PTy>>, tc::PTy, Option<Covariant<'a, Vec<Region>>>)>>,
    read_adts: Covariant<'a, Vec<(u128, u64)>>,
    /// Per-impl Rule 21 read digests: `(is_full, digest)` where `false` covers header-match
    /// inputs (`generics`, `polarity`, `self_ty`, `trait_args`) for rejected candidates and `true`
    /// upgrades matched candidates to cover `default`, `assoc`, regions, and `where`-clauses.
    read_impls: Covariant<'a, Map<u128, (bool, u64)>>,
    read_queries: Covariant<'a, Vec<(u128, u64, u64)>>,
    /// Cached `(imp, has_no_default)` results from structural lowering (`blaze_zir::body::machine::sig::DEFAULT`).
    impl_no_default: Covariant<'a, Map<tc::ItemKey, bool>>,
    /// Memoized positive alias normalizations `(strict_outlives, trait_, name, norm_args) -> PTy`.
    alias_memo: Covariant<'a, Map<(bool, tc::ItemKey, tc::Name, tc::List), tc::PTy>>,
    /// The first fact the evaluation could not read (a head not made, a `Copy`/`Drop` answer
    /// not given, a type table's node or list not read, an intern past its limit): the body's
    /// refusal ([`InstDropEval::unread`]). An `Unknown` from a stated bound, a cycle or an
    /// ambiguity is an answer, not this: the uninstantiated summary (`needs_drop`) stands.
    unread: Option<FactUnread>,
    alloc: Alloc<'a>,
}

/// `result`'s table error kept in `slot` as [`FactUnread::Table`] of `what` (no item: the
/// evaluator's own or the body's interned types); its value when read.
fn tabled<T>(slot: &mut Option<FactUnread>, what: &'static str, result: Result<T, tc::CheckError>) -> Option<T> {
    super::noted(slot, result.map_err(|error| FactUnread::Table { item: None, what, error }))
}

/// Region slot written inside a composite `TypeOutlives` predicate's pattern type.
#[derive(Clone, Copy)]
enum OutlivesSlot {
    Static,
    Slot(u32),
    Late,
}

enum InstClause<'a> {
    Trait(tc::ItemKey, Covariant<'a, Vec<tc::PTy>>, Option<Covariant<'a, Vec<Region>>>),
    /// Trait clause on a top-level `Copy` impl whose region column mentions impl lifetime
    /// parameters mapped through `lt_map` (`None` = `'static`, `Some(slot)` = ADT lifetime slot).
    TraitMapped(tc::ItemKey, Covariant<'a, Vec<tc::PTy>>, Covariant<'a, Vec<Option<u32>>>, Option<u32>),
    Proj(tc::ItemKey, tc::Name, Covariant<'a, Vec<tc::PTy>>, tc::PTy),
    /// Projection clause on a conditional `Copy` impl whose region column mentions
    /// `'static` or impl lifetime parameters mapped through `lt_map`, paired with the
    /// pattern `term` in `r.store.tys` (for splitting trait vs term slots) and the
    /// concrete origin base of its `Self` type in the outer ADT.
    ProjMapped(tc::ItemKey, tc::Name, Covariant<'a, Vec<tc::PTy>>, tc::PTy, Covariant<'a, Vec<Option<u32>>>, tc::PTy, Option<u32>),
    TypeOutlives(tc::PTy, Option<blaze_typeck::borrow_air::CopyOutlives>),
    /// `pat_ty: region` where `pat_ty` is a nested impl type parameter (e.g. `T: 'a` for
    /// `Tok<'a, Vec<T>>`) or composite predicate type (e.g. `Vec<T>: 'a`, `(&'b T, U): 'a`),
    /// paired with its instantiated concrete `inst_ty`, mapped written clause region column,
    /// and concrete target region index (`u32::MAX` for `'static`).
    TypeOutlivesComposite(tc::PTy, tc::PTy, Covariant<'a, Vec<OutlivesSlot>>, u32),
    RegionOutlives(blaze_typeck::borrow_air::CopyOutlives),
    OutlivesUnproven,
    Unknown,
}

const DROP_EVAL_ADT: &str = "an ADT the instantiated drop evaluation reaches";
const DROP_EVAL_IMPL: &str = "a candidate impl the drop evaluator selects from";
const LAST_FIELD_SIZED_ADT: &str = "an ADT proved `Sized` by its last field";

#[cfg(test)]
#[thread_local]
pub(super) static NO_DEFAULT_SCANS: core::cell::Cell<usize> = core::cell::Cell::new(0);

impl<'a, 'f> InstDropEval<'a, 'f> {
    pub(super) fn new_in(adt_facts: Option<&'f crate::front2::adt_facts::AdtFactsTable<'a>>, alloc: Alloc<'a>) -> InstDropEval<'a, 'f> {
        InstDropEval {
            tys: tc::PortableTys::new_in(alloc),
            memo: Covariant::new(Vec::new(), alloc),
            active: Covariant::new(Vec::new(), alloc),
            active_goals: Covariant::new(Vec::new(), alloc),
            adt_cache: Covariant::new(Vec::new(), alloc),
            adt_facts,
            strict_outlives: false,
            owner_loaded: None,
            owner_clauses_incomplete: false,
            owner_traits: Covariant::new(Vec::new(), alloc),
            owner_projs: Covariant::new(Vec::new(), alloc),
            read_adts: Covariant::new(Vec::new(), alloc),
            read_impls: Covariant::new(Map::new(), alloc),
            read_queries: Covariant::new(Vec::new(), alloc),
            impl_no_default: Covariant::new(Map::new(), alloc),
            alias_memo: Covariant::new(Map::new(), alloc),
            unread: None,
            alloc,
        }
    }

    /// The first fact the evaluation could not read, if any: the body is refused by it.
    pub(super) fn unread(&self) -> Option<FactUnread> {
        self.unread
    }

    /// Evaluates whether the body type `ty` (in `body`) needs drop glue under `owner`'s
    /// `where` clauses (including elaborated supertraits and associated type bounds).
    pub(super) fn eval_body_ty<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        owner: tc::ItemKey,
        body: &tc::Checked<'_>,
        ty: tc::PTy,
    ) -> Option<bool> {
        self.strict_outlives = false;
        self.ensure_owner_clauses(r, owner);
        let mut budget = MOST_INST_DROP_STEPS;
        let root = self.copy_from_table(body.types.view(), ty, None, 0, &mut budget)?;
        self.eval_inst_ty(r, langs, body, root, 0, &mut budget)
    }

    /// Evaluates whether the instantiated body type `ty` (in `body_tys`) implements `Copy`,
    /// solving conditional `Copy` impls (including associated-type projection clauses like
    /// `I: Invariants<Aliasing = Shared>`) under `owner`'s `where` clauses (with region columns
    /// preserved) and returning any extra `TypeOutlives`/`RegionOutlives` obligations not
    /// guaranteed by the ADT's well-formedness (`adt_facts`) or trivial `'static`-ness for
    /// region-aware verification in `blaze-borrow`.
    pub(super) fn eval_body_copy<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        owner: tc::ItemKey,
        body_tys: tc::PTys<'_>,
        ty: tc::PTy,
    ) -> Option<InstCopyOwned<'a>> {
        let copy = langs.copy?;
        self.strict_outlives = true;
        self.ensure_owner_clauses(r, owner);
        let mut budget = MOST_INST_DROP_STEPS;
        let Some(root) = self.copy_from_table(body_tys, ty, None, 0, &mut budget) else {
            self.strict_outlives = false;
            return Some(InstCopyOwned::Unknown);
        };
        let res = match self.prove_trait(r, langs, copy, &[root], Some(&[]), 0, &mut budget) {
            Truth::True => Some(InstCopyOwned::Yes),
            Truth::TrueIfOutlives(obs) => Some(InstCopyOwned::IfOutlives(obs)),
            Truth::False | Truth::OutlivesUnproven if !self.owner_clauses_incomplete => Some(InstCopyOwned::No),
            Truth::False | Truth::OutlivesUnproven | Truth::Unknown => Some(InstCopyOwned::Unknown),
        };
        self.strict_outlives = false;
        res
    }

    fn ensure_owner_clauses<'n, S: NamesSource<'n>>(&mut self, r: &mut Records<'_, 'n, S>, owner: tc::ItemKey) {
        if self.owner_loaded == Some(owner) {
            return;
        }
        self.owner_loaded = Some(owner);
        self.owner_clauses_incomplete = false;
        self.owner_traits.clear();
        self.owner_projs.clear();
        let mut budget = MOST_INST_DROP_STEPS;
        if let Some(preds) = r.store.preds.get(&owner) {
            let stys = r.store.tys.view();
            let reader = r.store.regions.reader(r.store.work_alloc());
            let owner_cregs = reader.clauses(owner).ok();
            let alloc = self.alloc;
            let clause_regs = |nth: usize| -> Option<Covariant<'a, Vec<Region>>> {
                let nth32 = u32::try_from(nth).ok()?;
                let cv = owner_cregs?.iter().find(|c| c.nth == nth32)?;
                let mut v = Covariant::new(with alloc = alloc { Vec::with_capacity(cv.col.as_slice().len().min(MAX_INITIAL_ROWS)) }, alloc);
                with alloc = self.alloc {
                    v.extend_from_slice(cv.col.as_slice());
                }
                Some(v)
            };
            for (nth, c) in preds.clauses.iter().enumerate() {
                match *c {
                    tc::PClause::Trait { trait_, args } => {
                        if let Ok(al) = stys.list(args) {
                            let mut inst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                            let mut ok = true;
                            for &a in al {
                                match self.copy_from_table(stys, a, None, 0, &mut budget) {
                                    Some(t) => with alloc = self.alloc { inst.push(t) },
                                    None => {
                                        ok = false;
                                        self.owner_clauses_incomplete = true;
                                        break;
                                    }
                                }
                            }
                            let regs = clause_regs(nth);
                            if ok
                                && !self.owner_traits.iter().any(|(ot, oa, or)| {
                                    *ot == trait_
                                        && oa.as_slice() == inst.as_slice()
                                        && or.as_ref().map(|values| values.as_slice()) == regs.as_ref().map(|values| values.as_slice())
                                })
                            {
                                with alloc = self.alloc {
                                    self.owner_traits.push((trait_, inst, regs));
                                }
                            }
                        } else {
                            self.owner_clauses_incomplete = true;
                        }
                    }
                    tc::PClause::Projection { trait_, name, args, term } => {
                        if let Ok(al) = stys.list(args) {
                            let mut inst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                            let mut ok = true;
                            for &a in al {
                                match self.copy_from_table(stys, a, None, 0, &mut budget) {
                                    Some(t) => with alloc = self.alloc { inst.push(t) },
                                    None => {
                                        ok = false;
                                        self.owner_clauses_incomplete = true;
                                        break;
                                    }
                                }
                            }
                            let regs = clause_regs(nth);
                            if ok {
                                if let Some(iterm) = self.copy_from_table(stys, term, None, 0, &mut budget) {
                                    if !self.owner_projs.iter().any(|(pt, pn, pa, _, pr)| {
                                        *pt == trait_
                                            && *pn == name
                                            && pa.as_slice() == inst.as_slice()
                                            && pr.as_ref().map(|values| values.as_slice()) == regs.as_ref().map(|values| values.as_slice())
                                    }) {
                                        with alloc = self.alloc {
                                            self.owner_projs.push((trait_, name, inst, iterm, regs));
                                        }
                                    }
                                } else {
                                    self.owner_clauses_incomplete = true;
                                }
                            }
                        } else {
                            self.owner_clauses_incomplete = true;
                        }
                    }
                    tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. }
                    | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. } => {}
                }
            }
        }
        // Elaborate all reachable supertraits of `owner`'s trait clauses (deduplicated to break
        // cycles; bounded by `budget` and flagging `owner_clauses_incomplete` if truncated or if a
        // supertrait definition is unread) and record Rule 21 digests for each trait inspected.
        let super_shape_digest = tc::StableHasher::new("blaze-ladder front2 inst drop super shape v1").finish();
        let mut cursor = 0usize;
        while cursor < self.owner_traits.len() {
            if budget == 0 {
                self.owner_clauses_incomplete = true;
                break;
            }
            let Some((tr, tr_args, tr_regs_opt)) = self.owner_traits.as_slice().get(cursor) else { break };
            let tr = *tr;
            let mut subst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(tr_args.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
            with alloc = self.alloc {
                subst.extend_from_slice(tr_args);
            }
            let tr_regs: Option<Covariant<'a, Vec<Region>>> = tr_regs_opt.as_ref().map(|v| {
                let mut copy = Covariant::new(with alloc = self.alloc { Vec::with_capacity(v.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                with alloc = self.alloc {
                    copy.extend_from_slice(v);
                }
                copy
            });
            cursor += 1;
            let tr_lib = r.keys.library_in(r.names, tr);
            if let Some(lib) = tr_lib {
                if matches!(r.store.trait_defs.probe(tr), crate::front2::heads::CacheHit::Unknown) {
                    if let Ok(()) = super::ensure_fact(r, tr, Want::Members(lib), "a supertrait inspected for conditional Copy") {
                    } else {
                        self.owner_clauses_incomplete = true;
                    }
                }
                if let Err(error) = r.store.ensure_assoc_regions(r.names, r.keys, lib) {
                    self.owner_clauses_incomplete = true;
                    let error = crate::front2::heads::HeadError::rows(Want::Members(lib), error);
                    super::note_unread(&mut self.unread, FactUnread::Unmade {
                        item: tr, why: AdtUnmade::Head(super::HeadClass::of(&error)), what: "a conditional Copy supertrait's associated regions",
                    });
                }
            }
            let mut h = tc::StableHasher::new("blaze-ladder front2 inst drop super v2");
            if let Some(def) = r.store.trait_defs.probe(tr).loaded() {
                h.tag(1);
                h.u32(u32::try_from(def.supertraits.len()).unwrap_or(u32::MAX));
                let stys = r.store.tys.view();
                let reader = r.store.regions.reader(r.store.work_alloc());
                let tr_own_lts = reader.lifetime_params(tr).ok().map(|p| p.count());
                if let Some(n) = tr_own_lts {
                    h.tag(1);
                    h.u32(n);
                } else {
                    h.tag(0);
                }
                let tr_cregs = reader.clauses(tr).ok();
                if let Some(cls) = tr_cregs {
                    h.tag(1);
                    h.u32(u32::try_from(cls.len()).unwrap_or(u32::MAX));
                    for cv in cls {
                        h.u32(cv.nth);
                        h.u32(u32::try_from(cv.col.as_slice().len()).unwrap_or(u32::MAX));
                        for &reg in cv.col.as_slice() {
                            hash_region(&mut h, reg);
                        }
                    }
                } else {
                    h.tag(0);
                }
                let alloc = self.alloc;
                let mut hstack = Covariant::new(Vec::new(), alloc);
                for (s_nth, sc) in def.supertraits.iter().enumerate() {
                    let s_regs = || -> Option<Covariant<'a, Vec<Region>>> {
                        let nth32 = u32::try_from(s_nth).ok()?;
                        let cv = tr_cregs?.iter().find(|c| c.nth == nth32)?;
                        let sl = cv.col.as_slice();
                        if sl.is_empty() {
                            return Some(Covariant::new(Vec::new(), alloc));
                        }
                        let mut v = Covariant::new(with alloc = alloc { Vec::with_capacity(sl.len().min(MAX_INITIAL_ROWS)) }, alloc);
                        for &reg in sl {
                            match reg {
                                Region::Static => with alloc = self.alloc { v.push(Region::Static) },
                                Region::Param(p) => {
                                    let own_n = tr_own_lts?;
                                    if p >= own_n {
                                        return None;
                                    }
                                    let pi = usize::try_from(p).ok()?;
                                    let &owner_r = tr_regs.as_ref().map(|values| values.as_slice())?.get(pi)?;
                                    with alloc = self.alloc {
                                        v.push(owner_r);
                                    }
                                }
                                Region::Late { .. } => return None,
                            }
                        }
                        Some(v)
                    };
                    match *sc {
                        tc::PClause::Trait { trait_: sup, args: sargs } => {
                            h.tag(1);
                            h.u128(sup.0);
                            if let Ok(al) = stys.list(sargs) {
                                h.u32(u32::try_from(al.len()).unwrap_or(u32::MAX));
                                let mut inst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                let mut ok = true;
                                for &a in al {
                                    let mut hb = MOST_DROP_NODES;
                                    with alloc = self.alloc {
                                        hash_pty_structural(stys, a, &mut h, &mut hb, &mut hstack);
                                    }
                                    if ok {
                                        match self.copy_from_table(stys, a, Some(&subst), 0, &mut budget) {
                                            Some(t) => with alloc = self.alloc { inst.push(t) },
                                            None => {
                                                ok = false;
                                                self.owner_clauses_incomplete = true;
                                            }
                                        }
                                    }
                                }
                                let regs = s_regs();
                                if ok
                                    && !self.owner_traits.iter().any(|(ot, oa, or)| {
                                        *ot == sup
                                            && oa.as_slice() == inst.as_slice()
                                            && or.as_ref().map(|values| values.as_slice()) == regs.as_ref().map(|values| values.as_slice())
                                    })
                                {
                                    with alloc = self.alloc {
                                        self.owner_traits.push((sup, inst, regs));
                                    }
                                }
                            } else {
                                self.owner_clauses_incomplete = true;
                            }
                        }
                        tc::PClause::Projection { trait_: sup, name, args: sargs, term } => {
                            h.tag(2);
                            h.u128(sup.0);
                            h.u64(name.0);
                            if let Ok(al) = stys.list(sargs) {
                                h.u32(u32::try_from(al.len()).unwrap_or(u32::MAX));
                                let mut inst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                let mut ok = true;
                                for &a in al {
                                    let mut hb = MOST_DROP_NODES;
                                    with alloc = self.alloc {
                                        hash_pty_structural(stys, a, &mut h, &mut hb, &mut hstack);
                                    }
                                    if ok {
                                        match self.copy_from_table(stys, a, Some(&subst), 0, &mut budget) {
                                            Some(t) => with alloc = self.alloc { inst.push(t) },
                                            None => {
                                                ok = false;
                                                self.owner_clauses_incomplete = true;
                                            }
                                        }
                                    }
                                }
                                let mut hb = MOST_DROP_NODES;
                                with alloc = self.alloc {
                                    hash_pty_structural(stys, term, &mut h, &mut hb, &mut hstack);
                                }
                                let regs = s_regs();
                                if ok {
                                    if let Some(iterm) = self.copy_from_table(stys, term, Some(&subst), 0, &mut budget) {
                                        if !self.owner_projs.iter().any(|(pt, pn, pa, _, pr)| {
                                            *pt == sup
                                                && *pn == name
                                                && pa.as_slice() == inst.as_slice()
                                                && pr.as_ref().map(|values| values.as_slice()) == regs.as_ref().map(|values| values.as_slice())
                                        }) {
                                            with alloc = self.alloc {
                                                self.owner_projs.push((sup, name, inst, iterm, regs));
                                            }
                                        }
                                    } else {
                                        self.owner_clauses_incomplete = true;
                                    }
                                }
                            } else {
                                self.owner_clauses_incomplete = true;
                            }
                        }
                        tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. }
                        | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. } => h.tag(0),
                    }
                }
                // Elaborate non-GAT associated type item bounds (`type Len: Copy + ...`) so
                // conditional `Copy` impls constraining `<T as Trait>::Assoc: Copy` (e.g.
                // `#[derive(Copy)]` on `Slice<T, O: Offset>`) and `eval_inst_ty` see them,
                // hashed into `h` for Rule 21 invalidation.
                let sat_u32 = |n: usize| if let Ok(v) = u32::try_from(n) { v } else { u32::MAX };
                h.u32(sat_u32(def.assoc.len()));
                for a in def.assoc.iter() {
                    let own_g = tr_lib
                        .and_then(|lib| r.store.maps.assoc_generics.get(&(lib, a.name)).copied())
                        .unwrap_or(0);
                    h.u128(a.item.0);
                    h.u32(own_g);
                    if own_g > 0 {
                        continue;
                    }
                    let a_own_lts = if let Ok(p) = reader.lifetime_params(a.item) { Some(p.count()) } else { None };
                    if let Some(n) = a_own_lts {
                        h.tag(1);
                        h.u32(n);
                    } else {
                        h.tag(0);
                    }
                    let a_cregs = if let Ok(cls) = reader.clauses(a.item) { Some(cls) } else { None };
                    if let Some(cls) = a_cregs {
                        h.tag(1);
                        h.u32(sat_u32(cls.len()));
                        for cv in cls {
                            h.u32(cv.nth);
                            h.u32(sat_u32(cv.col.as_slice().len()));
                            for &reg in cv.col.as_slice() {
                                hash_region(&mut h, reg);
                            }
                        }
                    } else {
                        h.tag(0);
                    }
                    let same_lts = a_own_lts.is_some() && a_own_lts == tr_own_lts;
                    if let Some(ap) = r.store.preds.get(&a.item) {
                        h.tag(1);
                        h.u32(sat_u32(ap.clauses.len()));
                        for (a_nth, ac) in ap.clauses.iter().enumerate() {
                            let a_regs = || -> Option<Covariant<'a, Vec<Region>>> {
                                if !same_lts {
                                    return None;
                                }
                                let Ok(nth32) = u32::try_from(a_nth) else {
                                    return None;
                                };
                                let cv = a_cregs?.iter().find(|c| c.nth == nth32)?;
                                let sl = cv.col.as_slice();
                                if sl.is_empty() {
                                    return Some(Covariant::new(Vec::new(), alloc));
                                }
                                let mut v = Covariant::new(with alloc = alloc { Vec::with_capacity(sl.len().min(MAX_INITIAL_ROWS)) }, alloc);
                                for &reg in sl {
                                    match reg {
                                        Region::Static => with alloc = self.alloc { v.push(Region::Static) },
                                        Region::Param(p) => {
                                            let own_n = tr_own_lts?;
                                            if p >= own_n {
                                                return None;
                                            }
                                            let Ok(pi) = usize::try_from(p) else {
                                                return None;
                                            };
                                            let &owner_r = tr_regs.as_ref().map(|values| values.as_slice())?.get(pi)?;
                                            with alloc = self.alloc {
                                                v.push(owner_r);
                                            }
                                        }
                                        Region::Late { .. } => return None,
                                    }
                                }
                                Some(v)
                            };
                            match *ac {
                                tc::PClause::Trait { trait_: sup, args: sargs } => {
                                    h.tag(1);
                                    h.u128(sup.0);
                                    if let Ok(al) = stys.list(sargs) {
                                        h.u32(sat_u32(al.len()));
                                        let mut inst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                        let mut ok = true;
                                        for &arg in al {
                                            let mut hb = MOST_DROP_NODES;
                                            with alloc = self.alloc {
                                                hash_pty_structural(stys, arg, &mut h, &mut hb, &mut hstack);
                                            }
                                            if ok {
                                                match self.copy_from_table(stys, arg, Some(&subst), 0, &mut budget) {
                                                    Some(t) => with alloc = self.alloc { inst.push(t) },
                                                    None => {
                                                        ok = false;
                                                        self.owner_clauses_incomplete = true;
                                                    }
                                                }
                                            }
                                        }
                                        let regs = a_regs();
                                        if ok
                                            && !self.owner_traits.iter().any(|(ot, oa, or)| {
                                                *ot == sup
                                                    && oa.as_slice() == inst.as_slice()
                                                    && or.as_ref().map(|values| values.as_slice()) == regs.as_ref().map(|values| values.as_slice())
                                            })
                                        {
                                            with alloc = self.alloc {
                                                self.owner_traits.push((sup, inst, regs));
                                            }
                                        }
                                    } else {
                                        self.owner_clauses_incomplete = true;
                                    }
                                }
                                tc::PClause::Projection { trait_: sup, name, args: sargs, term } => {
                                    h.tag(2);
                                    h.u128(sup.0);
                                    h.u64(name.0);
                                    if let Ok(al) = stys.list(sargs) {
                                        h.u32(sat_u32(al.len()));
                                        let mut inst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                        let mut ok = true;
                                        for &arg in al {
                                            let mut hb = MOST_DROP_NODES;
                                            with alloc = self.alloc {
                                                hash_pty_structural(stys, arg, &mut h, &mut hb, &mut hstack);
                                            }
                                            if ok {
                                                match self.copy_from_table(stys, arg, Some(&subst), 0, &mut budget) {
                                                    Some(t) => with alloc = self.alloc { inst.push(t) },
                                                    None => {
                                                        ok = false;
                                                        self.owner_clauses_incomplete = true;
                                                    }
                                                }
                                            }
                                        }
                                        let mut hb = MOST_DROP_NODES;
                                        with alloc = self.alloc {
                                            hash_pty_structural(stys, term, &mut h, &mut hb, &mut hstack);
                                        }
                                        let regs = a_regs();
                                        if ok {
                                            if let Some(iterm) = self.copy_from_table(stys, term, Some(&subst), 0, &mut budget) {
                                                if !self.owner_projs.iter().any(|(pt, pn, pa, _, pr)| {
                                                    *pt == sup
                                                        && *pn == name
                                                        && pa.as_slice() == inst.as_slice()
                                                        && pr.as_ref().map(|values| values.as_slice()) == regs.as_ref().map(|values| values.as_slice())
                                                }) {
                                                    with alloc = self.alloc {
                                                        self.owner_projs.push((sup, name, inst, iterm, regs));
                                                    }
                                                }
                                            } else {
                                                self.owner_clauses_incomplete = true;
                                            }
                                        }
                                    } else {
                                        self.owner_clauses_incomplete = true;
                                    }
                                }
                                tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. }
                                | tc::PClause::TypeOutlives { .. }
                                | tc::PClause::RegionOutlives { .. } => h.tag(0),
                            }
                        }
                    } else {
                        h.tag(0);
                    }
                }
            } else {
                h.tag(0);
                self.owner_clauses_incomplete = true;
            }
            let super_digest = h.finish();
            if !self.read_queries.iter().any(|&(t, sd, _)| t == tr.0 && sd == super_shape_digest) {
                with alloc = self.alloc {
                    self.read_queries.push((tr.0, super_shape_digest, super_digest));
                }
            }
        }
    }

    /// Flushes deduplicated Rule 21 read rows for every ADT, impl, and trait query inspected.
    pub(super) fn push_reads(&self, reads: &mut Covariant<'a, Vec<Read>>) {
        for &(adt, digest) in self.read_adts.iter() {
            with alloc = reads.get().1 { reads.push(inst_drop_adt_read(adt, digest)) };
        }
        if !self.read_impls.is_empty() {
            let mut sorted = Covariant::new(with alloc = self.alloc { Vec::with_capacity(self.read_impls.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
            with alloc = self.alloc {
                for (&imp, &(_, digest)) in self.read_impls.iter() {
                    sorted.push((imp, digest));
                }
            }
            sorted.sort_unstable_by_key(|&(imp, _)| imp);
            for &(imp, digest) in sorted.iter() {
                with alloc = reads.get().1 { reads.push(inst_drop_impl_read(imp, digest)) };
            }
        }
        if !self.read_queries.is_empty() {
            let mut sorted = Covariant::new(with alloc = self.alloc { Vec::with_capacity(self.read_queries.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
            with alloc = self.alloc {
                sorted.extend_from_slice(&self.read_queries);
            }
            sorted.sort_unstable();
            dedup_sorted(&mut sorted);
            let mut queries = sorted.iter().copied().peekable();
            while let Some((tr, shape, digest)) = queries.next() {
                let mut h = tc::StableHasher::new("blaze-ladder front2 inst drop trait queries v1");
                h.u64(shape);
                h.u64(digest);
                while let Some((_, shape, digest)) = queries.next_if(|entry| entry.0 == tr) {
                    h.u64(shape);
                    h.u64(digest);
                }
                with alloc = reads.get().1 { reads.push(inst_drop_trait_read(tr, h.finish())) };
            }
        }
    }

    fn copy_from_table(
        &mut self,
        src: tc::PTys<'_>,
        ty: tc::PTy,
        subst: Option<&[tc::PTy]>,
        depth: u32,
        budget: &mut u32,
    ) -> Option<tc::PTy> {
        if depth > MOST_INST_DROP_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        let node = tabled(&mut self.unread, "a type copied into the drop evaluator", src.node(ty))?;
        let mapped = match node {
            tc::PNode::Param(p) => match subst {
                Some(args) => return usize::try_from(p).ok().and_then(|pi| args.get(pi).copied()),
                None => tc::PNode::Param(p),
            },
            tc::PNode::ConstParam(p) => match subst {
                Some(args) => return usize::try_from(p).ok().and_then(|pi| args.get(pi).copied()),
                None => tc::PNode::ConstParam(p),
            },
            tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Str
            | tc::PNode::Never
            | tc::PNode::Infer
            | tc::PNode::Error
            | tc::PNode::ExAuto(_)
            | tc::PNode::Foreign(_) => node,
            tc::PNode::Ref(m, i) => tc::PNode::Ref(m, self.copy_from_table(src, i, subst, depth + 1, budget)?),
            tc::PNode::OutRef(i) => tc::PNode::OutRef(self.copy_from_table(src, i, subst, depth + 1, budget)?),
            tc::PNode::Ptr(m, i) => tc::PNode::Ptr(m, self.copy_from_table(src, i, subst, depth + 1, budget)?),
            tc::PNode::Slice(i) => tc::PNode::Slice(self.copy_from_table(src, i, subst, depth + 1, budget)?),
            tc::PNode::Array(elem, len) => tc::PNode::Array(
                self.copy_from_table(src, elem, subst, depth + 1, budget)?,
                self.copy_from_table(src, len, subst, depth + 1, budget)?,
            ),
            tc::PNode::Pat(base, ranges) => tc::PNode::Pat(
                self.copy_from_table(src, base, subst, depth + 1, budget)?,
                self.copy_list_from_table(src, ranges, subst, depth + 1, budget)?,
            ),
            tc::PNode::Tuple(l) => tc::PNode::Tuple(self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::Record(s, l) => tc::PNode::Record(s, self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::Union(l) => tc::PNode::Union(self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::Adt(k, l) => tc::PNode::Adt(k, self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::FnDef(k, l) => tc::PNode::FnDef(k, self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::FnPtr(l, hdr) => tc::PNode::FnPtr(self.copy_list_from_table(src, l, subst, depth + 1, budget)?, hdr),
            tc::PNode::Closure { owner, ordinal, args } => tc::PNode::Closure {
                owner,
                ordinal,
                args: self.copy_list_from_table(src, args, subst, depth + 1, budget)?,
            },
            tc::PNode::Future(e, o, i) => tc::PNode::Future(
                e,
                self.copy_from_table(src, o, subst, depth + 1, budget)?,
                self.copy_from_table(src, i, subst, depth + 1, budget)?,
            ),
            tc::PNode::Coroutine { owner, ordinal, args } => tc::PNode::Coroutine {
                owner,
                ordinal,
                args: self.copy_list_from_table(src, args, subst, depth + 1, budget)?,
            },
            tc::PNode::Alias { trait_, name, args } => tc::PNode::Alias {
                trait_,
                name,
                args: self.copy_list_from_table(src, args, subst, depth + 1, budget)?,
            },
            tc::PNode::Opaque(k, l) => tc::PNode::Opaque(k, self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::ConstValue { ty: ct, bits } => tc::PNode::ConstValue {
                ty: self.copy_from_table(src, ct, subst, depth + 1, budget)?,
                bits,
            },
            tc::PNode::Dynamic(l) => tc::PNode::Dynamic(self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::ExTrait(k, l) => tc::PNode::ExTrait(k, self.copy_list_from_table(src, l, subst, depth + 1, budget)?),
            tc::PNode::ExProj { trait_, name, args, term } => tc::PNode::ExProj {
                trait_,
                name,
                args: self.copy_list_from_table(src, args, subst, depth + 1, budget)?,
                term: self.copy_from_table(src, term, subst, depth + 1, budget)?,
            },
        };
        tabled(&mut self.unread, "a type interned by the drop evaluator", self.tys.intern(mapped))
    }

    fn copy_list_from_table(
        &mut self,
        src: tc::PTys<'_>,
        list: tc::List,
        subst: Option<&[tc::PTy]>,
        depth: u32,
        budget: &mut u32,
    ) -> Option<tc::List> {
        let items = tabled(&mut self.unread, "a list copied into the drop evaluator", src.list(list))?;
        let mut out = Covariant::new(with alloc = self.alloc { Vec::with_capacity(items.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
        for &it in items {
            with alloc = self.alloc {
                out.push(self.copy_from_table(src, it, subst, depth, budget)?);
            }
        }
        tabled(&mut self.unread, "a list interned by the drop evaluator", self.tys.intern_list(&out))
    }

    fn adt_info<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        adt: tc::ItemKey,
    ) -> InstAdtInfo {
        if let Some(&(_, info)) = self.adt_cache.iter().find(|&&(k, _)| k == adt) {
            return info;
        }
        let inert = langs.manually_drop == Some(adt) || langs.phantom_data == Some(adt);
        // The ADT's head and its `Copy`/`Drop` answers: one not read is the body's refusal
        // (`self.unread`); before, each was dropped (`ensure_one`, `has_impl(..).ok()`) and the
        // ADT taken as "not made" or "drop unknown".
        if !r.store.adts.contains_key(&adt) {
            match r.keys.library_in(r.names, adt) {
                Some(lib) => {
                    super::noted(&mut self.unread, super::ensure_fact(r, adt, Want::Adt(lib), DROP_EVAL_ADT));
                }
                None => super::note_unread(&mut self.unread, FactUnread::Unmade { item: adt, why: AdtUnmade::NoLibraryKey, what: DROP_EVAL_ADT }),
            }
        }
        let uncond_copy = if inert {
            false
        } else {
            let mut scratch = Covariant::new(Vec::new(), self.alloc);
            let copy_impl = match super::has_impl(r, langs.copy, adt) {
                Ok(has) => Some(has),
                Err(super::ImplsUnknown::NoLangItem) => Some(false),
                Err(why) => {
                    super::note_unread(&mut self.unread, FactUnread::Impls { adt, fact: "Copy", why });
                    None
                }
            };
            super::noted(&mut self.unread, is_uncond_copy(r, langs, adt, copy_impl, &mut scratch, self.alloc)).unwrap_or(false)
        };
        let drop_impl = if inert || uncond_copy || langs.drop.is_none() {
            Some(false)
        } else {
            match super::has_impl(r, langs.drop, adt) {
                Ok(has) => Some(has),
                Err(why) => {
                    super::note_unread(&mut self.unread, FactUnread::Impls { adt, fact: "Drop", why });
                    None
                }
            }
        };
        let (made, is_union, generics, lifetimes) = match BodyHeadFacts::new(&*r.store, r.names).adt(adt) {
            Some(row) => (true, row.kind == tc::AdtKind::Union, row.generics, row.lifetimes),
            None => (false, false, 0, 0),
        };
        let mut h = tc::StableHasher::new("blaze-ladder front2 inst drop adt v2");
        h.tag(u8::from(made));
        h.tag(u8::from(is_union));
        h.tag(u8::from(inert));
        h.tag(u8::from(uncond_copy));
        match drop_impl {
            None => h.tag(0),
            Some(false) => h.tag(1),
            Some(true) => h.tag(2),
        }
        h.u32(generics);
        h.u32(lifetimes);
        if let Some(row) = BodyHeadFacts::new(&*r.store, r.names).adt(adt) {
            let stys = r.store.tys.view();
            let mut stack = Covariant::new(Vec::new(), self.alloc);
            h.u32(u32::try_from(row.fields.len()).unwrap_or(u32::MAX));
            for f in row.fields.iter() {
                let mut hb = MOST_DROP_NODES;
                with alloc = self.alloc {
                    hash_pty_structural(stys, f.ty, &mut h, &mut hb, &mut stack);
                }
            }
        }
        // Hash `adt_facts.required(adt)` (including refusal state) so adding or removing `where`
        // outlives clauses on an ADT invalidates cached conditional-`Copy` facts (Rule 21).
        {
            match self.adt_facts {
                None => h.tag(0),
                Some(table) => match table.required(adt.0) {
                    Ok(req) => {
                        h.tag(1);
                        h.u32(u32::try_from(req.params.len()).unwrap_or(u32::MAX));
                        for &(p, reg) in req.params {
                            h.u32(p);
                            hash_region(&mut h, reg);
                        }
                        h.u32(u32::try_from(req.regions.len()).unwrap_or(u32::MAX));
                        for &(a, b) in req.regions {
                            hash_region(&mut h, a);
                            hash_region(&mut h, b);
                        }
                    }
                    Err(refusal) => {
                        h.tag(2);
                        match refusal {
                            OutlivesRefusal::ParamPast { adt: k, index, count } => {
                                h.tag(0);
                                h.u128(k);
                                h.u32(index);
                                h.u32(count);
                            }
                            OutlivesRefusal::Unsolved { adt: k } => {
                                h.tag(1);
                                h.u128(k);
                            }
                            OutlivesRefusal::Rounds { rounds } => {
                                h.tag(2);
                                h.u32(rounds);
                            }
                        }
                    }
                },
            }
        }
        let digest = h.finish();
        if !self.read_adts.iter().any(|&(k, _)| k == adt.0) {
            with alloc = self.alloc {
                self.read_adts.push((adt.0, digest));
            }
        }
        let info = InstAdtInfo { made, is_union, inert, uncond_copy, drop_impl };
        with alloc = self.alloc {
            self.adt_cache.push((adt, info));
        }
        info
    }

    fn eval_inst_ty<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        body: &tc::Checked<'_>,
        ty: tc::PTy,
        depth: u32,
        budget: &mut u32,
    ) -> Option<bool> {
        if depth > MOST_INST_DROP_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        if let Some(&(_, res)) = self.memo.iter().find(|&&(t, _)| t == ty) {
            return res;
        }
        if self.active.contains(&ty) {
            return None;
        }
        with alloc = self.alloc {
            self.active.push(ty);
        }
        let res = self.eval_inst_ty_inner(r, langs, body, ty, depth, budget);
        self.active.pop();
        if res.is_some() {
            with alloc = self.alloc {
                self.memo.push((ty, res));
            }
        }
        res
    }

    fn eval_inst_ty_inner<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        body: &tc::Checked<'_>,
        ty: tc::PTy,
        depth: u32,
        budget: &mut u32,
    ) -> Option<bool> {
        let node = tabled(&mut self.unread, "a type of the drop evaluator", self.tys.view().node(ty))?;
        match node {
            tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Str
            | tc::PNode::Never
            | tc::PNode::Ptr(..)
            | tc::PNode::Ref(..)
            | tc::PNode::FnDef(..)
            | tc::PNode::FnPtr(..)
            | tc::PNode::ConstValue { .. }
            | tc::PNode::ConstParam(_) => Some(false),
            tc::PNode::Array(elem, _) | tc::PNode::Pat(elem, _) | tc::PNode::Slice(elem) => {
                self.eval_inst_ty(r, langs, body, elem, depth + 1, budget)
            }
            tc::PNode::Closure { owner, ordinal, args } => {
                // The checked environment tuple stores references for borrowed places
                // and the exact projected type for each owned capture. A closure from
                // another owner cannot be indexed in this body's capture table.
                if self.owner_loaded != Some(owner) {
                    return None;
                }
                let captures = (*body.closures.column::<3>().get(blaze_own::blaze_int::idx(ordinal))?)?;
                let subst = self.copy_own_list(args)?;
                let env = self.copy_from_table(body.types.view(), captures, Some(&subst), 0, budget)?;
                self.eval_inst_ty(r, langs, body, env, depth + 1, budget)
            }
            tc::PNode::Dynamic(_) => Some(true),
            tc::PNode::Param(_) => {
                if let Some(copy) = langs.copy {
                    if self.owner_traits.iter().any(|(ot, oargs, _)| *ot == copy && oargs.as_slice() == [ty]) {
                        return Some(false);
                    }
                }
                if self.owner_clauses_incomplete || self.unread.is_some() {
                    None
                } else {
                    Some(true)
                }
            }
            tc::PNode::Tuple(l) | tc::PNode::Record(_, l) | tc::PNode::Union(l) => {
                let elems = self.copy_own_list(l)?;
                let mut any_unknown = false;
                for &el in elems.iter() {
                    match self.eval_inst_ty(r, langs, body, el, depth + 1, budget) {
                        Some(true) => return Some(true),
                        Some(false) => {}
                        None => any_unknown = true,
                    }
                }
                if any_unknown { None } else { Some(false) }
            }
            tc::PNode::Alias { trait_: at, name: an, args } => {
                if let Some(norm) = self.normalize_alias(r, langs, ty, 0, budget) {
                    if norm != ty {
                        return self.eval_inst_ty(r, langs, body, norm, depth + 1, budget);
                    }
                }
                if *budget == 0 || self.unread.is_some() || self.owner_clauses_incomplete {
                    return None;
                }
                if let Some(copy) = langs.copy {
                    if self.owner_traits.iter().any(|(ot, oargs, _)| *ot == copy && oargs.as_slice() == [ty]) {
                        return Some(false);
                    }
                }
                // A non-GAT rigid unnormalizable projection (`P::Searcher` for generic `P`, or over
                // a rigid alias/opaque/dyn) not bounded by `Copy` definitively requires drop glue
                // in Rust's polymorphic dropck, rather than being an unread fact.
                if !self.is_non_gat_assoc(r, at, an) {
                    return None;
                }
                let raw_args = self.copy_own_list(args)?;
                let &self_ty = raw_args.first()?;
                let norm_self = self.normalize_deep(r, langs, self_ty, 0, budget)?;
                let rigid = tabled(&mut self.unread, "a rigid alias self type in the drop evaluator", self.tys.view().node(norm_self))?;
                matches!(rigid, tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Dynamic(_)).then_some(true)
            }
            tc::PNode::Adt(adt, args_list) => {
                let info = self.adt_info(r, langs, adt);
                if info.inert || info.uncond_copy {
                    return Some(false);
                }
                if info.drop_impl == Some(true) {
                    return Some(true);
                }
                if info.drop_impl != Some(false) || !info.made {
                    return None;
                }
                if info.is_union {
                    return Some(false);
                }
                let args = self.copy_own_list(args_list)?;
                // Snapshot field types from `r.store.tys` into `self.tys` with `args` substituted
                // before recursing (which borrows `r` mutably).
                let mut field_insts = Covariant::new(Vec::new(), self.alloc);
                {
                    let Some(row) = BodyHeadFacts::new(&*r.store, r.names).adt(adt) else {
                        return None;
                    };
                    let stys = r.store.tys.view();
                    with alloc = self.alloc {
                        field_insts.reserve(row.fields.len());
                    }
                    for f in row.fields.iter() {
                        with alloc = self.alloc {
                            field_insts.push(self.copy_from_table(stys, f.ty, Some(&args), 0, budget));
                        }
                    }
                }
                let mut any_unknown = false;
                for &fi in field_insts.iter() {
                    let Some(fty) = fi else {
                        any_unknown = true;
                        continue;
                    };
                    match self.eval_inst_ty(r, langs, body, fty, depth + 1, budget) {
                        Some(true) => return Some(true),
                        Some(false) => {}
                        None => any_unknown = true,
                    }
                }
                if any_unknown { None } else { Some(false) }
            }
            tc::PNode::OutRef(..) | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
            | tc::PNode::Error | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..)
            | tc::PNode::Foreign(..) => None,
        }
    }

    fn copy_own_list(&mut self, list: tc::List) -> Option<Covariant<'a, Vec<tc::PTy>>> {
        let slice = tabled(&mut self.unread, "a list of the drop evaluator's types", self.tys.view().list(list))?;
        let mut out = Covariant::new(with alloc = self.alloc { Vec::with_capacity(slice.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
        with alloc = self.alloc {
            out.extend_from_slice(slice);
        }
        Some(out)
    }

    /// Recursively normalizes any `PNode::Alias` anywhere inside `ty` (bounded).
    fn normalize_deep<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        ty: tc::PTy,
        norm_depth: u32,
        budget: &mut u32,
    ) -> Option<tc::PTy> {
        if norm_depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return Some(ty);
        }
        *budget -= 1;
        let node = tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.view().node(ty))?;
        match node {
            tc::PNode::Alias { .. } => {
                match self.normalize_alias(r, langs, ty, norm_depth, budget) {
                    Some(norm) => Some(norm),
                    None => Some(ty),
                }
            }
            tc::PNode::Ref(m, i) => {
                let ni = self.normalize_deep(r, langs, i, norm_depth + 1, budget)?;
                if ni == i { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Ref(m, ni))) }
            }
            tc::PNode::Ptr(m, i) => {
                let ni = self.normalize_deep(r, langs, i, norm_depth + 1, budget)?;
                if ni == i { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Ptr(m, ni))) }
            }
            tc::PNode::Slice(i) => {
                let ni = self.normalize_deep(r, langs, i, norm_depth + 1, budget)?;
                if ni == i { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Slice(ni))) }
            }
            tc::PNode::Array(e, c) => {
                let ne = self.normalize_deep(r, langs, e, norm_depth + 1, budget)?;
                if ne == e { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Array(ne, c))) }
            }
            tc::PNode::Pat(b, ranges) => {
                let nb = self.normalize_deep(r, langs, b, norm_depth + 1, budget)?;
                if nb == b { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Pat(nb, ranges))) }
            }
            tc::PNode::Tuple(l) => {
                let nl = self.normalize_list(r, langs, l, norm_depth + 1, budget)?;
                if nl == l { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Tuple(nl))) }
            }
            tc::PNode::Record(s, l) => {
                let nl = self.normalize_list(r, langs, l, norm_depth + 1, budget)?;
                if nl == l { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Record(s, nl))) }
            }
            tc::PNode::Union(l) => {
                let nl = self.normalize_list(r, langs, l, norm_depth + 1, budget)?;
                if nl == l { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Union(nl))) }
            }
            tc::PNode::Adt(k, l) => {
                let nl = self.normalize_list(r, langs, l, norm_depth + 1, budget)?;
                if nl == l { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::Adt(k, nl))) }
            }
            tc::PNode::FnDef(k, l) => {
                let nl = self.normalize_list(r, langs, l, norm_depth + 1, budget)?;
                if nl == l { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::FnDef(k, nl))) }
            }
            tc::PNode::FnPtr(l, hdr) => {
                let nl = self.normalize_list(r, langs, l, norm_depth + 1, budget)?;
                if nl == l { Some(ty) } else { tabled(&mut self.unread, "a type the drop evaluator normalizes", self.tys.intern(tc::PNode::FnPtr(nl, hdr))) }
            }
            tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
            | tc::PNode::Never | tc::PNode::OutRef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. } | tc::PNode::Param(..) | tc::PNode::Opaque(..) | tc::PNode::Infer
            | tc::PNode::Error | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::Dynamic(..)
            | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..) => Some(ty),
        }
    }

    fn normalize_list<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        list: tc::List,
        norm_depth: u32,
        budget: &mut u32,
    ) -> Option<tc::List> {
        let items = self.copy_own_list(list)?;
        let mut changed = false;
        let mut out = Covariant::new(with alloc = self.alloc { Vec::with_capacity(items.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
        for &it in items.iter() {
            let nit = self.normalize_deep(r, langs, it, norm_depth, budget)?;
            if nit != it {
                changed = true;
            }
            with alloc = self.alloc {
                out.push(nit);
            }
        }
        if !changed { Some(list) } else { tabled(&mut self.unread, "a list the drop evaluator normalizes", self.tys.intern_list(&out)) }
    }

    fn normalize_alias<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        ty: tc::PTy,
        norm_depth: u32,
        budget: &mut u32,
    ) -> Option<tc::PTy> {
        if norm_depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        let tc::PNode::Alias { trait_, name, args } = tabled(&mut self.unread, "an alias the drop evaluator normalizes", self.tys.view().node(ty))? else {
            return None;
        };
        let raw_args = self.copy_own_list(args)?;
        let mut norm_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(raw_args.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
        for &a in raw_args.iter() {
            with alloc = self.alloc {
                norm_args.push(self.normalize_deep(r, langs, a, norm_depth + 1, budget)?);
            }
        }
        let memo_key = self.tys.intern_list(&norm_args).ok().map(|l| (self.strict_outlives, trait_, name, l));
        if let Some(key) = memo_key {
            if let Some(&cached) = Map::get(&self.alias_memo, &key) {
                return Some(cached);
            }
        }
        let &self_ty = norm_args.first()?;
        if let Some(&(_, _, _, pterm, _)) = self.owner_projs.iter().find(|(pt, pn, pa, _, pr)| {
            *pt == trait_
                && *pn == name
                && pa.as_slice() == norm_args.as_slice()
                && (!self.strict_outlives || pr.as_ref().map(|values| values.as_slice()) == Some(&[]))
        }) {
            let res = self.normalize_deep(r, langs, pterm, norm_depth + 1, budget);
            if let (Some(key), Some(val)) = (memo_key, res) {
                with alloc = self.alloc {
                    self.alias_memo.insert(key, val);
                }
            }
            return res;
        }
        // Builtin `FnOnce::Output` on `FnPtr` or `FnDef`.
        if langs.fn_traits.contains(&Some(trait_)) && name == tc::Name::of("Output") {
            match tabled(&mut self.unread, "a fn type whose `Output` the drop evaluator reads", self.tys.view().node(self_ty))? {
                tc::PNode::FnPtr(l, _) => {
                    let list = tabled(&mut self.unread, "a fn pointer's inputs and output", self.tys.view().list(l))?;
                    let res = list.last().copied();
                    if let (Some(key), Some(val)) = (memo_key, res) {
                        with alloc = self.alloc {
                            self.alias_memo.insert(key, val);
                        }
                    }
                    return res;
                }
                tc::PNode::FnDef(fn_key, fn_args) => {
                    let fn_args_vec = self.copy_own_list(fn_args)?;
                    let out_ty = r.store.fn_output(fn_key).or_else(|| r.store.fns.get(&fn_key).map(|f| f.output))?;
                    let stys = r.store.tys.view();
                    let inst = self.copy_from_table(stys, out_ty, Some(&fn_args_vec), 0, budget)?;
                    let res = self.normalize_deep(r, langs, inst, norm_depth + 1, budget);
                    if let (Some(key), Some(val)) = (memo_key, res) {
                        with alloc = self.alloc {
                            self.alias_memo.insert(key, val);
                        }
                    }
                    return res;
                }
                tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
                | tc::PNode::Never | tc::PNode::Tuple(..) | tc::PNode::Record(..) | tc::PNode::Union(..)
                | tc::PNode::Ref(..) | tc::PNode::OutRef(..) | tc::PNode::Ptr(..) | tc::PNode::Array(..)
                | tc::PNode::Slice(..) | tc::PNode::Pat(..) | tc::PNode::Adt(..) | tc::PNode::Closure { .. }
                | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Param(..)
                | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error
                | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::Dynamic(..)
                | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..) => {}
            }
        }
        let ImplMatch::Selected { imp, subst, trait_arg_count, .. } =
            self.select_impl(r, langs, trait_, &norm_args, ReqRegs::Exact(&[]), norm_depth + 1, budget)
        else {
            return None;
        };
        let assoc_ty = {
            let head = r.store.impls.get(&imp)?;
            head.assoc.iter().find(|&&(n, _)| n == name).map(|&(_, t)| t)?
        };
        let mut full_subst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(subst.len().saturating_add(norm_args.len()).min(MAX_INITIAL_ROWS)) }, self.alloc);
        with alloc = self.alloc {
            full_subst.extend_from_slice(&subst);
        }
        if let Some(gat_args) = norm_args.as_slice().get(1 + trait_arg_count..) {
            with alloc = self.alloc {
                full_subst.extend_from_slice(gat_args);
            }
        }
        let stys = r.store.tys.view();
        let inst = self.copy_from_table(stys, assoc_ty, Some(&full_subst), 0, budget)?;
        let res = self.normalize_deep(r, langs, inst, norm_depth + 1, budget);
        if let (Some(key), Some(val)) = (memo_key, res) {
            with alloc = self.alloc {
                self.alias_memo.insert(key, val);
            }
        }
        res
    }

    /// Records the header-only Rule 21 digest (`generics`, `polarity`, `self_ty`, `trait_args`)
    /// for a candidate impl before pattern matching. Rejected candidates never pay for source-text
    /// `default` re-lowering (`compute_impl_has_no_default`), `assoc`, regions, or `where`-clauses,
    /// since none of those can make a non-matching header match; matched candidates upgrade to the
    /// full digest in [`Self::record_impl_read`].
    fn record_impl_header_read<'n, S: NamesSource<'n>>(&mut self, r: &Records<'_, 'n, S>, imp: tc::ItemKey) {
        if Map::get(&self.read_impls, &imp.0).is_some() {
            return;
        }
        let store = &*r.store;
        let mut h = tc::StableHasher::new("blaze-ladder front2 inst drop impl header v1");
        if let Some(head) = store.impls.get(&imp) {
            h.tag(1);
            h.u32(head.generics);
            h.tag(match head.polarity {
                tc::ImplPolarity::Positive => 0,
                tc::ImplPolarity::Negative => 1,
                tc::ImplPolarity::Reservation => 2,
            });
            let stys = store.tys.view();
            let mut stack = Covariant::new(Vec::new(), self.alloc);
            let mut hb = MOST_DROP_NODES;
            with alloc = self.alloc {
                hash_pty_structural(stys, head.self_ty, &mut h, &mut hb, &mut stack);
            }
            if let Ok(ta) = stys.list(head.trait_args.list()) {
                h.u32(u32::try_from(ta.len()).unwrap_or(u32::MAX));
                for &t in ta {
                    let mut hb = MOST_DROP_NODES;
                    with alloc = self.alloc {
                        hash_pty_structural(stys, t, &mut h, &mut hb, &mut stack);
                    }
                }
            }
        } else {
            h.tag(0);
        }
        with alloc = self.alloc {
            self.read_impls.insert(imp.0, (false, h.finish()));
        }
    }

    fn record_impl_read<'n, S: NamesSource<'n>>(&mut self, r: &Records<'_, 'n, S>, imp: tc::ItemKey) {
        if Map::get(&self.read_impls, &imp.0).is_some_and(|&(full, _)| full) {
            return;
        }
        let no_default = self.impl_has_no_default_cached(r, imp);
        let store = &*r.store;
        let mut h = tc::StableHasher::new("blaze-ladder front2 inst drop impl v4");
        // Hash structural specialization defaultness (`blaze_zir::body::machine::sig::DEFAULT`) so
        // `type` <-> `default type` invalidates cached conditional-`Copy` selection (Rule 21).
        h.tag(u8::from(no_default));
        if let Some(head) = store.impls.get(&imp) {
            h.tag(1);
            h.u32(head.generics);
            h.tag(match head.polarity {
                tc::ImplPolarity::Positive => 0,
                tc::ImplPolarity::Negative => 1,
                tc::ImplPolarity::Reservation => 2,
            });
            let stys = store.tys.view();
            let mut stack = Covariant::new(Vec::new(), self.alloc);
            let mut hb = MOST_DROP_NODES;
            with alloc = self.alloc {
                hash_pty_structural(stys, head.self_ty, &mut h, &mut hb, &mut stack);
            }
            if let Ok(ta) = stys.list(head.trait_args.list()) {
                h.u32(u32::try_from(ta.len()).unwrap_or(u32::MAX));
                for &t in ta {
                    let mut hb = MOST_DROP_NODES;
                    with alloc = self.alloc {
                        hash_pty_structural(stys, t, &mut h, &mut hb, &mut stack);
                    }
                }
            }
            h.u32(u32::try_from(head.assoc.len()).unwrap_or(u32::MAX));
            let reader = store.regions.reader(store.work_alloc());
            for &(name, ty) in head.assoc.iter() {
                h.u64(name.0);
                let mut hb = MOST_DROP_NODES;
                with alloc = self.alloc {
                    hash_pty_structural(stys, ty, &mut h, &mut hb, &mut stack);
                }
                if let Ok(acol) = reader.impl_assoc(imp, name) {
                    h.tag(1);
                    let asl = acol.as_slice();
                    h.u32(u32::try_from(asl.len()).unwrap_or(u32::MAX));
                    for &r in asl {
                        hash_region(&mut h, r);
                    }
                } else {
                    h.tag(0);
                }
            }
            if let Ok((self_col, trait_col)) = reader.impl_header(imp) {
                h.tag(1);
                let sl = self_col.as_slice();
                h.u32(u32::try_from(sl.len()).unwrap_or(u32::MAX));
                for &r in sl {
                    hash_region(&mut h, r);
                }
                if let Some(tcol) = trait_col {
                    h.tag(1);
                    let tsl = tcol.as_slice();
                    h.u32(u32::try_from(tsl.len()).unwrap_or(u32::MAX));
                    for &r in tsl {
                        hash_region(&mut h, r);
                    }
                } else {
                    h.tag(0);
                }
            } else {
                h.tag(0);
            }
            if let Ok(cls) = reader.clauses(imp) {
                h.tag(1);
                h.u32(u32::try_from(cls.len()).unwrap_or(u32::MAX));
                for cv in cls {
                    h.u32(cv.nth);
                    let sl = cv.col.as_slice();
                    h.u32(u32::try_from(sl.len()).unwrap_or(u32::MAX));
                    for &r in sl {
                        hash_region(&mut h, r);
                    }
                }
            } else {
                h.tag(0);
            }
            if let Some(preds) = store.preds.get(&imp) {
                h.tag(1);
                h.u32(u32::try_from(preds.clauses.len()).unwrap_or(u32::MAX));
                for c in preds.clauses.iter() {
                    match *c {
                        tc::PClause::Trait { trait_, args } => {
                            h.tag(1);
                            h.u128(trait_.0);
                            if let Ok(al) = stys.list(args) {
                                h.u32(u32::try_from(al.len()).unwrap_or(u32::MAX));
                                for &a in al {
                                    let mut hb = MOST_DROP_NODES;
                                    with alloc = self.alloc {
                                        hash_pty_structural(stys, a, &mut h, &mut hb, &mut stack);
                                    }
                                }
                            }
                        }
                        tc::PClause::Projection { trait_, name, args, term } => {
                            h.tag(2);
                            h.u128(trait_.0);
                            h.u64(name.0);
                            if let Ok(al) = stys.list(args) {
                                h.u32(u32::try_from(al.len()).unwrap_or(u32::MAX));
                                for &a in al {
                                    let mut hb = MOST_DROP_NODES;
                                    with alloc = self.alloc {
                                        hash_pty_structural(stys, a, &mut h, &mut hb, &mut stack);
                                    }
                                }
                            }
                            let mut hb = MOST_DROP_NODES;
                            with alloc = self.alloc {
                                hash_pty_structural(stys, term, &mut h, &mut hb, &mut stack);
                            }
                        }
                        tc::PClause::TypeOutlives { ty, region } => {
                            h.tag(4);
                            let mut hb = MOST_DROP_NODES;
                            with alloc = self.alloc {
                                hash_pty_structural(stys, ty, &mut h, &mut hb, &mut stack);
                            }
                            hash_region(&mut h, region);
                        }
                        tc::PClause::RegionOutlives { long, short } => {
                            h.tag(5);
                            hash_region(&mut h, long);
                            hash_region(&mut h, short);
                        }
                        tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. } => h.tag(3),
                    }
                }
            } else {
                h.tag(0);
            }
        } else {
            h.tag(0);
        }
        with alloc = self.alloc {
            self.read_impls.insert(imp.0, (true, h.finish()));
        }
    }

    /// The header need not bind every parameter. For example, the only occurrence
    /// constraining `T` in `Iterator for Copied<I>` is `I: Iterator<Item = &'a T>`.
    /// Solve projections over known parameters and match their values against the
    /// RHS patterns. These are candidate substitutions only: selection still proves
    /// every impl predicate, including the equalities used here.
    fn bind_projection_params<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        imp: tc::ItemKey,
        subst: &mut [Option<tc::PTy>],
        norm_depth: u32,
        budget: &mut u32,
    ) -> Option<()> {
        let count = r.store.preds.get(&imp)?.clauses.len();
        loop {
            let bound = subst.iter().filter(|slot| slot.is_some()).count();
            'clauses: for nth in 0..count {
                *budget = budget.checked_sub(1)?;
                let tc::PClause::Projection { trait_, args, name, term } = *r.store.preds.get(&imp)?.clauses.as_slice().get(nth)? else {
                    continue;
                };
                let stys = r.store.tys.view();
                let inputs = tabled(&mut self.unread, "a projection binding an impl parameter", stys.list(args))?;
                let mut actual = Covariant::new(Vec::new(), self.alloc);
                for &arg in inputs {
                    let tc::PNode::Param(p) = tabled(&mut self.unread, "a projection input", stys.node(arg))? else {
                        continue 'clauses;
                    };
                    let Some(t) = *subst.get(blaze_own::blaze_int::idx(p))? else { continue 'clauses };
                    with alloc = self.alloc { actual.push(t) }
                }
                let args = tabled(&mut self.unread, "a projection's known arguments", self.tys.intern_list(&actual))?;
                let alias = tabled(&mut self.unread, "a parameter-binding projection", self.tys.intern(tc::PNode::Alias { trait_, name, args }))?;
                let Some(value) = self.normalize_alias(r, langs, alias, norm_depth + 1, budget) else { continue };
                if !match_pattern(r.store.tys.view(), term, self.tys.view(), value, subst, 0) {
                    return None;
                }
                if subst.iter().all(Option::is_some) {
                    return Some(());
                }
            }
            if subst.iter().filter(|slot| slot.is_some()).count() == bound {
                return None;
            }
        }
    }

    fn select_impl<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        trait_: tc::ItemKey,
        args: &[tc::PTy],
        req_regs: ReqRegs<'_>,
        norm_depth: u32,
        budget: &mut u32,
    ) -> ImplMatch<'a> {
        if norm_depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return ImplMatch::Unknown;
        }
        *budget -= 1;
        let Some((&self_ty, after_self)) = args.split_first() else { return ImplMatch::Unknown };
        if self.active_goals.contains(&(trait_, self_ty)) {
            return ImplMatch::Unknown;
        }
        let shape = match shape_of(self.tys.view(), self_ty) {
            Some(s) => s,
            None if matches!(self.tys.view().node(self_ty), Ok(tc::PNode::Param(_))) => tc::Shape::Param,
            None => return ImplMatch::Unknown,
        };
        let answered = answer_impls(r, trait_, shape);
        let copied;
        let (impls, has_gap) = if let Some(v) = &answered {
            (v.as_slice(), false)
        } else if let Some(got) = r.buckets.as_ref().and_then(|b| b.impls_of(trait_, shape)).filter(|got| !got.is_empty()) {
            let alloc = r.store.work_alloc();
            copied = with alloc = alloc {
                Covariant::new(Vec::from_slice(got), alloc)
            };
            (copied.as_slice(), true)
        } else {
            return ImplMatch::Unknown;
        };
        // Record Rule 21 digest for this `(trait_, shape) -> impls` query.
        {
            let mut sh = tc::StableHasher::new("blaze-ladder front2 inst drop shape v1");
            hash_shape(&mut sh, shape);
            let shape_digest = sh.finish();
            let mut ih = tc::StableHasher::new("blaze-ladder front2 inst drop impls v2");
            ih.tag(u8::from(has_gap));
            ih.u32(u32::try_from(impls.len()).unwrap_or(u32::MAX));
            for &imp in impls.iter() {
                ih.u128(imp.0);
            }
            let impls_digest = ih.finish();
            if !self.read_queries.iter().any(|&(t, sd, _)| t == trait_.0 && sd == shape_digest) {
                with alloc = self.alloc {
                    self.read_queries.push((trait_.0, shape_digest, impls_digest));
                }
            }
        }
        if impls.len() > MOST_INST_DROP_CANDIDATES {
            return ImplMatch::Unknown;
        }
        with alloc = self.alloc {
            self.active_goals.push((trait_, self_ty));
        }
        let mut matched: Option<(tc::ItemKey, Covariant<'a, Vec<tc::PTy>>, usize, Covariant<'a, Vec<Option<Option<u32>>>>)> = None;
        let mut matched_outlives: Option<(
            tc::ItemKey,
            Covariant<'a, Vec<tc::PTy>>,
            usize,
            Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>,
            Covariant<'a, Vec<Option<Option<u32>>>>,
        )> = None;
        let mut saw_unknown = false;
        let mut saw_outlives_unproven = false;
        'candidates: for &imp in impls.iter() {
            if !r.store.impls.contains_key(&imp) {
                // A candidate impl's head not made is the body's refusal (before, a dropped
                // `bool`); the candidate stays unknown so the selection still answers no impl.
                let made = match r.keys.library_in(r.names, imp) {
                    Some(lib) => super::noted(&mut self.unread, super::ensure_fact(r, imp, Want::Impl(lib), DROP_EVAL_IMPL)).is_some(),
                    None => {
                        super::note_unread(&mut self.unread, FactUnread::Unmade { item: imp, why: AdtUnmade::NoLibraryKey, what: DROP_EVAL_IMPL });
                        false
                    }
                };
                if !made {
                    saw_unknown = true;
                    continue;
                }
            }
            self.record_impl_header_read(r, imp);
            let mut subst_buf = [None; 64];
            let (slots, trait_arg_count) = {
                let Some(head) = r.store.impls.get(&imp) else {
                    saw_unknown = true;
                    continue;
                };
                if head.polarity != tc::ImplPolarity::Positive {
                    continue;
                }
                let Some(slots) = subst_buf.get_mut(..blaze_own::blaze_int::idx(head.generics)) else {
                    saw_unknown = true;
                    continue;
                };
                let stys = r.store.tys.view();
                let Some(head_ta) = tabled(&mut self.unread, "a candidate impl's trait arguments", stys.list(head.trait_args.list())) else {
                    saw_unknown = true;
                    continue;
                };
                if after_self.len() < head_ta.len() {
                    continue;
                }
                let mut ok = match_pattern(stys, head.self_ty, self.tys.view(), self_ty, slots, 0);
                if ok {
                    for (&pat_a, &val_a) in head_ta.iter().zip(after_self.iter()) {
                        if !match_pattern(stys, pat_a, self.tys.view(), val_a, slots, 0) {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                (slots, head_ta.len())
            };
            self.record_impl_read(r, imp);
            if slots.iter().any(Option::is_none)
                && (self.strict_outlives || self.bind_projection_params(r, langs, imp, slots, norm_depth, budget).is_none())
            {
                saw_unknown = true;
                continue;
            }
            let mut subst = Covariant::new(with alloc = self.alloc { Vec::with_capacity(slots.len()) }, self.alloc);
            for &slot in slots.iter() {
                let Some(ty) = slot else {
                    saw_unknown = true;
                    continue 'candidates;
                };
                with alloc = self.alloc { subst.push(ty) }
            }
            // When checking a trait goal under `strict_outlives`, verify the candidate impl's
            // header regions. For a top-level `Copy` impl (`norm_depth == 1`, `req_regs == Some(&[])`),
            // map every slot of `self_col` (both top-level ADT lifetimes and lifetimes nested
            // inside type arguments, e.g. `Copy for NestedRef<'a, &'a u8>` or
            // `Copy for TwoArgs<'a, T, &'a u8>`) to its exact concrete origin index in `self_ty`,
            // translating `'static` and repeated lifetime params into `CopyOutlives` obligations.
            let mut header_obs = Covariant::new(Vec::new(), self.alloc);
            let mut imp_lt_map = Covariant::new(Vec::new(), self.alloc);
            if self.strict_outlives {
                let slot_base = match req_regs {
                    ReqRegs::Exact(&[]) if norm_depth == 1 => Some(0u32),
                    ReqRegs::Mapped { self_slot_base, .. } => self_slot_base,
                    ReqRegs::Exact(_) | ReqRegs::Unchecked => None,
                };
                let mapped_self_pos = if let Some((base, pat_self)) = slot_base.and_then(|base| r.store.impls.get(&imp).map(|h| (base, h.self_ty))) {
                    let mut pos = Covariant::new(Vec::new(), self.alloc);
                    let mut param_slots = Covariant::new(Vec::new(), self.alloc);
                    let mut next_concrete = base;
                    if self.map_self_col_slots(
                        r,
                        langs,
                        pat_self,
                        self_ty,
                        &mut pos,
                        Some(&mut param_slots),
                        Some(&mut header_obs),
                        &mut next_concrete,
                        0,
                        budget,
                    ) {
                        Some(pos)
                    } else {
                        None
                    }
                } else {
                    None
                };
                let alloc = self.alloc;
                let check_self_col = |sc: &[Region],
                                      obs: &mut Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>,
                                      lt_map: &mut Covariant<'a, Vec<Option<Option<u32>>>>,
                                      used_fallback: &mut bool|
                 -> bool {
                    if let Some(slot_pos) = mapped_self_pos.as_ref().filter(|pos| pos.len() == sc.len()) {
                        for (j, &reg) in sc.iter().enumerate() {
                            let Some(&cj) = slot_pos.as_slice().get(j) else { return false };
                            match reg {
                                Region::Static => with alloc = alloc { push_slot_eq(obs, None, Some(cj)) },
                                Region::Param(p) => {
                                    if !(with alloc = alloc { bind_imp_lt_slot(lt_map, obs, p, Some(cj)) }) {
                                        return false;
                                    }
                                }
                                Region::Late { .. } => return false,
                            }
                        }
                        true
                    } else {
                        *used_fallback = true;
                        sc.iter().enumerate().all(|(i, reg)| {
                            matches!(*reg, Region::Param(_))
                                && sc.get(..i).is_some_and(|prev| !prev.contains(reg))
                        })
                    }
                };
                let regs_ok = match req_regs {
                    ReqRegs::Exact(rr) => {
                        let reader = r.store.regions.reader(r.store.work_alloc());
                        let mut used_fallback = false;
                        match reader.impl_header(imp) {
                            Ok((self_col, Some(tcol))) => {
                                let sc = self_col.as_slice();
                                let tc = tcol.as_slice();
                                check_self_col(sc, &mut header_obs, &mut imp_lt_map, &mut used_fallback)
                                    && tc.len() == rr.len().saturating_add(sc.len())
                                    && tc.get(..rr.len()) == Some(rr)
                                    && tc.get(rr.len()..) == Some(sc)
                            }
                            Ok((self_col, None)) => {
                                let sc = self_col.as_slice();
                                rr.is_empty() && check_self_col(sc, &mut header_obs, &mut imp_lt_map, &mut used_fallback)
                            }
                            Err(_) => false,
                        }
                    }
                    ReqRegs::Mapped { mapped, .. } => {
                        let reader = r.store.regions.reader(r.store.work_alloc());
                        let mut used_fallback = false;
                        match reader.impl_header(imp) {
                            Ok((self_col, Some(tcol))) => {
                                let sc = self_col.as_slice();
                                let tc = tcol.as_slice();
                                if !check_self_col(sc, &mut header_obs, &mut imp_lt_map, &mut used_fallback)
                                    || tc.len() != mapped.len().saturating_add(sc.len())
                                    || tc.get(mapped.len()..) != Some(sc)
                                {
                                    false
                                } else {
                                    let trait_regs = tc.get(..mapped.len()).unwrap_or(&[]);
                                    let mut ok = true;
                                    for (&imp_r, &req_slot) in trait_regs.iter().zip(mapped.iter()) {
                                        match imp_r {
                                            Region::Static => with alloc = self.alloc { push_slot_eq(&mut header_obs, None, req_slot) },
                                            Region::Param(p) => {
                                                if used_fallback && sc.contains(&imp_r) {
                                                    ok = false;
                                                    break;
                                                }
                                                if !(with alloc = self.alloc { bind_imp_lt_slot(&mut imp_lt_map, &mut header_obs, p, req_slot) }) {
                                                    ok = false;
                                                    break;
                                                }
                                            }
                                            Region::Late { .. } => {
                                                ok = false;
                                                break;
                                            }
                                        }
                                    }
                                    ok
                                }
                            }
                            Ok((self_col, None)) => {
                                let sc = self_col.as_slice();
                                mapped.is_empty() && check_self_col(sc, &mut header_obs, &mut imp_lt_map, &mut used_fallback)
                            }
                            Err(_) => false,
                        }
                    }
                    ReqRegs::Unchecked => false,
                };
                if !regs_ok {
                    saw_outlives_unproven = true;
                    continue;
                }
            }
            match self.check_impl_clauses(r, langs, imp, self_ty, &subst, norm_depth + 1, budget) {
                Truth::True => {
                    if matched.is_some() || matched_outlives.is_some() {
                        // Two distinct impls both proved: ambiguous, refuse conservatively.
                        self.active_goals.pop();
                        return ImplMatch::Unknown;
                    }
                    if header_obs.is_empty() {
                        matched = Some((imp, subst, trait_arg_count, imp_lt_map));
                    } else {
                        matched_outlives = Some((imp, subst, trait_arg_count, header_obs, imp_lt_map));
                    }
                }
                Truth::TrueIfOutlives(mut obs) => {
                    if matched.is_some() || matched_outlives.is_some() {
                        self.active_goals.pop();
                        return ImplMatch::Unknown;
                    }
                    for &ob in header_obs.iter() {
                        if !obs.contains(&ob) {
                            with alloc = self.alloc {
                                obs.push(ob);
                            }
                        }
                    }
                    matched_outlives = Some((imp, subst, trait_arg_count, obs, imp_lt_map));
                }
                Truth::False => {}
                Truth::OutlivesUnproven => saw_outlives_unproven = true,
                Truth::Unknown => saw_unknown = true,
            }
        }
        self.active_goals.pop();
        match (matched, matched_outlives, saw_unknown || has_gap) {
            (Some((imp, subst, trait_arg_count, imp_lt_map)), None, false) => {
                ImplMatch::Selected { imp, subst, trait_arg_count, imp_lt_map }
            }
            // By Rust coherence (E0119) + RFC 1210, a positive impl with no `default` items cannot
            // be overlapped or specialized by another impl, so an unrelated candidate gap or
            // unknown clause in a large bucket (e.g. `IntoIterator for &T`) cannot override it.
            // Conversely, `ImplMatch::None` still requires `!saw_unknown && !has_gap`.
            (Some((imp, subst, trait_arg_count, imp_lt_map)), None, true) if self.impl_has_no_default(r, imp) => {
                ImplMatch::Selected { imp, subst, trait_arg_count, imp_lt_map }
            }
            (None, Some((imp, subst, trait_arg_count, outlives, imp_lt_map)), false) => {
                ImplMatch::SelectedIfOutlives { imp, subst, trait_arg_count, outlives, imp_lt_map }
            }
            (None, Some((imp, subst, trait_arg_count, outlives, imp_lt_map)), true) if self.impl_has_no_default(r, imp) => {
                ImplMatch::SelectedIfOutlives { imp, subst, trait_arg_count, outlives, imp_lt_map }
            }
            (None, None, false) if saw_outlives_unproven => ImplMatch::OutlivesUnproven,
            (None, None, false) if shape != tc::Shape::Param => ImplMatch::None,
            (None, None, _) if self.strict_outlives && !matches!(req_regs, ReqRegs::Exact(&[])) => ImplMatch::OutlivesUnproven,
            (Some(_), Some(_), _) | (Some(_), None, true) | (None, Some(_), true) | (None, None, _) => ImplMatch::Unknown,
        }
    }

    /// Flattened region-slot count (`npos`) of concrete `ty` in `self.tys` (for skipping over
    /// concrete type arguments substituted into impl `Param` positions).
    fn concrete_npos<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        ty: tc::PTy,
        depth: u32,
        budget: &mut u32,
    ) -> Option<u32> {
        if depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        match self.tys.view().node(ty).ok()? {
            tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Str
            | tc::PNode::Never
            | tc::PNode::ConstValue { .. }
            | tc::PNode::ConstParam(_)
            | tc::PNode::Param(_)
            | tc::PNode::Foreign(_) => Some(0),
            tc::PNode::Ref(_, inner) => Some(1u32.checked_add(self.concrete_npos(r, langs, inner, depth + 1, budget)?)?),
            tc::PNode::Ptr(_, inner) | tc::PNode::Slice(inner) | tc::PNode::Array(inner, _) | tc::PNode::Pat(inner, _) => {
                self.concrete_npos(r, langs, inner, depth + 1, budget)
            }
            tc::PNode::Tuple(l) | tc::PNode::Record(_, l) | tc::PNode::Union(l) | tc::PNode::FnPtr(l, _) => {
                let elems = self.copy_own_list(l)?;
                let mut n = 0u32;
                for &el in elems.iter() {
                    n = n.checked_add(self.concrete_npos(r, langs, el, depth + 1, budget)?)?;
                }
                Some(n)
            }
            tc::PNode::Adt(adt, l) => {
                let info = self.adt_info(r, langs, adt);
                if !info.made {
                    return None;
                }
                let mut n = r.store.adts.get(&adt)?.lifetimes;
                let args = self.copy_own_list(l)?;
                for &a in args.iter() {
                    n = n.checked_add(self.concrete_npos(r, langs, a, depth + 1, budget)?)?;
                }
                Some(n)
            }
            tc::PNode::OutRef(..) | tc::PNode::FnDef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
            | tc::PNode::Error | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
            | tc::PNode::ExAuto(..) => None,
        }
    }

    /// Maps every region slot in impl header pattern `pat_ty` (in `r.store.tys`) to its exact
    /// flattened concrete origin offset in `concrete_ty` (in `self.tys`), optionally recording
    /// every matched `Param(p)`'s concrete `(base_slot, slot_count)` and equating repeated
    /// occurrences of the same `Param(p)`.
    fn map_self_col_slots<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        pat_ty: tc::PTy,
        concrete_ty: tc::PTy,
        out_pos: &mut Covariant<'a, Vec<u32>>,
        mut param_slots: Option<&mut Covariant<'a, Vec<Option<(u32, u32)>>>>,
        mut dup_param_obs: Option<&mut Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>>,
        next_concrete: &mut u32,
        depth: u32,
        budget: &mut u32,
    ) -> bool {
        if depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return false;
        }
        *budget -= 1;
        let Ok(pat_node) = r.store.tys.view().node(pat_ty) else { return false };
        let Ok(conc_node) = self.tys.view().node(concrete_ty) else { return false };
        match (pat_node, conc_node) {
            (tc::PNode::Param(p), _) => {
                let Some(n) = self.concrete_npos(r, langs, concrete_ty, depth + 1, budget) else {
                    return false;
                };
                let base = *next_concrete;
                let Some(next) = base.checked_add(n) else { return false };
                if let Some(ps) = param_slots.as_deref_mut() {
                    if let Ok(pi) = usize::try_from(p) {
                        if ps.len() <= pi {
                            with alloc = self.alloc {
                                ps.resize(pi + 1, None);
                            }
                        }
                        if let Some(entry) = ps.as_mut_slice().get_mut(pi) {
                            match *entry {
                                None => *entry = Some((base, n)),
                                Some((prev_base, prev_n)) => {
                                    if prev_n != n {
                                        return false;
                                    }
                                    if let Some(obs) = dup_param_obs.as_deref_mut() {
                                        for k in 0..n {
                                            let Some(s0) = prev_base.checked_add(k) else { return false };
                                            let Some(s1) = base.checked_add(k) else { return false };
                                            with alloc = self.alloc {
                                                push_slot_eq(obs, Some(s0), Some(s1));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                *next_concrete = next;
                true
            }
            (
                tc::PNode::Bool
                | tc::PNode::Char
                | tc::PNode::Int(_)
                | tc::PNode::Uint(_)
                | tc::PNode::Float(_)
                | tc::PNode::Str
                | tc::PNode::Never
                | tc::PNode::ConstValue { .. }
                | tc::PNode::ConstParam(_)
                | tc::PNode::Foreign(_),
                _,
            ) => true,
            (tc::PNode::Ref(_, pi), tc::PNode::Ref(_, ci)) => {
                with alloc = self.alloc {
                    out_pos.push(*next_concrete);
                }
                let Some(next) = next_concrete.checked_add(1) else { return false };
                *next_concrete = next;
                self.map_self_col_slots(r, langs, pi, ci, out_pos, param_slots, dup_param_obs, next_concrete, depth + 1, budget)
            }
            (tc::PNode::Ptr(_, pi), tc::PNode::Ptr(_, ci))
            | (tc::PNode::Slice(pi), tc::PNode::Slice(ci))
            | (tc::PNode::Array(pi, _), tc::PNode::Array(ci, _))
            | (tc::PNode::Pat(pi, _), tc::PNode::Pat(ci, _)) => {
                self.map_self_col_slots(r, langs, pi, ci, out_pos, param_slots, dup_param_obs, next_concrete, depth + 1, budget)
            }
            (tc::PNode::Tuple(pl), tc::PNode::Tuple(cl))
            | (tc::PNode::Record(_, pl), tc::PNode::Record(_, cl))
            | (tc::PNode::Union(pl), tc::PNode::Union(cl)) => {
                let Ok(ps) = r.store.tys.view().list(pl) else { return false };
                let mut pat_elems = Covariant::new(with alloc = self.alloc { Vec::with_capacity(ps.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                with alloc = self.alloc {
                    pat_elems.extend_from_slice(ps);
                }
                let Some(conc_elems) = self.copy_own_list(cl) else { return false };
                if pat_elems.len() != conc_elems.len() {
                    return false;
                }
                for (&pe, &ce) in pat_elems.iter().zip(conc_elems.iter()) {
                    if !self.map_self_col_slots(
                        r,
                        langs,
                        pe,
                        ce,
                        out_pos,
                        param_slots.as_deref_mut(),
                        dup_param_obs.as_deref_mut(),
                        next_concrete,
                        depth + 1,
                        budget,
                    ) {
                        return false;
                    }
                }
                true
            }
            (tc::PNode::Adt(padt, pl), tc::PNode::Adt(cadt, cl)) if padt == cadt => {
                let info = self.adt_info(r, langs, padt);
                if !info.made {
                    return false;
                }
                let Some(lts) = r.store.adts.get(&padt).map(|row| row.lifetimes) else {
                    return false;
                };
                for _ in 0..lts {
                    with alloc = self.alloc {
                        out_pos.push(*next_concrete);
                    }
                    let Some(next) = next_concrete.checked_add(1) else { return false };
                    *next_concrete = next;
                }
                let Ok(ps) = r.store.tys.view().list(pl) else { return false };
                let mut pat_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(ps.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                with alloc = self.alloc {
                    pat_args.extend_from_slice(ps);
                }
                let Some(conc_args) = self.copy_own_list(cl) else { return false };
                if pat_args.len() != conc_args.len() {
                    return false;
                }
                for (&pa, &ca) in pat_args.iter().zip(conc_args.iter()) {
                    if !self.map_self_col_slots(
                        r,
                        langs,
                        pa,
                        ca,
                        out_pos,
                        param_slots.as_deref_mut(),
                        dup_param_obs.as_deref_mut(),
                        next_concrete,
                        depth + 1,
                        budget,
                    ) {
                        return false;
                    }
                }
                true
            }
            (tc::PNode::Tuple(..) | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::Ref(..) | tc::PNode::OutRef(..)
            | tc::PNode::Ptr(..) | tc::PNode::Array(..) | tc::PNode::Slice(..) | tc::PNode::Pat(..) | tc::PNode::Adt(..)
            | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
            | tc::PNode::Error | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
            | tc::PNode::ExAuto(..), _) => false,
        }
    }

    /// Expands a projection clause's pattern term `pat_term` (in `r.store.tys`) and its written
    /// region slots `pat_term_mapped` against its concrete substitution `inst_term` (in
    /// `self.tys`), filling any `Param(p)`'s concrete slots from `param_slot_base[p]`.
    fn build_inst_term_mapped<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        pat_term: tc::PTy,
        inst_term: tc::PTy,
        pat_term_mapped: &[Option<u32>],
        pat_cursor: &mut usize,
        param_slot_base: &[Option<(u32, u32)>],
        out: &mut Covariant<'a, Vec<Option<u32>>>,
        depth: u32,
        budget: &mut u32,
    ) -> bool {
        if depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return false;
        }
        *budget -= 1;
        let Ok(pat_node) = r.store.tys.view().node(pat_term) else { return false };
        let Ok(inst_node) = self.tys.view().node(inst_term) else { return false };
        match (pat_node, inst_node) {
            (tc::PNode::Param(p), _) => {
                let Some((base, n)) = usize::try_from(p).ok().and_then(|pi| param_slot_base.get(pi).copied().flatten()) else {
                    return false;
                };
                if self.concrete_npos(r, langs, inst_term, depth + 1, budget) != Some(n) {
                    return false;
                }
                for k in 0..n {
                    let Some(slot) = base.checked_add(k) else { return false };
                    with alloc = self.alloc {
                        out.push(Some(slot));
                    }
                }
                true
            }
            (
                tc::PNode::Bool
                | tc::PNode::Char
                | tc::PNode::Int(_)
                | tc::PNode::Uint(_)
                | tc::PNode::Float(_)
                | tc::PNode::Str
                | tc::PNode::Never
                | tc::PNode::ConstValue { .. }
                | tc::PNode::ConstParam(_)
                | tc::PNode::Foreign(_),
                _,
            ) => true,
            (tc::PNode::Ref(_, pi), tc::PNode::Ref(_, ci)) => {
                let Some(&slot) = pat_term_mapped.get(*pat_cursor) else { return false };
                *pat_cursor += 1;
                with alloc = self.alloc {
                    out.push(slot);
                }
                self.build_inst_term_mapped(r, langs, pi, ci, pat_term_mapped, pat_cursor, param_slot_base, out, depth + 1, budget)
            }
            (tc::PNode::Ptr(_, pi), tc::PNode::Ptr(_, ci))
            | (tc::PNode::Slice(pi), tc::PNode::Slice(ci))
            | (tc::PNode::Array(pi, _), tc::PNode::Array(ci, _))
            | (tc::PNode::Pat(pi, _), tc::PNode::Pat(ci, _)) => {
                self.build_inst_term_mapped(r, langs, pi, ci, pat_term_mapped, pat_cursor, param_slot_base, out, depth + 1, budget)
            }
            (tc::PNode::Tuple(pl), tc::PNode::Tuple(cl))
            | (tc::PNode::Record(_, pl), tc::PNode::Record(_, cl))
            | (tc::PNode::Union(pl), tc::PNode::Union(cl)) => {
                let Ok(ps) = r.store.tys.view().list(pl) else { return false };
                let mut pat_elems = Covariant::new(with alloc = self.alloc { Vec::with_capacity(ps.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                with alloc = self.alloc {
                    pat_elems.extend_from_slice(ps);
                }
                let Some(inst_elems) = self.copy_own_list(cl) else { return false };
                if pat_elems.len() != inst_elems.len() {
                    return false;
                }
                for (&pe, &ie) in pat_elems.iter().zip(inst_elems.iter()) {
                    if !self.build_inst_term_mapped(
                        r,
                        langs,
                        pe,
                        ie,
                        pat_term_mapped,
                        pat_cursor,
                        param_slot_base,
                        out,
                        depth + 1,
                        budget,
                    ) {
                        return false;
                    }
                }
                true
            }
            (tc::PNode::Adt(padt, pl), tc::PNode::Adt(cadt, cl)) if padt == cadt => {
                let info = self.adt_info(r, langs, padt);
                if !info.made {
                    return false;
                }
                let Some(lts) = r.store.adts.get(&padt).map(|row| row.lifetimes) else {
                    return false;
                };
                for _ in 0..lts {
                    let Some(&slot) = pat_term_mapped.get(*pat_cursor) else { return false };
                    *pat_cursor += 1;
                    with alloc = self.alloc {
                        out.push(slot);
                    }
                }
                let Ok(ps) = r.store.tys.view().list(pl) else { return false };
                let mut pat_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(ps.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                with alloc = self.alloc {
                    pat_args.extend_from_slice(ps);
                }
                let Some(inst_args) = self.copy_own_list(cl) else { return false };
                if pat_args.len() != inst_args.len() {
                    return false;
                }
                for (&pa, &ia) in pat_args.iter().zip(inst_args.iter()) {
                    if !self.build_inst_term_mapped(
                        r,
                        langs,
                        pa,
                        ia,
                        pat_term_mapped,
                        pat_cursor,
                        param_slot_base,
                        out,
                        depth + 1,
                        budget,
                    ) {
                        return false;
                    }
                }
                true
            }
            (tc::PNode::Tuple(..) | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::Ref(..) | tc::PNode::OutRef(..)
            | tc::PNode::Ptr(..) | tc::PNode::Array(..) | tc::PNode::Slice(..) | tc::PNode::Pat(..) | tc::PNode::Adt(..)
            | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
            | tc::PNode::Error | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
            | tc::PNode::ExAuto(..), _) => false,
        }
    }

    /// Counts the region slots of a pattern type `ty` in `r.store.tys` (where `Param(_)` carries
    /// `0` slots in a clause's `RegionCol`).
    fn store_ty_slots<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        ty: tc::PTy,
        depth: u32,
        budget: &mut u32,
    ) -> Option<usize> {
        if depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        let node = r.store.tys.view().node(ty).ok()?;
        match node {
            tc::PNode::Param(_)
            | tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Str
            | tc::PNode::Never
            | tc::PNode::ConstValue { .. }
            | tc::PNode::ConstParam(_)
            | tc::PNode::Foreign(_) => Some(0),
            tc::PNode::Ref(_, inner) => self.store_ty_slots(r, langs, inner, depth + 1, budget)?.checked_add(1),
            tc::PNode::Ptr(_, inner)
            | tc::PNode::Slice(inner)
            | tc::PNode::Array(inner, _)
            | tc::PNode::Pat(inner, _) => self.store_ty_slots(r, langs, inner, depth + 1, budget),
            tc::PNode::Tuple(l) | tc::PNode::Record(_, l) | tc::PNode::Union(l) => {
                let elems = r.store.tys.view().list(l).ok()?;
                let mut copy = Covariant::new(with alloc = self.alloc { Vec::with_capacity(elems.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                with alloc = self.alloc {
                    copy.extend_from_slice(elems);
                }
                let mut total = 0usize;
                for &el in copy.iter() {
                    total = total.checked_add(self.store_ty_slots(r, langs, el, depth + 1, budget)?)?;
                }
                Some(total)
            }
            tc::PNode::Adt(adt, l) => {
                let info = self.adt_info(r, langs, adt);
                if !info.made {
                    return None;
                }
                let lts = usize::try_from(r.store.adts.get(&adt)?.lifetimes).ok()?;
                let args = r.store.tys.view().list(l).ok()?;
                let mut copy = Covariant::new(with alloc = self.alloc { Vec::with_capacity(args.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                with alloc = self.alloc {
                    copy.extend_from_slice(args);
                }
                let mut total = lts;
                for &a in copy.iter() {
                    total = total.checked_add(self.store_ty_slots(r, langs, a, depth + 1, budget)?)?;
                }
                Some(total)
            }
            tc::PNode::OutRef(..) | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
            | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
            | tc::PNode::Error | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
            | tc::PNode::ExAuto(..) => None,
        }
    }

    /// Structurally checks whether `imp` has neither a `default impl` header nor any active
    /// `default` member (`default fn`, `default type`, `default const`) by inspecting lowered
    /// signature flags (`blaze_zir::body::machine::sig::DEFAULT`), ignoring comments, identifiers, and
    /// expressions.
    fn compute_impl_has_no_default<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, imp: tc::ItemKey) -> bool {
        #[cfg(test)]
        NO_DEFAULT_SCANS.set(NO_DEFAULT_SCANS.get() + 1);
        let Some(lib) = r.keys.library_in(r.names, imp) else {
            return false;
        };
        let Some(item) = r.names.text_of(lib) else {
            return false;
        };
        let header_has_default = match crate::front2::heads::with_lowered(r.names, lib, item.text, |v| {
            v.head.get(blaze_zir::body::head::FLAGS).is_some_and(|&f| f & blaze_zir::body::machine::sig::DEFAULT != 0)
        }) {
            Ok(d) => d,
            Err(_) => return false,
        };
        if header_has_default {
            return false;
        }
        let mut ok = true;
        r.names.each_member(lib, &mut |m| {
            if !ok || m.kind == blaze_surface::ItemKind::MacroCall {
                return;
            }
            if m.detail.is_none() {
                ok = false;
                return;
            }
            match crate::front2::heads::with_lowered(r.names, lib, m.text, |mv| {
                if mv.cfg_out() {
                    return false;
                }
                mv.head.get(blaze_zir::body::head::FLAGS).is_some_and(|&f| f & blaze_zir::body::machine::sig::DEFAULT != 0)
            }) {
                Ok(true) | Err(_) => ok = false,
                Ok(false) => {}
            }
        });
        ok
    }

    fn impl_has_no_default_cached<'n, S: NamesSource<'n>>(&mut self, r: &Records<'_, 'n, S>, imp: tc::ItemKey) -> bool {
        if let Some(&cached) = Map::get(&self.impl_no_default, &imp) {
            return cached;
        }
        let v = Self::compute_impl_has_no_default(r, imp);
        with alloc = self.alloc {
            self.impl_no_default.insert(imp, v);
        }
        v
    }

    fn impl_has_no_default<'n, S: NamesSource<'n>>(&self, r: &Records<'_, 'n, S>, imp: tc::ItemKey) -> bool {
        if let Some(&cached) = Map::get(&self.impl_no_default, &imp) {
            return cached;
        }
        Self::compute_impl_has_no_default(r, imp)
    }

    fn check_impl_clauses<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        imp: tc::ItemKey,
        self_ty: tc::PTy,
        subst: &[tc::PTy],
        norm_depth: u32,
        budget: &mut u32,
    ) -> Truth<'a> {
        // Ensure `adt_info` records the Rule 21 read digest (including `adt_facts.required(adt)`)
        // and recursively map every impl lifetime slot and type parameter's concrete `(base, npos)`
        // in the outer ADT before borrowing `r.store`.
        let mut self_slot_pos = Covariant::new(Vec::new(), self.alloc);
        let mut param_slot_base = Covariant::new(Vec::new(), self.alloc);
        let mut dup_param_obs = Covariant::new(Vec::new(), self.alloc);
        let mut mapped_self_ok = false;
        if self.strict_outlives {
            let head_info: Option<(Option<tc::ItemKey>, tc::PTy)> = r.store.impls.get(&imp).map(|head| {
                let stys = r.store.tys.view();
                let adt = if let Ok(tc::PNode::Adt(adt, _)) = stys.node(head.self_ty) { Some(adt) } else { None };
                (adt, head.self_ty)
            });
            if let Some((adt_opt, pat_self)) = head_info {
                if let Some(adt) = adt_opt {
                    let _ = self.adt_info(r, langs, adt);
                }
                if norm_depth == 2 {
                    let mut next_concrete = 0u32;
                    mapped_self_ok = self.map_self_col_slots(
                        r,
                        langs,
                        pat_self,
                        self_ty,
                        &mut self_slot_pos,
                        Some(&mut param_slot_base),
                        Some(&mut dup_param_obs),
                        &mut next_concrete,
                        0,
                        budget,
                    );
                }
            }
        }
        // Snapshot instantiated clauses from `r.store.preds` before recursively querying `r`.
        let mut clauses = Covariant::new(Vec::new(), self.alloc);
        {
            let Some(preds) = r.store.preds.get(&imp) else {
                return Truth::Unknown;
            };
            let stys = r.store.tys.view();
            let reader = r.store.regions.reader(r.store.work_alloc());
            let imp_cregs = if self.strict_outlives { reader.clauses(imp).ok() } else { None };
            // When checking a `Copy` impl under `strict_outlives`, map impl lifetime params to
            // concrete outer-ADT origin slots (preserving mappings even when sibling self args
            // are constrained/nested like `Token<'a, Vec<T>, U>`) and record bare type-parameter
            // positions for `adt_facts.required(adt)` and `CopyOutlives::Arg`.
            let mut adt_req: Option<(Option<crate::front2::adt_outlives::Requirements<'_>>, Covariant<'a, Vec<Option<u32>>>, Covariant<'a, Vec<Option<u32>>>, u32)> =
                None;
            if self.strict_outlives {
                if let Some(head) = r.store.impls.get(&imp) {
                    if let Ok(tc::PNode::Adt(adt, l)) = stys.node(head.self_ty) {
                        if let Ok(self_args) = stys.list(l) {
                            let mut param_of = Covariant::new(with alloc = self.alloc { Vec::with_capacity(self_args.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                            for &a in self_args {
                                let param = if let Ok(tc::PNode::Param(p)) = stys.node(a) { Some(p) } else { None };
                                with alloc = self.alloc { param_of.push(param) };
                            }
                            if let Some(adt_row) = r.store.adts.get(&adt) {
                                if let Ok(adt_lts_usize) = usize::try_from(adt_row.lifetimes) {
                                    if let Ok((self_col, _)) = reader.impl_header(imp) {
                                        let sc = self_col.as_slice();
                                        let mut lt_map = Covariant::new(Vec::new(), self.alloc);
                                        let mut lt_ok = true;
                                        if mapped_self_ok && self_slot_pos.len() == sc.len() {
                                            for (j, &reg) in sc.iter().enumerate() {
                                                if let Region::Param(imp_p) = reg {
                                                    let Ok(pi) = usize::try_from(imp_p) else {
                                                        lt_ok = false;
                                                        break;
                                                    };
                                                    if lt_map.len() <= pi {
                                                        with alloc = self.alloc {
                                                            lt_map.resize(pi + 1, None);
                                                        }
                                                    }
                                                    if let Some(slot) = lt_map.as_mut_slice().get_mut(pi) {
                                                        if slot.is_none() {
                                                            *slot = self_slot_pos.as_slice().get(j).copied();
                                                        }
                                                    }
                                                }
                                            }
                                        } else if let Some(self_prefix) = sc.get(..adt_lts_usize) {
                                            for (j, &reg) in self_prefix.iter().enumerate() {
                                                if let Region::Param(imp_p) = reg {
                                                    let Ok(pi) = usize::try_from(imp_p) else {
                                                        lt_ok = false;
                                                        break;
                                                    };
                                                    if lt_map.len() <= pi {
                                                        with alloc = self.alloc {
                                                            lt_map.resize(pi + 1, None);
                                                        }
                                                    }
                                                    if let Some(slot) = lt_map.as_mut_slice().get_mut(pi) {
                                                        if slot.is_none() {
                                                            *slot = u32::try_from(j).ok();
                                                        }
                                                    }
                                                }
                                            }
                                        } else {
                                            lt_ok = false;
                                        }
                                        if lt_ok {
                                            let req = self.adt_facts.and_then(|table| table.required(adt.0).ok());
                                            adt_req = Some((req, param_of, lt_map, adt_row.lifetimes));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // `eval_body_copy` calls `prove_trait(norm_depth = 0)` -> `select_impl(1)` ->
            // `check_impl_clauses(2)`. Only emit concrete `CopyOutlives` obligations at that
            // top-level `Copy` impl, where `param_of`/`lt_map` map directly to the ADT's own args.
            let can_emit_copy_ob = self.strict_outlives && norm_depth == 2;
            for (nth, c) in preds.clauses.iter().enumerate() {
                match *c {
                    tc::PClause::RegionOutlives { long, short } => {
                        if !self.strict_outlives || long == Region::Static || long == short {
                            continue;
                        }
                        if let Some((req_opt, _, lt_map, adt_lts)) = &adt_req {
                            let map_reg = |reg: Region| -> Option<Region> {
                                match reg {
                                    Region::Static => Some(Region::Static),
                                    Region::Param(p) => usize::try_from(p).ok().and_then(|pi| lt_map.as_slice().get(pi).copied().flatten()).map(Region::Param),
                                    Region::Late { .. } => None,
                                }
                            };
                            let in_adt_lts = |reg: Region| match reg {
                                Region::Static => true,
                                Region::Param(j) => j < *adt_lts,
                                Region::Late { .. } => false,
                            };
                            if let (Some(al), Some(as_)) = (map_reg(long), map_reg(short)) {
                                if al == Region::Static
                                    || al == as_
                                    || (in_adt_lts(al)
                                        && in_adt_lts(as_)
                                        && req_opt.is_some_and(|req| req.regions.contains(&(al, as_))))
                                {
                                    continue;
                                }
                                if can_emit_copy_ob {
                                    let to_idx = |reg: Region| match reg {
                                        Region::Static => Some(u32::MAX),
                                        Region::Param(j) => Some(j),
                                        Region::Late { .. } => None,
                                    };
                                    if let (Some(li), Some(si)) = (to_idx(al), to_idx(as_)) {
                                        with alloc = self.alloc {
                                            clauses.push(InstClause::RegionOutlives(blaze_typeck::borrow_air::CopyOutlives::Region { long: li, short: si }));
                                        }
                                        continue;
                                    }
                                }
                            }
                        }
                        with alloc = self.alloc {
                            clauses.push(if adt_req.is_some() { InstClause::OutlivesUnproven } else { InstClause::Unknown });
                        }
                    }
                    tc::PClause::TypeOutlives { ty, region } => {
                        if !self.strict_outlives {
                            continue;
                        }
                        let mut copy_ob: Option<blaze_typeck::borrow_air::CopyOutlives> = None;
                        let mut composite_ob: Option<(Covariant<'a, Vec<OutlivesSlot>>, u32)> = None;
                        if let Some((req_opt, param_of, lt_map, adt_lts)) = &adt_req {
                            let mapped_reg = match region {
                                Region::Static => Some(Region::Static),
                                Region::Param(p) => usize::try_from(p).ok().and_then(|pi| lt_map.as_slice().get(pi).copied().flatten()).map(Region::Param),
                                Region::Late { .. } => None,
                            };
                            let in_adt_lts = |reg: Region| match reg {
                                Region::Static => true,
                                Region::Param(j) => j < *adt_lts,
                                Region::Late { .. } => false,
                            };
                            if let Some(ar) = mapped_reg {
                                let r_idx = match ar {
                                    Region::Static => Some(u32::MAX),
                                    Region::Param(k) => Some(k),
                                    Region::Late { .. } => None,
                                };
                                let mut handled_bare = false;
                                if let Ok(tc::PNode::Param(p)) = stys.node(ty) {
                                    if let Some(j) = param_of.iter().position(|&q| q == Some(p)) {
                                        if let Ok(j32) = u32::try_from(j) {
                                            handled_bare = true;
                                            if in_adt_lts(ar)
                                                && req_opt.is_some_and(|req| {
                                                    param_of.iter().enumerate().any(|(ix, &q)| {
                                                        q == Some(p)
                                                            && u32::try_from(ix).ok().is_some_and(|ix32| req.params.contains(&(ix32, ar)))
                                                    })
                                                })
                                            {
                                                continue;
                                            }
                                            if can_emit_copy_ob {
                                                if let Some(ri) = r_idx {
                                                    copy_ob = Some(blaze_typeck::borrow_air::CopyOutlives::Arg { arg: j32, region: ri });
                                                }
                                            }
                                        }
                                    }
                                }
                                if !handled_bare && can_emit_copy_ob {
                                    if let Some(ri) = r_idx {
                                        if let Some(nth32) = u32::try_from(nth).ok() {
                                            if let Some(cv) = imp_cregs.and_then(|cls| cls.iter().find(|cv| cv.nth == nth32)) {
                                                let sl = cv.col.as_slice();
                                                let mut mapped_col = Covariant::new(with alloc = self.alloc { Vec::with_capacity(sl.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                                let mut all_mapped = true;
                                                for &reg in sl {
                                                    match reg {
                                                        Region::Static => with alloc = self.alloc { mapped_col.push(OutlivesSlot::Static) },
                                                        Region::Param(p) => {
                                                            if let Some(slot) =
                                                                usize::try_from(p).ok().and_then(|pi| lt_map.as_slice().get(pi).copied().flatten())
                                                            {
                                                                with alloc = self.alloc {
                                                                    mapped_col.push(OutlivesSlot::Slot(slot));
                                                                }
                                                            } else {
                                                                all_mapped = false;
                                                                break;
                                                            }
                                                        }
                                                        Region::Late { .. } => with alloc = self.alloc { mapped_col.push(OutlivesSlot::Late) },
                                                    }
                                                }
                                                if all_mapped {
                                                    composite_ob = Some((mapped_col, ri));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        match self.copy_from_table(stys, ty, Some(subst), 0, budget) {
                            Some(inst_ty) => {
                                if let Some((mapped_col, ri)) = composite_ob {
                                    with alloc = self.alloc {
                                        clauses.push(InstClause::TypeOutlivesComposite(ty, inst_ty, mapped_col, ri));
                                    }
                                } else {
                                    with alloc = self.alloc {
                                        clauses.push(InstClause::TypeOutlives(inst_ty, copy_ob));
                                    }
                                }
                            }
                            None => with alloc = self.alloc { clauses.push(if adt_req.is_some() { InstClause::OutlivesUnproven } else { InstClause::Unknown }) },
                        }
                    }
                    tc::PClause::Trait { trait_, args } => {
                        let Some(al) = tabled(&mut self.unread, "an impl's trait clause arguments", stys.list(args)) else {
                            with alloc = self.alloc {
                                clauses.push(InstClause::Unknown);
                            }
                            continue;
                        };
                        let mut inst_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                        let mut ok = true;
                        for &a in al {
                            match self.copy_from_table(stys, a, Some(subst), 0, budget) {
                                Some(t) => with alloc = self.alloc { inst_args.push(t) },
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        let mut mapped_regs: Option<Covariant<'a, Vec<Option<u32>>>> = None;
                        let req_regs = if self.strict_outlives {
                            u32::try_from(nth)
                                .ok()
                                .and_then(|nth32| imp_cregs.and_then(|cls| cls.iter().find(|cv| cv.nth == nth32)))
                                .and_then(|cv| {
                                    let sl = cv.col.as_slice();
                                    if sl.is_empty() || sl.iter().all(|reg| *reg == Region::Static) {
                                        let mut v = Covariant::new(with alloc = self.alloc { Vec::with_capacity(sl.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                        with alloc = self.alloc {
                                            v.extend_from_slice(sl);
                                        }
                                        Some(v)
                                    } else {
                                        if can_emit_copy_ob {
                                            if let Some((_, _, lt_map, _)) = &adt_req {
                                                let mut mv = Covariant::new(with alloc = self.alloc { Vec::with_capacity(sl.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                                let mut all_mapped = true;
                                                for &reg in sl {
                                                    match reg {
                                                        Region::Static => with alloc = self.alloc { mv.push(None) },
                                                        Region::Param(p) => {
                                                            if let Some(slot) = usize::try_from(p).ok().and_then(|pi| lt_map.as_slice().get(pi).copied().flatten()) {
                                                                with alloc = self.alloc {
                                                                    mv.push(Some(slot));
                                                                }
                                                            } else {
                                                                all_mapped = false;
                                                                break;
                                                            }
                                                        }
                                                        Region::Late { .. } => {
                                                            all_mapped = false;
                                                            break;
                                                        }
                                                    }
                                                }
                                                if all_mapped {
                                                    mapped_regs = Some(mv);
                                                }
                                            }
                                        }
                                        None
                                    }
                                })
                        } else {
                            Some(Covariant::new(Vec::new(), self.alloc))
                        };
                        if ok {
                            if let Some(mv) = mapped_regs {
                                let self_base = al
                                    .first()
                                    .and_then(|&a0| {
                                        let Ok(tc::PNode::Param(p)) = stys.node(a0) else { return None };
                                        usize::try_from(p)
                                            .ok()
                                            .and_then(|pi| param_slot_base.as_slice().get(pi).copied().flatten().map(|(b, _)| b))
                                    });
                                with alloc = self.alloc {
                                    clauses.push(InstClause::TraitMapped(trait_, inst_args, mv, self_base));
                                }
                            } else {
                                with alloc = self.alloc {
                                    clauses.push(InstClause::Trait(trait_, inst_args, req_regs));
                                }
                            }
                        } else {
                            with alloc = self.alloc {
                                clauses.push(InstClause::Unknown);
                            }
                        }
                    }
                    tc::PClause::Projection { trait_, name, args, term } => {
                        let Some(al) = tabled(&mut self.unread, "an impl's projection clause arguments", stys.list(args)) else {
                            with alloc = self.alloc {
                                clauses.push(InstClause::Unknown);
                            }
                            continue;
                        };
                        let mut inst_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(al.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                        let mut ok = true;
                        for &a in al {
                            match self.copy_from_table(stys, a, Some(subst), 0, budget) {
                                Some(t) => with alloc = self.alloc { inst_args.push(t) },
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        let mut proj_mapped: Option<Covariant<'a, Vec<Option<u32>>>> = None;
                        let proj_regs_ok = if self.strict_outlives {
                            u32::try_from(nth)
                                .ok()
                                .and_then(|nth32| imp_cregs.and_then(|cls| cls.iter().find(|cv| cv.nth == nth32)))
                                .is_some_and(|cv| {
                                    let sl = cv.col.as_slice();
                                    if sl.is_empty() {
                                        return true;
                                    }
                                    if sl.iter().all(|reg| *reg == Region::Static) {
                                        let mut mv = Covariant::new(with alloc = self.alloc { Vec::with_capacity(sl.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                        with alloc = self.alloc {
                                            mv.resize(sl.len(), None);
                                        }
                                        proj_mapped = Some(mv);
                                        return false;
                                    }
                                    if can_emit_copy_ob {
                                        if let Some((_, _, lt_map, _)) = &adt_req {
                                            let mut mv = Covariant::new(with alloc = self.alloc { Vec::with_capacity(sl.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                            let mut all_mapped = true;
                                            for &reg in sl {
                                                match reg {
                                                    Region::Static => with alloc = self.alloc { mv.push(None) },
                                                    Region::Param(p) => {
                                                        if let Some(slot) = usize::try_from(p).ok().and_then(|pi| lt_map.as_slice().get(pi).copied().flatten()) {
                                                            with alloc = self.alloc {
                                                                mv.push(Some(slot));
                                                            }
                                                        } else {
                                                            all_mapped = false;
                                                            break;
                                                        }
                                                    }
                                                    Region::Late { .. } => {
                                                        all_mapped = false;
                                                        break;
                                                    }
                                                }
                                            }
                                            if all_mapped {
                                                proj_mapped = Some(mv);
                                            }
                                        }
                                    }
                                    false
                                })
                        } else {
                            true
                        };
                        let inst_term = self.copy_from_table(stys, term, Some(subst), 0, budget);
                        let self_base = al.first().and_then(|&a0| {
                            let Ok(tc::PNode::Param(p)) = stys.node(a0) else { return None };
                            usize::try_from(p)
                                .ok()
                                .and_then(|pi| param_slot_base.as_slice().get(pi).copied().flatten().map(|(b, _)| b))
                        });
                        // If a top-level `Copy` impl writes a projection `T: Has<Out = U>` whose
                        // pattern column is empty (`sl.is_empty()`) yet `term` mentions a type
                        // parameter whose concrete substitution carries lifetime slots (e.g.
                        // `U = &'short u8`), route through `ProjMapped` so the impl's associated
                        // type region column is still checked against `U`'s concrete slots.
                        let term_has_param_slots = can_emit_copy_ob && proj_regs_ok && {
                            let mut stack = Covariant::new(Vec::new(), self.alloc);
                            with alloc = self.alloc {
                                stack.push(term);
                            }
                            let mut found = false;
                            let mut steps = 0u32;
                            while let Some(cur) = stack.pop() {
                                steps += 1;
                                if steps > MOST_DROP_NODES {
                                    found = true;
                                    break;
                                }
                                match stys.node(cur) {
                                    Ok(tc::PNode::Param(p)) => {
                                        if usize::try_from(p)
                                            .ok()
                                            .and_then(|pi| param_slot_base.as_slice().get(pi).copied().flatten())
                                            .is_some_and(|(_, n)| n > 0)
                                        {
                                            found = true;
                                            break;
                                        }
                                    }
                                    Ok(
                                        tc::PNode::Ref(_, i)
                                        | tc::PNode::Ptr(_, i)
                                        | tc::PNode::Slice(i)
                                        | tc::PNode::Array(i, _)
                                        | tc::PNode::Pat(i, _),
                                    ) => with alloc = self.alloc { stack.push(i) },
                                    Ok(
                                        tc::PNode::Tuple(l)
                                        | tc::PNode::Record(_, l)
                                        | tc::PNode::Union(l)
                                        | tc::PNode::Adt(_, l),
                                    ) => {
                                        if let Ok(es) = stys.list(l) {
                                            with alloc = self.alloc {
                                                stack.extend_from_slice(es);
                                            }
                                        }
                                    }
                                    Ok(tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..)
                                    | tc::PNode::Float(..) | tc::PNode::Str | tc::PNode::Never
                                    | tc::PNode::OutRef(..) | tc::PNode::FnDef(..)
                                    | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. }
                                    | tc::PNode::Future(..) | tc::PNode::Coroutine { .. }
                                    | tc::PNode::Alias { .. } | tc::PNode::Opaque(..)
                                    | tc::PNode::Infer | tc::PNode::Error
                                    | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..)
                                    | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..)
                                    | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..)
                                    | tc::PNode::Foreign(..)) | Err(_) => {}
                                }
                            }
                            found
                        };
                        match (ok, proj_regs_ok, proj_mapped, inst_term) {
                            (true, true, _, Some(t)) if term_has_param_slots => {
                                with alloc = self.alloc {
                                    clauses.push(InstClause::ProjMapped(
                                        trait_,
                                        name,
                                        inst_args,
                                        t,
                                        Covariant::new(Vec::new(), self.alloc),
                                        term,
                                        self_base,
                                    ));
                                }
                            }
                            (true, true, _, Some(t)) => with alloc = self.alloc { clauses.push(InstClause::Proj(trait_, name, inst_args, t)) },
                            (true, false, Some(mv), Some(t)) => {
                                with alloc = self.alloc {
                                    clauses.push(InstClause::ProjMapped(trait_, name, inst_args, t, mv, term, self_base));
                                }
                            }
                            (true, false, None, Some(_)) => with alloc = self.alloc { clauses.push(InstClause::OutlivesUnproven) },
                            (false, _, _, _) | (true, _, _, None) => with alloc = self.alloc { clauses.push(InstClause::Unknown) },
                        }
                    }
                    tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. } => {
                        with alloc = self.alloc {
                            clauses.push(InstClause::Unknown);
                        }
                    }
                }
            }
        }
        let mut any_unknown = false;
        let mut any_outlives_unproven = false;
        let mut extra_outlives = Covariant::new(Vec::new(), self.alloc);
        for &ob in dup_param_obs.iter() {
            if !extra_outlives.contains(&ob) {
                with alloc = self.alloc {
                    extra_outlives.push(ob);
                }
            }
        }
        for cl in clauses.iter() {
            match cl {
                InstClause::Unknown => any_unknown = true,
                InstClause::OutlivesUnproven => any_outlives_unproven = true,
                InstClause::RegionOutlives(ob) => {
                    if !extra_outlives.contains(ob) {
                        with alloc = self.alloc {
                            extra_outlives.push(*ob);
                        }
                    }
                }
                InstClause::TypeOutlives(inst_ty, copy_ob) => {
                    if !self.is_trivially_static(r, langs, *inst_ty, 0, budget) {
                        if let Some(ob) = *copy_ob {
                            if !extra_outlives.contains(&ob) {
                                with alloc = self.alloc {
                                    extra_outlives.push(ob);
                                }
                            }
                        } else if self.adt_facts.is_some() {
                            any_outlives_unproven = true;
                        } else {
                            any_unknown = true;
                        }
                    }
                }
                InstClause::TypeOutlivesComposite(pat_ty, inst_ty, mapped_col, region) => {
                    if !self.is_trivially_static(r, langs, *inst_ty, 0, budget) {
                        let mut comp_obs = Covariant::new(Vec::new(), self.alloc);
                        let mut pat_cursor = 0usize;
                        let mut stack = Covariant::new(Vec::new(), self.alloc);
                        with alloc = self.alloc {
                            stack.push((*pat_ty, *inst_ty, 0, false));
                        }
                        let mut comp_ok = true;
                        let mut steps = 0u32;
                        while let Some((pcur, icur, depth, in_fn_ptr)) = stack.pop() {
                            steps += 1;
                            if depth > MOST_INST_NORM_DEPTH || steps > MOST_DROP_NODES || *budget == 0 {
                                comp_ok = false;
                                break;
                            }
                            *budget -= 1;
                            let Ok(pnode) = r.store.tys.view().node(pcur) else {
                                comp_ok = false;
                                break;
                            };
                            let Ok(inode) = self.tys.view().node(icur) else {
                                comp_ok = false;
                                break;
                            };
                            match (pnode, inode) {
                                (tc::PNode::Param(p), _) => {
                                    let Some((base, npos)) =
                                        usize::try_from(p).ok().and_then(|pi| param_slot_base.as_slice().get(pi).copied().flatten())
                                    else {
                                        comp_ok = false;
                                        break;
                                    };
                                    if !self.collect_nested_outlives(
                                        r,
                                        langs,
                                        icur,
                                        base,
                                        npos,
                                        *region,
                                        in_fn_ptr,
                                        depth,
                                        &mut comp_obs,
                                        budget,
                                    ) {
                                        comp_ok = false;
                                        break;
                                    }
                                }
                                (
                                    tc::PNode::Bool
                                    | tc::PNode::Char
                                    | tc::PNode::Int(_)
                                    | tc::PNode::Uint(_)
                                    | tc::PNode::Float(_)
                                    | tc::PNode::Str
                                    | tc::PNode::Never
                                    | tc::PNode::ConstValue { .. }
                                    | tc::PNode::ConstParam(_)
                                    | tc::PNode::Foreign(_),
                                    _,
                                ) => {}
                                (tc::PNode::Ref(_, pi), tc::PNode::Ref(_, ci)) => {
                                    let Some(&slot) = mapped_col.as_slice().get(pat_cursor) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    pat_cursor += 1;
                                    match slot {
                                        OutlivesSlot::Static => {}
                                        OutlivesSlot::Late if in_fn_ptr => {}
                                        OutlivesSlot::Late => {
                                            comp_ok = false;
                                            break;
                                        }
                                        OutlivesSlot::Slot(s) => {
                                            if s != *region {
                                                let ob = if in_fn_ptr {
                                                    blaze_typeck::borrow_air::CopyOutlives::FnPtrRegion { long: s, short: *region }
                                                } else {
                                                    blaze_typeck::borrow_air::CopyOutlives::Region { long: s, short: *region }
                                                };
                                                if !comp_obs.contains(&ob) {
                                                    with alloc = self.alloc {
                                                        comp_obs.push(ob);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    with alloc = self.alloc {
                                        stack.push((pi, ci, depth + 1, in_fn_ptr));
                                    }
                                }
                                (tc::PNode::Ptr(_, pi), tc::PNode::Ptr(_, ci))
                                | (tc::PNode::Slice(pi), tc::PNode::Slice(ci))
                                | (tc::PNode::Array(pi, _), tc::PNode::Array(ci, _))
                                | (tc::PNode::Pat(pi, _), tc::PNode::Pat(ci, _)) => {
                                    with alloc = self.alloc {
                                        stack.push((pi, ci, depth + 1, in_fn_ptr));
                                    }
                                }
                                (tc::PNode::Tuple(pl), tc::PNode::Tuple(cl))
                                | (tc::PNode::Record(_, pl), tc::PNode::Record(_, cl))
                                | (tc::PNode::Union(pl), tc::PNode::Union(cl)) => {
                                    let Ok(ps) = r.store.tys.view().list(pl) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    let mut pat_elems = Covariant::new(with alloc = self.alloc { Vec::with_capacity(ps.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                    with alloc = self.alloc {
                                        pat_elems.extend_from_slice(ps);
                                    }
                                    let Some(inst_elems) = self.copy_own_list(cl) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    if pat_elems.len() != inst_elems.len() {
                                        comp_ok = false;
                                        break;
                                    }
                                    for (&pe, &ie) in pat_elems.iter().zip(inst_elems.iter()).rev() {
                                        with alloc = self.alloc {
                                            stack.push((pe, ie, depth + 1, in_fn_ptr));
                                        }
                                    }
                                }
                                (tc::PNode::FnPtr(pl, _), tc::PNode::FnPtr(cl, _)) => {
                                    let Ok(ps) = r.store.tys.view().list(pl) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    let mut pat_elems = Covariant::new(with alloc = self.alloc { Vec::with_capacity(ps.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                    with alloc = self.alloc {
                                        pat_elems.extend_from_slice(ps);
                                    }
                                    let Some(inst_elems) = self.copy_own_list(cl) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    if pat_elems.len() != inst_elems.len() {
                                        comp_ok = false;
                                        break;
                                    }
                                    for (&pe, &ie) in pat_elems.iter().zip(inst_elems.iter()).rev() {
                                        with alloc = self.alloc {
                                            stack.push((pe, ie, depth + 1, true));
                                        }
                                    }
                                }
                                (tc::PNode::Adt(padt, pl), tc::PNode::Adt(cadt, cl)) if padt == cadt => {
                                    let info = self.adt_info(r, langs, padt);
                                    if !info.made {
                                        comp_ok = false;
                                        break;
                                    }
                                    let Some(lts) = r.store.adts.get(&padt).map(|row| row.lifetimes) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    for _ in 0..lts {
                                        let Some(&slot) = mapped_col.as_slice().get(pat_cursor) else {
                                            comp_ok = false;
                                            break;
                                        };
                                        pat_cursor += 1;
                                        match slot {
                                            OutlivesSlot::Static => {}
                                            OutlivesSlot::Late if in_fn_ptr => {}
                                            OutlivesSlot::Late => {
                                                comp_ok = false;
                                                break;
                                            }
                                            OutlivesSlot::Slot(s) => {
                                                if s != *region {
                                                    let ob = if in_fn_ptr {
                                                        blaze_typeck::borrow_air::CopyOutlives::FnPtrRegion { long: s, short: *region }
                                                    } else {
                                                        blaze_typeck::borrow_air::CopyOutlives::Region { long: s, short: *region }
                                                    };
                                                    if !comp_obs.contains(&ob) {
                                                        with alloc = self.alloc {
                                                            comp_obs.push(ob);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    if !comp_ok {
                                        break;
                                    }
                                    let Ok(ps) = r.store.tys.view().list(pl) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    let mut pat_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(ps.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                    with alloc = self.alloc {
                                        pat_args.extend_from_slice(ps);
                                    }
                                    let Some(inst_args) = self.copy_own_list(cl) else {
                                        comp_ok = false;
                                        break;
                                    };
                                    if pat_args.len() != inst_args.len() {
                                        comp_ok = false;
                                        break;
                                    }
                                    for (&pa, &ia) in pat_args.iter().zip(inst_args.iter()).rev() {
                                        with alloc = self.alloc {
                                            stack.push((pa, ia, depth + 1, in_fn_ptr));
                                        }
                                    }
                                }
                                (tc::PNode::Tuple(..) | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::Ref(..)
                                | tc::PNode::OutRef(..) | tc::PNode::Ptr(..) | tc::PNode::Array(..)
                                | tc::PNode::Slice(..) | tc::PNode::Pat(..) | tc::PNode::Adt(..)
                                | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..)
                                | tc::PNode::Closure { .. } | tc::PNode::Future(..)
                                | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. }
                                | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error
                                | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..)
                                | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..), _) => {
                                    comp_ok = false;
                                    break;
                                }
                            }
                        }
                        if comp_ok && pat_cursor == mapped_col.len() {
                            for &ob in comp_obs.iter() {
                                if !extra_outlives.contains(&ob) {
                                    with alloc = self.alloc {
                                        extra_outlives.push(ob);
                                    }
                                }
                            }
                        } else if self.adt_facts.is_some() {
                            any_outlives_unproven = true;
                        } else {
                            any_unknown = true;
                        }
                    }
                }
                InstClause::Trait(ct, cargs, req_regs) => {
                    match self.prove_trait(r, langs, *ct, cargs, req_regs.as_ref().map(|values| values.as_slice()), norm_depth, budget) {
                        Truth::True => {}
                        Truth::TrueIfOutlives(_) => any_outlives_unproven = true,
                        Truth::False => return Truth::False,
                        Truth::OutlivesUnproven => any_outlives_unproven = true,
                        Truth::Unknown => any_unknown = true,
                    }
                }
                InstClause::TraitMapped(ct, cargs, mapped, self_slot_base) => {
                    let mut norm_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(cargs.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                    let mut norm_ok = true;
                    for &a in cargs.iter() {
                        match self.normalize_deep(r, langs, a, norm_depth + 1, budget) {
                            Some(na) => with alloc = self.alloc { norm_args.push(na) },
                            None => {
                                norm_ok = false;
                                break;
                            }
                        }
                    }
                    if !norm_ok {
                        any_unknown = true;
                        continue;
                    }
                    // Match `owner_traits` for `(ct, norm_args)` and translate each mapped ADT
                    // lifetime slot into a `CopyOutlives::SlotEqOwner` obligation to be verified
                    // against the concrete place's origins in `blaze-borrow`.
                    let mut matched_obs: Option<Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>> = None;
                    let mut ambiguous = false;
                    for (ot, oargs, oregs) in self.owner_traits.iter() {
                        let Some(or) = oregs.as_ref().map(|values| values.as_slice()) else { continue };
                        if *ot != *ct || oargs.as_slice() != norm_args.as_slice() || or.len() != mapped.len() {
                            continue;
                        }
                        let mut obs = Covariant::new(Vec::new(), self.alloc);
                        let mut row_ok = true;
                        for (&m_slot, &owner_r) in mapped.iter().zip(or.iter()) {
                            match (m_slot, owner_r) {
                                (None, Region::Static) => {}
                                (Some(slot), Region::Static) => {
                                    let ob = blaze_typeck::borrow_air::CopyOutlives::SlotEqOwner { slot, owner_region: u32::MAX };
                                    if !obs.contains(&ob) {
                                        with alloc = self.alloc {
                                            obs.push(ob);
                                        }
                                    }
                                }
                                (Some(slot), Region::Param(k)) => {
                                    let ob = blaze_typeck::borrow_air::CopyOutlives::SlotEqOwner { slot, owner_region: k };
                                    if !obs.contains(&ob) {
                                        with alloc = self.alloc {
                                            obs.push(ob);
                                        }
                                    }
                                }
                                (None, Region::Param(_)) | (_, Region::Late { .. }) => {
                                    row_ok = false;
                                    break;
                                }
                            }
                        }
                        if row_ok {
                            match &matched_obs {
                                None => matched_obs = Some(obs),
                                Some(prev) if prev.as_slice() == obs.as_slice() => {}
                                Some(_) => {
                                    ambiguous = true;
                                    break;
                                }
                            }
                        }
                    }
                    if let Some(obs) = matched_obs.filter(|_| !ambiguous) {
                        for &ob in obs.iter() {
                            if !extra_outlives.contains(&ob) {
                                with alloc = self.alloc {
                                    extra_outlives.push(ob);
                                }
                            }
                        }
                    } else if ambiguous {
                        any_unknown = true;
                    } else {
                        // Also consult concrete trait impls when no owner clause matched (e.g.
                        // `impl<'a> Marker<'a> for Concrete` or `impl<'x> Marker<'x> for Inner<'x>`).
                        let req = ReqRegs::Mapped { mapped, self_slot_base: *self_slot_base };
                        match self.select_impl(r, langs, *ct, &norm_args, req, norm_depth + 1, budget) {
                            ImplMatch::Selected { .. } => {}
                            ImplMatch::SelectedIfOutlives { outlives, .. } => {
                                for &ob in outlives.iter() {
                                    if !extra_outlives.contains(&ob) {
                                        with alloc = self.alloc {
                                            extra_outlives.push(ob);
                                        }
                                    }
                                }
                            }
                            ImplMatch::None => return Truth::False,
                            ImplMatch::OutlivesUnproven => any_outlives_unproven = true,
                            ImplMatch::Unknown => any_unknown = true,
                        }
                    }
                }
                InstClause::ProjMapped(pt, pn, pargs, pterm, mapped, pat_term, self_slot_base) => {
                    let mut norm_args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(pargs.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                    let mut norm_ok = true;
                    for &a in pargs.iter() {
                        match self.normalize_deep(r, langs, a, norm_depth + 1, budget) {
                            Some(na) => with alloc = self.alloc { norm_args.push(na) },
                            None => {
                                norm_ok = false;
                                break;
                            }
                        }
                    }
                    let Some(norm_term) = self.normalize_deep(r, langs, *pterm, norm_depth + 1, budget) else {
                        any_unknown = true;
                        continue;
                    };
                    if !norm_ok {
                        any_unknown = true;
                        continue;
                    }
                    // Split `mapped` into `(trait_mapped, pat_term_mapped)` and expand
                    // `pat_term_mapped` against the substituted term `*pterm` (filling any
                    // `Param(p)`'s concrete slots from `param_slot_base[p]`).
                    let split_opt = self
                        .store_ty_slots(r, langs, *pat_term, 0, budget)
                        .and_then(|ts| mapped.len().checked_sub(ts));
                    let mut inst_term_mapped_opt: Option<Covariant<'a, Vec<Option<u32>>>> = None;
                    let mut full_mapped_opt: Option<Covariant<'a, Vec<Option<u32>>>> = None;
                    if let Some(split) = split_opt {
                        if *pterm == norm_term {
                            let (trait_mapped, pat_term_mapped) = mapped.split_at(split);
                            let mut inst_tm = Covariant::new(Vec::new(), self.alloc);
                            let mut cursor = 0usize;
                            if self.build_inst_term_mapped(
                                r,
                                langs,
                                *pat_term,
                                *pterm,
                                pat_term_mapped,
                                &mut cursor,
                                &param_slot_base,
                                &mut inst_tm,
                                0,
                                budget,
                            ) && cursor == pat_term_mapped.len()
                            {
                                let mut full: Covariant<'a, Vec<Option<u32>>> =
                                    Covariant::new(with alloc = self.alloc { Vec::with_capacity(trait_mapped.len().saturating_add(inst_tm.len()).min(MAX_INITIAL_ROWS)) }, self.alloc);
                                with alloc = self.alloc {
                                    full.extend_from_slice(trait_mapped);
                                }
                                with alloc = self.alloc {
                                    full.extend_from_slice(&inst_tm);
                                }
                                inst_term_mapped_opt = Some(inst_tm);
                                full_mapped_opt = Some(full);
                            }
                        }
                    }
                    let owner_mapped: &[Option<u32>] = full_mapped_opt.as_ref().map(|values| values.as_slice()).unwrap_or(mapped);
                    let mut matched_obs: Option<Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>> = None;
                    let mut ambiguous = false;
                    let mut saw_owner_unknown = false;
                    for op_ix in 0..self.owner_projs.len() {
                        let Some((opt, opn, opargs, opterm, oregs)) = self.owner_projs.as_slice().get(op_ix) else { break };
                        let Some(or) = oregs.as_ref().map(|values| values.as_slice()) else { continue };
                        if *opt != *pt || *opn != *pn || opargs.as_slice() != norm_args.as_slice() || or.len() != owner_mapped.len() {
                            continue;
                        }
                        let opterm = *opterm;
                        let mut obs = Covariant::new(Vec::new(), self.alloc);
                        let mut row_ok = true;
                        for (&m_slot, &owner_r) in owner_mapped.iter().zip(or.iter()) {
                            match (m_slot, owner_r) {
                                (None, Region::Static) => {}
                                (Some(slot), Region::Static) => {
                                    let ob = blaze_typeck::borrow_air::CopyOutlives::SlotEqOwner { slot, owner_region: u32::MAX };
                                    if !obs.contains(&ob) {
                                        with alloc = self.alloc {
                                            obs.push(ob);
                                        }
                                    }
                                }
                                (Some(slot), Region::Param(k)) => {
                                    let ob = blaze_typeck::borrow_air::CopyOutlives::SlotEqOwner { slot, owner_region: k };
                                    if !obs.contains(&ob) {
                                        with alloc = self.alloc {
                                            obs.push(ob);
                                        }
                                    }
                                }
                                (None, Region::Param(_)) | (_, Region::Late { .. }) => {
                                    row_ok = false;
                                    break;
                                }
                            }
                        }
                        if !row_ok {
                            continue;
                        }
                        let Some(norm_opterm) = self.normalize_deep(r, langs, opterm, norm_depth + 1, budget) else {
                            saw_owner_unknown = true;
                            continue;
                        };
                        if norm_opterm != norm_term {
                            continue;
                        }
                        match &matched_obs {
                            None => matched_obs = Some(obs),
                            Some(prev) if prev.as_slice() == obs.as_slice() => {}
                            Some(_) => {
                                ambiguous = true;
                                break;
                            }
                        }
                    }
                    if let Some(obs) = matched_obs.filter(|_| !ambiguous) {
                        for &ob in obs.iter() {
                            if !extra_outlives.contains(&ob) {
                                with alloc = self.alloc {
                                    extra_outlives.push(ob);
                                }
                            }
                        }
                    } else if ambiguous || saw_owner_unknown {
                        any_unknown = true;
                    } else {
                        // Consult concrete impls when no owner projection matched (e.g.
                        // `impl<'a> Has<'a> for Concrete { type Out = u8; }` or `type Out = &'a u8;`).
                        let Some(split) = split_opt else {
                            any_outlives_unproven = true;
                            continue;
                        };
                        let (trait_mapped, pat_term_mapped) = mapped.split_at(split);
                        let term_mapped: &[Option<u32>] = inst_term_mapped_opt.as_ref().map(|values| values.as_slice()).unwrap_or(pat_term_mapped);
                        let req = ReqRegs::Mapped { mapped: trait_mapped, self_slot_base: *self_slot_base };
                        match self.select_impl(r, langs, *pt, &norm_args, req, norm_depth + 1, budget) {
                            sel @ (ImplMatch::Selected { .. } | ImplMatch::SelectedIfOutlives { .. }) => {
                                let (imp, subst, trait_arg_count, outlives, imp_lt_map) = match sel {
                                    ImplMatch::Selected { imp, subst, trait_arg_count, imp_lt_map } => {
                                        (imp, subst, trait_arg_count, None, imp_lt_map)
                                    }
                                    ImplMatch::SelectedIfOutlives { imp, subst, trait_arg_count, outlives, imp_lt_map } => {
                                        (imp, subst, trait_arg_count, Some(outlives), imp_lt_map)
                                    }
                                    ImplMatch::None | ImplMatch::Unknown | ImplMatch::OutlivesUnproven => continue,
                                };
                                let assoc_ty = r.store.impls.get(&imp).and_then(|head| {
                                    head.assoc.iter().find(|&&(n, _)| n == *pn).map(|&(_, t)| t)
                                });
                                let Some(aty) = assoc_ty else {
                                    any_unknown = true;
                                    continue;
                                };
                                let mut full_subst: Covariant<'a, Vec<tc::PTy>> =
                                    Covariant::new(with alloc = self.alloc { Vec::with_capacity(subst.len().saturating_add(norm_args.len()).min(MAX_INITIAL_ROWS)) }, self.alloc);
                                with alloc = self.alloc {
                                    full_subst.extend_from_slice(&subst);
                                }
                                if let Some(gat_args) = norm_args.as_slice().get(1 + trait_arg_count..) {
                                    with alloc = self.alloc {
                                        full_subst.extend_from_slice(gat_args);
                                    }
                                }
                                let stys = r.store.tys.view();
                                let norm_assoc = self
                                    .copy_from_table(stys, aty, Some(&full_subst), 0, budget)
                                    .and_then(|inst| self.normalize_deep(r, langs, inst, norm_depth + 1, budget));
                                let Some(na) = norm_assoc else {
                                    any_unknown = true;
                                    continue;
                                };
                                if na != norm_term {
                                    if self.is_concrete_normalized(na) && self.is_concrete_normalized(norm_term) {
                                        return Truth::False;
                                    }
                                    any_unknown = true;
                                    continue;
                                }
                                // Equate the impl's associated-type region column (substituted
                                // through `imp_lt_map`) against `term_mapped` (which includes
                                // concrete slots of substituted `Param`s when `inst_term_mapped_opt`
                                // succeeded).
                                let mut assoc_regs: Option<Covariant<'a, Vec<Region>>> = None;
                                if let Ok(acol) = r.store.regions.reader(r.store.work_alloc()).impl_assoc(imp, *pn) {
                                    let asl = acol.as_slice();
                                    let mut v = Covariant::new(with alloc = self.alloc { Vec::with_capacity(asl.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
                                    with alloc = self.alloc {
                                        v.extend_from_slice(asl);
                                    }
                                    assoc_regs = Some(v);
                                }
                                let assoc_npos = self.concrete_npos(r, langs, na, 0, budget);
                                if let Some(asl) = assoc_regs.filter(|asl| {
                                    (inst_term_mapped_opt.is_some() || asl.is_empty())
                                        && asl.len() == term_mapped.len()
                                        && assoc_npos == u32::try_from(asl.len()).ok()
                                }) {
                                    let mut assoc_obs = Covariant::new(Vec::new(), self.alloc);
                                    let mut assoc_ok = true;
                                    for (&ar, &want_slot) in asl.iter().zip(term_mapped.iter()) {
                                        match ar {
                                            Region::Static => with alloc = self.alloc { push_slot_eq(&mut assoc_obs, None, want_slot) },
                                            Region::Param(p) => {
                                                if let Some(mapped_slot) =
                                                    usize::try_from(p).ok().and_then(|pi| imp_lt_map.as_slice().get(pi).copied().flatten())
                                                {
                                                    with alloc = self.alloc { push_slot_eq(&mut assoc_obs, mapped_slot, want_slot) };
                                                } else {
                                                    assoc_ok = false;
                                                    break;
                                                }
                                            }
                                            Region::Late { .. } => {
                                                assoc_ok = false;
                                                break;
                                            }
                                        }
                                    }
                                    if assoc_ok {
                                        if let Some(obs) = outlives {
                                            for &ob in obs.iter() {
                                                if !extra_outlives.contains(&ob) {
                                                    with alloc = self.alloc {
                                                        extra_outlives.push(ob);
                                                    }
                                                }
                                            }
                                        }
                                        for &ob in assoc_obs.iter() {
                                            if !extra_outlives.contains(&ob) {
                                                with alloc = self.alloc {
                                                    extra_outlives.push(ob);
                                                }
                                            }
                                        }
                                    } else {
                                        any_outlives_unproven = true;
                                    }
                                } else {
                                    any_outlives_unproven = true;
                                }
                            }
                            ImplMatch::None => return Truth::False,
                            ImplMatch::OutlivesUnproven => any_outlives_unproven = true,
                            ImplMatch::Unknown => any_unknown = true,
                        }
                    }
                }
                InstClause::Proj(pt, pn, pargs, pterm) => {
                    let Some(list) = tabled(&mut self.unread, "an impl clause's projection arguments", self.tys.intern_list(pargs)) else {
                        any_unknown = true;
                        continue;
                    };
                    let Some(alias_ty) = tabled(
                        &mut self.unread,
                        "an impl clause's projection",
                        self.tys.intern(tc::PNode::Alias { trait_: *pt, name: *pn, args: list }),
                    ) else {
                        any_unknown = true;
                        continue;
                    };
                    let lhs = self.normalize_alias(r, langs, alias_ty, norm_depth, budget);
                    let rhs = self.normalize_deep(r, langs, *pterm, norm_depth, budget);
                    match (lhs, rhs) {
                        (Some(l), Some(rt)) if l == rt => {}
                        (Some(l), Some(rt))
                            if self.is_concrete_normalized(l) && self.is_concrete_normalized(rt) =>
                        {
                            return Truth::False;
                        }
                        (None, _) | (Some(_), None) | (Some(_), Some(_)) => any_unknown = true,
                    }
                }
            }
        }
        if any_outlives_unproven {
            Truth::OutlivesUnproven
        } else if any_unknown {
            Truth::Unknown
        } else if !extra_outlives.is_empty() {
            Truth::TrueIfOutlives(extra_outlives)
        } else {
            Truth::True
        }
    }

    /// Emits exact `CopyOutlives::Region` / `CopyOutlives::FnPtrRegion` (for concrete lifetime
    /// slots `base..base + npos`) and `CopyOutlives::Param` (for enclosing owner type parameters)
    /// obligations proving `ty: region` for a nested impl type parameter discovered by
    /// `map_self_col_slots`. Bounded by recursion `depth <= MOST_INST_NORM_DEPTH` and total
    /// visited nodes `<= MOST_DROP_NODES` (so wide shallow tuples succeed cleanly). Returns
    /// `false` on unsupported nodes (`Alias`, `Opaque`, `Dynamic`, etc.) or slot-count mismatch
    /// so callers stay conservatively `OutlivesUnproven`.
    fn collect_nested_outlives<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        ty: tc::PTy,
        base: u32,
        npos: u32,
        region: u32,
        start_in_fn_ptr: bool,
        start_depth: u32,
        out: &mut Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>,
        budget: &mut u32,
    ) -> bool {
        let mut cur_slot = base;
        let mut stack = Covariant::new(Vec::new(), self.alloc);
        with alloc = self.alloc {
            stack.push((ty, start_depth, start_in_fn_ptr));
        }
        let mut steps = 0u32;
        while let Some((cur, depth, in_fn_ptr)) = stack.pop() {
            steps += 1;
            if depth > MOST_INST_NORM_DEPTH || steps > MOST_DROP_NODES || *budget == 0 {
                return false;
            }
            *budget -= 1;
            let Ok(node) = self.tys.view().node(cur) else {
                return false;
            };
            match node {
                tc::PNode::Bool
                | tc::PNode::Char
                | tc::PNode::Int(_)
                | tc::PNode::Uint(_)
                | tc::PNode::Float(_)
                | tc::PNode::Str
                | tc::PNode::Never
                | tc::PNode::ConstValue { .. }
                | tc::PNode::ConstParam(_)
                | tc::PNode::Foreign(_) => {}
                tc::PNode::Param(owner_u) => {
                    let ob = blaze_typeck::borrow_air::CopyOutlives::Param { param: owner_u, region };
                    if !out.contains(&ob) {
                        with alloc = self.alloc {
                            out.push(ob);
                        }
                    }
                }
                tc::PNode::Ref(_, inner) => {
                    if cur_slot != region {
                        let ob = if in_fn_ptr {
                            blaze_typeck::borrow_air::CopyOutlives::FnPtrRegion { long: cur_slot, short: region }
                        } else {
                            blaze_typeck::borrow_air::CopyOutlives::Region { long: cur_slot, short: region }
                        };
                        if !out.contains(&ob) {
                            with alloc = self.alloc {
                                out.push(ob);
                            }
                        }
                    }
                    let Some(next) = cur_slot.checked_add(1) else { return false };
                    cur_slot = next;
                    with alloc = self.alloc {
                        stack.push((inner, depth + 1, in_fn_ptr));
                    }
                }
                tc::PNode::Ptr(_, inner) | tc::PNode::Slice(inner) | tc::PNode::Array(inner, _) | tc::PNode::Pat(inner, _) => {
                    with alloc = self.alloc {
                        stack.push((inner, depth + 1, in_fn_ptr));
                    }
                }
                tc::PNode::Tuple(l) | tc::PNode::Record(_, l) | tc::PNode::Union(l) => {
                    let Some(elems) = self.copy_own_list(l) else { return false };
                    for &el in elems.iter().rev() {
                        with alloc = self.alloc {
                            stack.push((el, depth + 1, in_fn_ptr));
                        }
                    }
                }
                tc::PNode::FnPtr(l, _) => {
                    let Some(elems) = self.copy_own_list(l) else { return false };
                    for &el in elems.iter().rev() {
                        with alloc = self.alloc {
                            stack.push((el, depth + 1, true));
                        }
                    }
                }
                tc::PNode::Adt(adt, l) => {
                    let info = self.adt_info(r, langs, adt);
                    if !info.made {
                        return false;
                    }
                    let Some(lts) = r.store.adts.get(&adt).map(|row| row.lifetimes) else {
                        return false;
                    };
                    for _ in 0..lts {
                        if cur_slot != region {
                            let ob = if in_fn_ptr {
                                blaze_typeck::borrow_air::CopyOutlives::FnPtrRegion { long: cur_slot, short: region }
                            } else {
                                blaze_typeck::borrow_air::CopyOutlives::Region { long: cur_slot, short: region }
                            };
                            if !out.contains(&ob) {
                                with alloc = self.alloc {
                                    out.push(ob);
                                }
                            }
                        }
                        let Some(next) = cur_slot.checked_add(1) else { return false };
                        cur_slot = next;
                    }
                    let Some(args) = self.copy_own_list(l) else { return false };
                    for &a in args.iter().rev() {
                        with alloc = self.alloc {
                            stack.push((a, depth + 1, in_fn_ptr));
                        }
                    }
                }
                tc::PNode::OutRef(..) | tc::PNode::FnDef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
                | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
                | tc::PNode::Error | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
                | tc::PNode::ExAuto(..) => return false,
            }
        }
        base.checked_add(npos) == Some(cur_slot)
    }

    /// Whether `ty` in `self.tys` is provably `'static` (contains no references, no lifetime-bearing
    /// ADTs, and no generic/alias/opaque/dyn/closure nodes), so `ty: 'r` holds for every region `'r`.
    fn is_trivially_static<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        ty: tc::PTy,
        depth: u32,
        budget: &mut u32,
    ) -> bool {
        if depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return false;
        }
        *budget -= 1;
        let Ok(node) = self.tys.view().node(ty) else {
            return false;
        };
        match node {
            tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Str
            | tc::PNode::Never
            | tc::PNode::ConstValue { .. }
            | tc::PNode::ConstParam(_)
            | tc::PNode::Foreign(_) => true,
            tc::PNode::Ptr(_, inner) | tc::PNode::Slice(inner) | tc::PNode::Array(inner, _) | tc::PNode::Pat(inner, _) => {
                self.is_trivially_static(r, langs, inner, depth + 1, budget)
            }
            tc::PNode::Tuple(l) | tc::PNode::Record(_, l) | tc::PNode::Union(l) => {
                let Some(elems) = self.copy_own_list(l) else { return false };
                elems.iter().all(|&el| self.is_trivially_static(r, langs, el, depth + 1, budget))
            }
            tc::PNode::Adt(adt, args_list) => {
                let info = self.adt_info(r, langs, adt);
                if !info.made {
                    return false;
                }
                let lts = BodyHeadFacts::new(&*r.store, r.names).adt(adt).map(|row| row.lifetimes);
                if lts != Some(0) {
                    return false;
                }
                let Some(args) = self.copy_own_list(args_list) else { return false };
                args.iter().all(|&a| self.is_trivially_static(r, langs, a, depth + 1, budget))
            }
            tc::PNode::Ref(..) | tc::PNode::OutRef(..) | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. }
            | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Param(..) | tc::PNode::Alias { .. }
            | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error | tc::PNode::Dynamic(..)
            | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) => false,
        }
    }

    /// Whether `ty` is a type no further normalization or inference changes; a node not read
    /// is the body's refusal (`self.unread`) and answers no (before, `Err(_)` answered no
    /// silently).
    fn is_concrete_normalized(&mut self, ty: tc::PTy) -> bool {
        tabled(&mut self.unread, "a normalized type the drop evaluator compares", self.tys.view().node(ty)).is_some_and(|node| {
            !matches!(node, tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error)
        })
    }

    fn prove_trait<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        langs: super::BorrowLangs,
        trait_: tc::ItemKey,
        raw_args: &[tc::PTy],
        req_regs: Option<&[Region]>,
        norm_depth: u32,
        budget: &mut u32,
    ) -> Truth<'a> {
        if norm_depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return Truth::Unknown;
        }
        let [sized, meta_sized, pointee_sized, destruct] = langs.relates_nothing;
        let sized = sized.or_else(|| r.store.sized.map(checker_of));
        if Some(trait_) == pointee_sized || Some(trait_) == destruct {
            return Truth::True;
        }
        let mut args = Covariant::new(with alloc = self.alloc { Vec::with_capacity(raw_args.len().min(MAX_INITIAL_ROWS)) }, self.alloc);
        for &a in raw_args {
            match self.normalize_deep(r, langs, a, norm_depth + 1, budget) {
                Some(na) => with alloc = self.alloc { args.push(na) },
                None => return Truth::Unknown,
            }
        }
        let Some(&self_ty) = args.first() else { return Truth::Unknown };
        let owner_matches = |want_tr: tc::ItemKey| -> bool {
            self.owner_traits.iter().any(|(ot, oargs, oregs)| {
                *ot == want_tr
                    && oargs.as_slice() == args.as_slice()
                    && (!self.strict_outlives
                        || matches!((req_regs, oregs.as_ref().map(|values| values.as_slice())), (Some(rr), Some(or)) if rr == or))
            })
        };
        if owner_matches(trait_) {
            return Truth::True;
        }
        if Some(trait_) == meta_sized {
            if let Some(sz) = sized {
                if self.owner_traits.iter().any(|(ot, oargs, _)| *ot == sz && oargs.as_slice() == [self_ty]) {
                    return Truth::True;
                }
            }
            if self.owner_traits.iter().any(|(ot, oargs, _)| *ot == trait_ && oargs.as_slice() == [self_ty]) {
                return Truth::True;
            }
        }
        if Some(trait_) == sized || Some(trait_) == meta_sized {
            return match self.is_known_sized(r, sized, self_ty, 0, budget) {
                Some(true) => Truth::True,
                Some(false) if Some(trait_) == sized => Truth::False,
                Some(false) | None => Truth::Unknown,
            };
        }
        if Some(trait_) == langs.tuple_trait {
            return match tabled(&mut self.unread, "a self type proved `Tuple`", self.tys.view().node(self_ty)) {
                Some(tc::PNode::Tuple(_)) => Truth::True,
                Some(tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error) | None => {
                    Truth::Unknown
                }
                Some(_) => Truth::False,
            };
        }
        if langs.fn_traits.contains(&Some(trait_)) {
            match self.tys.view().node(self_ty) {
                Ok(tc::PNode::FnPtr(l, _)) => {
                    if let (Ok(fp_elems), Some(&arg_tuple)) = (self.tys.view().list(l), args.as_slice().get(1)) {
                        if let Ok(tc::PNode::Tuple(tl)) = self.tys.view().node(arg_tuple) {
                            if let Ok(t_elems) = self.tys.view().list(tl) {
                                let inputs = fp_elems.get(..fp_elems.len().saturating_sub(1)).unwrap_or(&[]);
                                return if inputs == t_elems { Truth::True } else { Truth::False };
                            }
                        }
                    }
                    return Truth::Unknown;
                }
                Ok(tc::PNode::FnDef(fn_key, fn_args)) => {
                    let Some(fn_args_vec) = self.copy_own_list(fn_args) else { return Truth::Unknown };
                    let Some(&arg_tuple) = args.as_slice().get(1) else { return Truth::Unknown };
                    let Ok(tc::PNode::Tuple(tl)) = self.tys.view().node(arg_tuple) else { return Truth::Unknown };
                    let Some(t_elems) = self.copy_own_list(tl) else { return Truth::Unknown };
                    let mut fn_inputs = Covariant::new(Vec::new(), self.alloc);
                    {
                        let Some(f) = r.store.fns.get(&fn_key) else { return Truth::Unknown };
                        let stys = r.store.tys.view();
                        for &inp in f.inputs.iter() {
                            match self.copy_from_table(stys, inp, Some(&fn_args_vec), 0, budget) {
                                Some(t) => with alloc = self.alloc { fn_inputs.push(t) },
                                None => return Truth::Unknown,
                            }
                        }
                    }
                    return if fn_inputs.as_slice() == t_elems.as_slice() { Truth::True } else { Truth::False };
                }
                Ok(tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..)
                | tc::PNode::Str | tc::PNode::Never | tc::PNode::Tuple(..) | tc::PNode::Record(..)
                | tc::PNode::Union(..) | tc::PNode::Ref(..) | tc::PNode::OutRef(..) | tc::PNode::Ptr(..)
                | tc::PNode::Array(..) | tc::PNode::Slice(..) | tc::PNode::Pat(..) | tc::PNode::Adt(..)
                | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. }
                | tc::PNode::Param(..) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Infer
                | tc::PNode::Error | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..)
                | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..)
                | tc::PNode::Foreign(..)) | Err(_) => {}
            }
        }
        if Some(trait_) == langs.copy {
            match self.tys.view().node(self_ty) {
                Ok(
                    tc::PNode::Bool
                    | tc::PNode::Char
                    | tc::PNode::Int(_)
                    | tc::PNode::Uint(_)
                    | tc::PNode::Float(_)
                    | tc::PNode::Never
                    | tc::PNode::Ptr(..)
                    | tc::PNode::Ref(tc::Mutbl::Not, _)
                    | tc::PNode::FnDef(..)
                    | tc::PNode::FnPtr(..)
                    | tc::PNode::ConstValue { .. }
                    | tc::PNode::ConstParam(_),
                ) => return Truth::True,
                Ok(
                    tc::PNode::Ref(tc::Mutbl::Mut, _)
                    | tc::PNode::Str
                    | tc::PNode::Slice(_)
                    | tc::PNode::Dynamic(_)
                    | tc::PNode::Foreign(_),
                ) => return Truth::False,
                Ok(tc::PNode::Array(elem, _) | tc::PNode::Pat(elem, _)) => {
                    return self.prove_trait(r, langs, trait_, &[elem], Some(&[]), norm_depth + 1, budget);
                }
                Ok(tc::PNode::Tuple(l) | tc::PNode::Record(_, l) | tc::PNode::Union(l)) => {
                    let Some(elems) = self.copy_own_list(l) else { return Truth::Unknown };
                    let mut any_unknown = false;
                    let mut any_outlives_unproven = false;
                    for &el in elems.iter() {
                        match self.prove_trait(r, langs, trait_, &[el], Some(&[]), norm_depth + 1, budget) {
                            Truth::True => {}
                            Truth::TrueIfOutlives(_) => any_outlives_unproven = true,
                            Truth::False => return Truth::False,
                            Truth::OutlivesUnproven => any_outlives_unproven = true,
                            Truth::Unknown => any_unknown = true,
                        }
                    }
                    return if any_outlives_unproven {
                        Truth::OutlivesUnproven
                    } else if any_unknown {
                        Truth::Unknown
                    } else {
                        Truth::True
                    };
                }
                Ok(tc::PNode::Adt(..)) => {}
                Ok(tc::PNode::Param(_)) => {
                    return if self.strict_outlives { Truth::False } else { Truth::Unknown };
                }
                Ok(tc::PNode::Alias { trait_: at, name: an, args: al })
                    if self.strict_outlives && !self.owner_clauses_incomplete && self.unread.is_none() && *budget > 0 =>
                {
                    // Already normalized via `normalize_deep` and checked against `owner_traits`
                    // (which includes elaborated non-GAT associated type bounds). A non-GAT rigid
                    // projection over a generic parameter (`O::Len`) not bounded by `Copy` is
                    // definitively `!Copy` (`Truth::False`), reporting a real move error instead
                    // of `Form::Bound`.
                    if self.is_non_gat_assoc(r, at, an) {
                        if let Ok(list) = self.tys.view().list(al) {
                            if let Some(&a0) = list.first() {
                                if matches!(
                                    self.tys.view().node(a0),
                                    Ok(tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) | tc::PNode::Dynamic(_))
                                ) {
                                    return Truth::False;
                                }
                            }
                        }
                    }
                    return Truth::Unknown;
                }
                Ok(_) | Err(_) => return Truth::Unknown,
            }
        }
        let req = match req_regs {
            Some(rr) => ReqRegs::Exact(rr),
            None => ReqRegs::Unchecked,
        };
        match self.select_impl(r, langs, trait_, &args, req, norm_depth + 1, budget) {
            ImplMatch::Selected { .. } => Truth::True,
            ImplMatch::SelectedIfOutlives { outlives, .. } => Truth::TrueIfOutlives(outlives),
            ImplMatch::None => Truth::False,
            ImplMatch::OutlivesUnproven => Truth::OutlivesUnproven,
            ImplMatch::Unknown => Truth::Unknown,
        }
    }

    fn is_non_gat_assoc<'n, S: NamesSource<'n>>(&self, r: &Records<'_, 'n, S>, trait_: tc::ItemKey, name: tc::Name) -> bool {
        let is_gat = r
            .keys
            .library_in(r.names, trait_)
            .and_then(|lib| r.store.maps.assoc_generics.get(&(lib, name)).copied())
            .unwrap_or(0)
            > 0;
        if is_gat {
            return false;
        }
        let Some(a_item) = r
            .store
            .trait_defs
            .probe(trait_)
            .loaded()
            .and_then(|def| def.assoc.iter().find(|a| a.name == name).map(|a| a.item))
        else {
            return false;
        };
        let reader = r.store.regions.reader(r.store.work_alloc());
        let t_lts = if let Ok(p) = reader.lifetime_params(trait_) { Some(p.count()) } else { None };
        let a_lts = if let Ok(p) = reader.lifetime_params(a_item) { Some(p.count()) } else { None };
        t_lts.is_some() && t_lts == a_lts
    }

    fn is_known_sized<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        sized: Option<tc::ItemKey>,
        ty: tc::PTy,
        depth: u32,
        budget: &mut u32,
    ) -> Option<bool> {
        if depth > MOST_INST_NORM_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        match tabled(&mut self.unread, "a type proved `Sized`", self.tys.view().node(ty))? {
            tc::PNode::Bool
            | tc::PNode::Char
            | tc::PNode::Int(_)
            | tc::PNode::Uint(_)
            | tc::PNode::Float(_)
            | tc::PNode::Never
            | tc::PNode::Ref(..)
            | tc::PNode::Ptr(..)
            | tc::PNode::Array(..)
            | tc::PNode::FnPtr(..)
            | tc::PNode::FnDef(..)
            | tc::PNode::ConstValue { .. }
            | tc::PNode::ConstParam(_) => Some(true),
            tc::PNode::Str | tc::PNode::Slice(_) | tc::PNode::Dynamic(_) | tc::PNode::Foreign(_) => Some(false),
            tc::PNode::Pat(inner, _) => self.is_known_sized(r, sized, inner, depth + 1, budget),
            tc::PNode::Param(_) | tc::PNode::Alias { .. } | tc::PNode::Opaque(..) => {
                sized.and_then(|sz| {
                    self.owner_traits.iter().any(|(ot, oargs, _)| *ot == sz && oargs.as_slice() == [ty]).then_some(true)
                })
            }
            tc::PNode::Tuple(l) | tc::PNode::Record(_, l) | tc::PNode::Union(l) => {
                let elems = self.copy_own_list(l)?;
                for &e in elems.iter() {
                    if !self.is_known_sized(r, sized, e, depth + 1, budget)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            tc::PNode::Adt(adt, args_list) => {
                // The ADT's head not made is the body's refusal (before, a dropped `bool` and
                // the row read as absent).
                if !r.store.adts.contains_key(&adt) {
                    match r.keys.library_in(r.names, adt) {
                        Some(lib) => {
                            super::noted(&mut self.unread, super::ensure_fact(r, adt, Want::Adt(lib), LAST_FIELD_SIZED_ADT));
                        }
                        None => super::note_unread(&mut self.unread, FactUnread::Unmade { item: adt, why: AdtUnmade::NoLibraryKey, what: LAST_FIELD_SIZED_ADT }),
                    }
                }
                let args = self.copy_own_list(args_list)?;
                let last_field = {
                    let row = BodyHeadFacts::new(&*r.store, r.names).adt(adt)?;
                    if row.kind != tc::AdtKind::Struct {
                        return Some(true);
                    }
                    let Some(last) = row.fields.last() else {
                        return Some(true);
                    };
                    let stys = r.store.tys.view();
                    self.copy_from_table(stys, last.ty, Some(&args), 0, budget)?
                };
                self.is_known_sized(r, sized, last_field, depth + 1, budget)
            }
            tc::PNode::OutRef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. }
            | tc::PNode::Infer | tc::PNode::Error | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
            | tc::PNode::ExAuto(..) => None,
        }
    }
}

/// Quick, allocation-free check for whether any declared field type of an ADT contains a
/// `PNode::Alias` node (or exceeds the small stack bound, in which case `true` triggers the full
/// [`FieldAliasGuard`] walk).
pub(super) fn adt_has_alias_field(tys: tc::PTys<'_>, fields: &[tc::Field]) -> bool {
    let mut stack = [tc::PTy(0); 64];
    for f in fields {
        let mut sp = 1usize;
        let Some(first) = stack.first_mut() else { return true };
        *first = f.ty;
        let mut steps = 0u32;
        while sp > 0 {
            steps += 1;
            if steps > 512 {
                return true;
            }
            sp -= 1;
            let Some(&ty) = stack.get(sp) else { return true };
            let Ok(node) = tys.node(ty) else { return true };
            match node {
                tc::PNode::Alias { .. } => return true,
                tc::PNode::Ref(_, i)
                | tc::PNode::Ptr(_, i)
                | tc::PNode::Slice(i)
                | tc::PNode::Array(i, _)
                | tc::PNode::Pat(i, _) => {
                    let Some(slot) = stack.get_mut(sp) else { return true };
                    *slot = i;
                    sp += 1;
                }
                tc::PNode::Tuple(l)
                | tc::PNode::Record(_, l)
                | tc::PNode::Union(l)
                | tc::PNode::FnPtr(l, _)
                | tc::PNode::Adt(_, l)
                | tc::PNode::Dynamic(l)
                | tc::PNode::FnDef(_, l)
                | tc::PNode::Opaque(_, l)
                | tc::PNode::ExTrait(_, l) => {
                    let Ok(es) = tys.list(l) else { return true };
                    for &e in es {
                        let Some(slot) = stack.get_mut(sp) else { return true };
                        *slot = e;
                        sp += 1;
                    }
                }
                tc::PNode::ExProj { args, term, .. } => {
                    let Ok(es) = tys.list(args) else { return true };
                    let Some(slot) = stack.get_mut(sp) else { return true };
                    *slot = term;
                    sp += 1;
                    for &e in es {
                        let Some(slot) = stack.get_mut(sp) else { return true };
                        *slot = e;
                        sp += 1;
                    }
                }
                tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
                | tc::PNode::Never | tc::PNode::OutRef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..)
                | tc::PNode::Coroutine { .. } | tc::PNode::Param(..) | tc::PNode::Infer | tc::PNode::Error
                | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::ExAuto(..)
                | tc::PNode::Foreign(..) => {}
            }
        }
    }
    false
}

/// Per-body soundness guard for ADT fields whose declared type contains `PNode::Alias`.
///
/// An unnormalized `PNode::Alias` in `RegionSlots` has slots `[own_lifetimes..., arg_slots...]`
/// in pre-order, matching [`field_row`] exactly (clearing `Hit::root: &'b K::Root` and
/// `Lazy::started: Option<Started<'a, F::Start, F::Ids, F::Maker>>` across generic methods).
/// However, if an alias normalizes in a specific body (via a concrete instantiation such as
/// `Foo<Pair<'a, 'b>>` whose impl swaps lifetimes, via a blanket impl, or via an owner/ADT/supertrait
/// `PClause::Projection` such as `where F: Front<Maker = RunMaker<'h>>`), the unnormalized
/// `FieldRegion` row can either misalign (`FieldRegionsUnaligned`) or unsoundly misattribute
/// lifetimes. This guard suppresses `Facts::field_regions` to `None` ONLY for fields whose
/// `PNode::Alias` is not provably unnormalized in the body, while leaving sibling fields and
/// provably unnormalized alias fields intact.
pub(super) struct FieldAliasGuard<'a> {
    owner_projs: Option<(Covariant<'a, Vec<(tc::ItemKey, tc::Name)>>, bool)>,
    blanket_cache: Covariant<'a, Vec<(tc::ItemKey, bool)>>,
    read_blankets: Covariant<'a, Vec<(u128, u64)>>,
    read_supers: Covariant<'a, Vec<(u128, u64)>>,
    /// The first fact the guard could not read (a trait's members not made, a field type's
    /// node or list not read): the body's refusal ([`FieldAliasGuard::unread`]). The field is
    /// still suppressed, so nothing is read from a row the guard did not see whole.
    unread: Option<FactUnread>,
    alloc: Alloc<'a>,
}

const FIELD_ALIAS_TRAIT: &str = "a trait whose projections a field alias may name";
const FIELD_ALIAS_TYPE: &str = "a field type the alias guard walks";

struct FieldAliases {
    field_idx: u32,
    start: usize,
    len: usize,
    incomplete: bool,
}

impl<'a> FieldAliasGuard<'a> {
    pub(super) fn new_in(alloc: Alloc<'a>) -> FieldAliasGuard<'a> {
        FieldAliasGuard {
            owner_projs: None,
            blanket_cache: Covariant::new(Vec::new(), alloc),
            read_blankets: Covariant::new(Vec::new(), alloc),
            read_supers: Covariant::new(Vec::new(), alloc),
            unread: None,
            alloc,
        }
    }

    /// The first fact the guard could not read, if any: the body is refused by it.
    pub(super) fn unread(&self) -> Option<FactUnread> {
        self.unread
    }

    pub(super) fn push_reads(&self, reads: &mut Covariant<'a, Vec<Read>>) {
        for &(tr, digest) in self.read_blankets.iter() {
            with alloc = reads.get().1 { reads.push(field_alias_blanket_read(tr, digest)) };
        }
        for &(tr, digest) in self.read_supers.iter() {
            with alloc = reads.get().1 { reads.push(field_alias_super_read(tr, digest)) };
        }
    }

    fn collect_projs_from<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        item: tc::ItemKey,
        out: &mut Covariant<'a, Vec<(tc::ItemKey, tc::Name)>>,
    ) -> bool {
        let mut queue = Covariant::new(Vec::new(), self.alloc);
        let mut visited = Covariant::new(Vec::new(), self.alloc);
        if let Some(preds) = r.store.preds.get(&item) {
            for c in preds.clauses.iter() {
                match *c {
                    tc::PClause::Projection { trait_, name, .. } => {
                        if !out.iter().any(|&(t, n)| t == trait_ && n == name) {
                            with alloc = self.alloc {
                                out.push((trait_, name));
                            }
                        }
                    }
                    tc::PClause::Trait { trait_, .. } => {
                        if !queue.contains(&trait_) {
                            with alloc = self.alloc {
                                queue.push(trait_);
                            }
                        }
                    }
                    tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. }
                    | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. } => {}
                }
            }
        }
        let mut cursor = 0usize;
        while let Some(&tr) = queue.as_slice().get(cursor) {
            cursor += 1;
            if visited.contains(&tr) {
                continue;
            }
            if visited.len() >= 64 {
                return false;
            }
            with alloc = self.alloc {
                visited.push(tr);
            }
            // The trait's members not made is the body's refusal (before, a dropped `bool`;
            // the projections stay incomplete either way, so the fields are suppressed).
            if matches!(r.store.trait_defs.probe(tr), crate::front2::heads::CacheHit::Unknown) {
                match r.keys.library_in(r.names, tr) {
                    Some(lib) => {
                        super::noted(&mut self.unread, super::ensure_fact(r, tr, Want::Members(lib), FIELD_ALIAS_TRAIT));
                    }
                    None => super::note_unread(&mut self.unread, FactUnread::Unmade { item: tr, why: AdtUnmade::NoLibraryKey, what: FIELD_ALIAS_TRAIT }),
                }
            }
            let Some(def) = r.store.trait_defs.probe(tr).loaded() else {
                if !self.read_supers.iter().any(|&(k, _)| k == tr.0) {
                    let mut h = tc::StableHasher::new("blaze-ladder front2 field alias super v1");
                    h.tag(0);
                    with alloc = self.alloc {
                        self.read_supers.push((tr.0, h.finish()));
                    }
                }
                return false;
            };
            let mut h = tc::StableHasher::new("blaze-ladder front2 field alias super v1");
            h.tag(1);
            h.u32(u32::try_from(def.supertraits.len()).unwrap_or(u32::MAX));
            for sc in def.supertraits.iter() {
                match *sc {
                    tc::PClause::Projection { trait_: pt, name: pn, .. } => {
                        h.tag(1);
                        h.u128(pt.0);
                        h.u64(pn.0);
                        if !out.iter().any(|&(t, n)| t == pt && n == pn) {
                            with alloc = self.alloc {
                                out.push((pt, pn));
                            }
                        }
                    }
                    tc::PClause::Trait { trait_: st, .. } => {
                        h.tag(2);
                        h.u128(st.0);
                        if !queue.contains(&st) {
                            with alloc = self.alloc {
                                queue.push(st);
                            }
                        }
                    }
                    tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. }
                    | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. } => h.tag(0),
                }
            }
            if !self.read_supers.iter().any(|&(k, _)| k == tr.0) {
                with alloc = self.alloc {
                    self.read_supers.push((tr.0, h.finish()));
                }
            }
        }
        true
    }

    fn trait_has_no_blanket<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        trait_: tc::ItemKey,
    ) -> bool {
        if let Some(&(_, no_blanket)) = self.blanket_cache.iter().find(|&&(k, _)| k == trait_) {
            return no_blanket;
        }
        let ans = answer_impls(r, trait_, tc::Shape::Param);
        let no_blanket = ans.as_ref().is_some_and(|v| v.is_empty());
        if !self.read_blankets.iter().any(|&(k, _)| k == trait_.0) {
            let mut h = tc::StableHasher::new("blaze-ladder front2 field alias blanket v1");
            match &ans {
                None => h.tag(0),
                Some(v) => {
                    h.tag(1);
                    h.u32(u32::try_from(v.len()).unwrap_or(u32::MAX));
                    for &imp in v.iter() {
                        h.u128(imp.0);
                    }
                }
            }
            with alloc = self.alloc {
                self.read_blankets.push((trait_.0, h.finish()));
            }
        }
        with alloc = self.alloc {
            self.blanket_cache.push((trait_, no_blanket));
        }
        no_blanket
    }

    /// Appends the field indices of `adt` whose `PNode::Alias` is not provably unnormalized in
    /// `body_tys` onto `out`, returning `Some((start, len))` when any field was suppressed.
    pub(super) fn check_adt<'n, S: NamesSource<'n>>(
        &mut self,
        r: &mut Records<'_, 'n, S>,
        owner: tc::ItemKey,
        body_tys: tc::PTys<'_>,
        adt: tc::ItemKey,
        out: &mut Covariant<'a, Vec<u32>>,
    ) -> Option<(u32, u32)> {
        if self.owner_projs.is_none() {
            let mut projs = Covariant::new(Vec::new(), self.alloc);
            let complete = self.collect_projs_from(r, owner, &mut projs);
            self.owner_projs = Some((projs, complete));
        }
        let mut adt_projs = Covariant::new(Vec::new(), self.alloc);
        let adt_complete = self.collect_projs_from(r, adt, &mut adt_projs);

        // Snapshot every instantiation `PNode::Adt(adt, inst_list)` appearing in `body_tys`.
        let mut insts = Covariant::new(Vec::new(), self.alloc);
        for node in body_tys.nodes() {
            if let tc::PNode::Adt(k, args) = *node {
                if k == adt {
                    with alloc = self.alloc {
                        insts.push(args);
                    }
                }
            }
        }

        // Snapshot each field's `PNode::Alias` occurrences from `r.store.tys` before querying
        // `answer_impls` (which borrows `r` mutably).
        let mut field_entries = Covariant::new(Vec::new(), self.alloc);
        let mut aliases = Covariant::new(Vec::new(), self.alloc);
        {
            let Some(row) = BodyHeadFacts::new(&*r.store, r.names).adt(adt) else {
                return None;
            };
            let stys = r.store.tys.view();
            let mut stack = Covariant::new(Vec::new(), self.alloc);
            for (fi, f) in row.fields.iter().enumerate() {
                let Ok(fi_u32) = u32::try_from(fi) else { continue };
                let a_start = aliases.len();
                stack.clear();
                with alloc = self.alloc {
                    stack.push(f.ty);
                }
                let mut steps = 0u32;
                let mut incomplete = false;
                while let Some(ty) = stack.pop() {
                    steps += 1;
                    if steps > MOST_NODES {
                        incomplete = true;
                        break;
                    }
                    // A node or list not read: the body's refusal (`self.unread`), the field
                    // suppressed as incomplete (before, suppressed silently).
                    let node = match stys.node(ty) {
                        Ok(node) => node,
                        Err(error) => {
                            super::note_unread(&mut self.unread, FactUnread::Table { item: Some(adt), what: FIELD_ALIAS_TYPE, error });
                            incomplete = true;
                            break;
                        }
                    };
                    match node {
                        tc::PNode::Alias { trait_, name, args } => {
                            let es = match stys.list(args) {
                                Ok(es) => es,
                                Err(error) => {
                                    super::note_unread(&mut self.unread, FactUnread::Table { item: Some(adt), what: FIELD_ALIAS_TYPE, error });
                                    incomplete = true;
                                    break;
                                }
                            };
                            let self_param = es.first().and_then(|&first| {
                                let Ok(tc::PNode::Param(p)) = stys.node(first) else { return None };
                                Some(p)
                            });
                            with alloc = self.alloc {
                                aliases.push((trait_, name, self_param));
                            }
                            with alloc = self.alloc {
                                stack.extend_from_slice(es);
                            }
                        }
                        tc::PNode::Ref(_, i)
                        | tc::PNode::Ptr(_, i)
                        | tc::PNode::Slice(i)
                        | tc::PNode::Array(i, _)
                        | tc::PNode::Pat(i, _) => with alloc = self.alloc { stack.push(i) },
                        tc::PNode::Tuple(l)
                        | tc::PNode::Record(_, l)
                        | tc::PNode::Union(l)
                        | tc::PNode::FnPtr(l, _)
                        | tc::PNode::Adt(_, l)
                        | tc::PNode::Dynamic(l)
                        | tc::PNode::FnDef(_, l)
                        | tc::PNode::Opaque(_, l)
                        | tc::PNode::ExTrait(_, l) => match stys.list(l) {
                            Ok(es) => with alloc = self.alloc { stack.extend_from_slice(es) },
                            Err(error) => {
                                super::note_unread(&mut self.unread, FactUnread::Table { item: Some(adt), what: FIELD_ALIAS_TYPE, error });
                                incomplete = true;
                                break;
                            }
                        },
                        tc::PNode::ExProj { args, term, .. } => {
                            with alloc = self.alloc {
                                stack.push(term);
                            }
                            match stys.list(args) {
                                Ok(es) => with alloc = self.alloc { stack.extend_from_slice(es) },
                                Err(error) => {
                                    super::note_unread(&mut self.unread, FactUnread::Table { item: Some(adt), what: FIELD_ALIAS_TYPE, error });
                                    incomplete = true;
                                    break;
                                }
                            }
                        }
                        tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..)
                        | tc::PNode::Str | tc::PNode::Never | tc::PNode::OutRef(..)
                        | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. }
                        | tc::PNode::Param(..) | tc::PNode::Infer | tc::PNode::Error
                        | tc::PNode::ConstValue { .. } | tc::PNode::ConstParam(..) | tc::PNode::ExAuto(..)
                        | tc::PNode::Foreign(..) => {}
                    }
                }
                let a_len = aliases.len() - a_start;
                if a_len > 0 || incomplete {
                    with alloc = self.alloc {
                        field_entries.push(FieldAliases { field_idx: fi_u32, start: a_start, len: a_len, incomplete });
                    }
                }
            }
        }
        if field_entries.is_empty() {
            return None;
        }

        let start = out.len();
        let owner_complete = self.owner_projs.as_ref().is_some_and(|&(_, c)| c);
        for fe in field_entries.iter() {
            let mut safe = !fe.incomplete && owner_complete && adt_complete && !insts.is_empty();
            if safe {
                let entries = aliases.as_slice().get(fe.start..).and_then(|tail| tail.get(..fe.len));
                safe = entries.is_some();
                for &(trait_, name, self_param) in entries.into_iter().flatten() {
                    let Some(p) = self_param else {
                        safe = false;
                        break;
                    };
                    let Ok(pi) = usize::try_from(p) else {
                        safe = false;
                        break;
                    };
                    let all_param = insts.iter().all(|&inst_list| {
                        body_tys
                            .list(inst_list)
                            .ok()
                            .and_then(|es| es.get(pi).copied())
                            .is_some_and(|arg| matches!(body_tys.node(arg), Ok(tc::PNode::Param(_))))
                    });
                    if !all_param {
                        safe = false;
                        break;
                    }
                    let has_owner_proj = self
                        .owner_projs
                        .as_ref()
                        .is_some_and(|(ps, _)| ps.iter().any(|&(t, n)| t == trait_ && n == name));
                    let has_adt_proj = adt_projs.iter().any(|&(t, n)| t == trait_ && n == name);
                    if has_owner_proj || has_adt_proj || !self.trait_has_no_blanket(r, trait_) {
                        safe = false;
                        break;
                    }
                }
            }
            if !safe {
                with alloc = out.get().1 { out.push(fe.field_idx) };
            }
        }
        let added = out.len() - start;
        if added == 0 {
            None
        } else {
            Some((u32::try_from(start).ok()?, u32::try_from(added).ok()?))
        }
    }
}

fn match_pattern(
    pat_tys: tc::PTys<'_>,
    pat: tc::PTy,
    val_tys: tc::PTys<'_>,
    val: tc::PTy,
    subst: &mut [Option<tc::PTy>],
    depth: u32,
) -> bool {
    if depth > MOST_INST_DROP_DEPTH {
        return false;
    }
    let (Ok(pn), Ok(vn)) = (pat_tys.node(pat), val_tys.node(val)) else {
        return false;
    };
    match (pn, vn) {
        (tc::PNode::Param(p) | tc::PNode::ConstParam(p), _) => {
            let Ok(pi) = usize::try_from(p) else { return false };
            let Some(slot) = subst.get_mut(pi) else { return false };
            match *slot {
                None => {
                    *slot = Some(val);
                    true
                }
                Some(prev) => prev == val,
            }
        }
        (tc::PNode::Bool, tc::PNode::Bool)
        | (tc::PNode::Char, tc::PNode::Char)
        | (tc::PNode::Str, tc::PNode::Str)
        | (tc::PNode::Never, tc::PNode::Never) => true,
        (tc::PNode::Int(a), tc::PNode::Int(b)) => a == b,
        (tc::PNode::Uint(a), tc::PNode::Uint(b)) => a == b,
        (tc::PNode::Float(a), tc::PNode::Float(b)) => a == b,
        (tc::PNode::Foreign(a), tc::PNode::Foreign(b)) => a == b,
        (tc::PNode::ExAuto(a), tc::PNode::ExAuto(b)) => a == b,
        (tc::PNode::ConstValue { ty: pt, bits: pb }, tc::PNode::ConstValue { ty: vt, bits: vb }) => {
            pb == vb && match_pattern(pat_tys, pt, val_tys, vt, subst, depth + 1)
        }
        (tc::PNode::Ref(pm, pi), tc::PNode::Ref(vm, vi)) if pm == vm => {
            match_pattern(pat_tys, pi, val_tys, vi, subst, depth + 1)
        }
        (tc::PNode::Ptr(pm, pi), tc::PNode::Ptr(vm, vi)) if pm == vm => {
            match_pattern(pat_tys, pi, val_tys, vi, subst, depth + 1)
        }
        (tc::PNode::Slice(pi), tc::PNode::Slice(vi)) => {
            match_pattern(pat_tys, pi, val_tys, vi, subst, depth + 1)
        }
        (tc::PNode::Array(pe, pl), tc::PNode::Array(ve, vl)) => {
            match_pattern(pat_tys, pe, val_tys, ve, subst, depth + 1)
                && match_pattern(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (tc::PNode::Pat(pb, pr), tc::PNode::Pat(vb, vr)) => {
            match_pattern(pat_tys, pb, val_tys, vb, subst, depth + 1)
                && match_pattern_lists(pat_tys, pr, val_tys, vr, subst, depth + 1)
        }
        (tc::PNode::Tuple(pl), tc::PNode::Tuple(vl))
        | (tc::PNode::Union(pl), tc::PNode::Union(vl))
        | (tc::PNode::Dynamic(pl), tc::PNode::Dynamic(vl)) => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (tc::PNode::Record(ps, pl), tc::PNode::Record(vs, vl)) if ps == vs => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (tc::PNode::Adt(pk, pl), tc::PNode::Adt(vk, vl)) if pk == vk => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (tc::PNode::FnDef(pk, pl), tc::PNode::FnDef(vk, vl)) if pk == vk => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (tc::PNode::FnPtr(pl, ph), tc::PNode::FnPtr(vl, vh)) if ph == vh => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (tc::PNode::Opaque(pk, pl), tc::PNode::Opaque(vk, vl)) if pk == vk => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (tc::PNode::ExTrait(pk, pl), tc::PNode::ExTrait(vk, vl)) if pk == vk => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
        }
        (
            tc::PNode::Alias { trait_: pt, name: pn, args: pl },
            tc::PNode::Alias { trait_: vt, name: vn, args: vl },
        ) if pt == vt && pn == vn => match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1),
        (
            tc::PNode::ExProj { trait_: pt, name: pn, args: pl, term: pterm },
            tc::PNode::ExProj { trait_: vt, name: vn, args: vl, term: vterm },
        ) if pt == vt && pn == vn => {
            match_pattern_lists(pat_tys, pl, val_tys, vl, subst, depth + 1)
                && match_pattern(pat_tys, pterm, val_tys, vterm, subst, depth + 1)
        }
        (tc::PNode::Bool | tc::PNode::Char | tc::PNode::Int(..) | tc::PNode::Uint(..) | tc::PNode::Float(..) | tc::PNode::Str
        | tc::PNode::Never | tc::PNode::Tuple(..) | tc::PNode::Record(..) | tc::PNode::Union(..) | tc::PNode::Ref(..)
        | tc::PNode::OutRef(..) | tc::PNode::Ptr(..) | tc::PNode::Array(..) | tc::PNode::Slice(..) | tc::PNode::Pat(..)
        | tc::PNode::Adt(..) | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. }
        | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Alias { .. } | tc::PNode::Opaque(..)
        | tc::PNode::Infer | tc::PNode::Error | tc::PNode::ConstValue { .. } | tc::PNode::Dynamic(..)
        | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..) | tc::PNode::Foreign(..), _) => false,
    }
}

fn match_pattern_lists(
    pat_tys: tc::PTys<'_>,
    pl: tc::List,
    val_tys: tc::PTys<'_>,
    vl: tc::List,
    subst: &mut [Option<tc::PTy>],
    depth: u32,
) -> bool {
    let (Ok(ps), Ok(vs)) = (pat_tys.list(pl), val_tys.list(vl)) else {
        return false;
    };
    ps.len() == vs.len()
        && ps.iter().zip(vs.iter()).all(|(&p, &v)| match_pattern(pat_tys, p, val_tys, v, subst, depth))
}

fn hash_shape(h: &mut tc::StableHasher, shape: tc::Shape) {
    match shape {
        tc::Shape::Bool => h.tag(0),
        tc::Shape::Char => h.tag(1),
        tc::Shape::Int(i) => {
            h.tag(2);
            h.tag(i.code_u8());
        }
        tc::Shape::Uint(u) => {
            h.tag(3);
            h.tag(u.code_u8());
        }
        tc::Shape::Float(f) => {
            h.tag(4);
            h.tag(crate::front2::head_record::float_tag(f));
        }
        tc::Shape::Str => h.tag(5),
        tc::Shape::Never => h.tag(6),
        tc::Shape::Tuple(n) => {
            h.tag(7);
            h.u32(n);
        }
        tc::Shape::Record(s, n) => {
            h.tag(8);
            h.u64(s);
            h.u32(n);
        }
        tc::Shape::Union(n) => {
            h.tag(9);
            h.u32(n);
        }
        tc::Shape::Ref(m) => {
            h.tag(10);
            h.tag(u8::from(m == tc::Mutbl::Mut));
        }
        tc::Shape::OutRef => h.tag(25),
        tc::Shape::Ptr(m) => {
            h.tag(11);
            h.tag(u8::from(m == tc::Mutbl::Mut));
        }
        tc::Shape::Array => h.tag(12),
        tc::Shape::Slice => h.tag(13),
        tc::Shape::Pat => h.tag(14),
        tc::Shape::Adt(k) => {
            h.tag(15);
            h.u128(k.0);
        }
        tc::Shape::FnDef(k) => {
            h.tag(16);
            h.u128(k.0);
        }
        tc::Shape::FnPtr(n) => {
            h.tag(17);
            h.u32(n);
        }
        tc::Shape::Closure => h.tag(18),
        tc::Shape::Param => h.tag(19),
        tc::Shape::Opaque(k) => {
            h.tag(20);
            h.u128(k.0);
        }
        tc::Shape::Foreign(k) => {
            h.tag(21);
            h.u128(k.0);
        }
        tc::Shape::Dynamic(k) => {
            h.tag(22);
            match k {
                None => h.tag(0),
                Some(t) => {
                    h.tag(1);
                    h.u128(t.0);
                }
            }
        }
        tc::Shape::AnyInt => h.tag(23),
        tc::Shape::AnyFloat => h.tag(24),
    }
}

fn hash_pty_structural(tys: tc::PTys<'_>, root: tc::PTy, h: &mut tc::StableHasher, budget: &mut u32, stack: &mut Vec<tc::PTy>) using alloc: Alloc<'_> {
    stack.clear();
    stack.push(root);
    while let Some(ty) = stack.pop() {
        if *budget == 0 {
            h.tag(0xff);
            stack.clear();
            return;
        }
        *budget -= 1;
        match tys.node(ty) {
            Ok(tc::PNode::Bool) => h.tag(1),
            Ok(tc::PNode::Char) => h.tag(2),
            Ok(tc::PNode::Int(i)) => {
                h.tag(3);
                h.tag(i.code_u8());
            }
            Ok(tc::PNode::Uint(u)) => {
                h.tag(4);
                h.tag(u.code_u8());
            }
            Ok(tc::PNode::Float(f)) => {
                h.tag(5);
                h.tag(crate::front2::head_record::float_tag(f));
            }
            Ok(tc::PNode::Never) => h.tag(6),
            Ok(tc::PNode::Str) => h.tag(7),
            Ok(tc::PNode::Ptr(m, inner)) => {
                h.tag(8);
                h.tag(u8::from(m == tc::Mutbl::Mut));
                stack.push(inner);
            }
            Ok(tc::PNode::Ref(m, inner)) => {
                h.tag(9);
                h.tag(u8::from(m == tc::Mutbl::Mut));
                stack.push(inner);
            }
            Ok(tc::PNode::Slice(inner)) => {
                h.tag(10);
                stack.push(inner);
            }
            Ok(tc::PNode::Array(elem, len)) => {
                h.tag(11);
                stack.push(len);
                stack.push(elem);
            }
            Ok(tc::PNode::Pat(elem, _)) => {
                h.tag(12);
                stack.push(elem);
            }
            Ok(tc::PNode::ConstValue { ty: ct, bits }) => {
                h.tag(13);
                h.u128(bits);
                stack.push(ct);
            }
            Ok(tc::PNode::ConstParam(cp)) => {
                h.tag(14);
                h.u32(cp);
            }
            Ok(tc::PNode::Param(p)) => {
                h.tag(15);
                h.u32(p);
            }
            Ok(tc::PNode::Tuple(l)) => {
                h.tag(16);
                if let Ok(es) = tys.list(l) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Record(s, l)) => {
                h.tag(17);
                h.u64(s.0);
                if let Ok(es) = tys.list(l) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Union(l)) => {
                h.tag(18);
                if let Ok(es) = tys.list(l) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Adt(k, args)) => {
                h.tag(19);
                h.u128(k.0);
                if let Ok(es) = tys.list(args) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Alias { trait_, name, args }) => {
                h.tag(20);
                h.u128(trait_.0);
                h.u64(name.0);
                if let Ok(es) = tys.list(args) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::FnDef(k, args)) => {
                h.tag(21);
                h.u128(k.0);
                if let Ok(es) = tys.list(args) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::FnPtr(args, _)) => {
                h.tag(22);
                if let Ok(es) = tys.list(args) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Opaque(k, args)) => {
                h.tag(23);
                h.u128(k.0);
                if let Ok(es) = tys.list(args) {
                    h.u32(u32::try_from(es.len()).unwrap_or(u32::MAX));
                    for &e in es.iter().rev() {
                        stack.push(e);
                    }
                }
            }
            Ok(tc::PNode::Foreign(k)) => {
                h.tag(24);
                h.u128(k.0);
            }
            Ok(tc::PNode::OutRef(..) | tc::PNode::Closure { .. } | tc::PNode::Future(..) | tc::PNode::Coroutine { .. }
            | tc::PNode::Infer | tc::PNode::Error | tc::PNode::Dynamic(..) | tc::PNode::ExTrait(..)
            | tc::PNode::ExProj { .. } | tc::PNode::ExAuto(..)) | Err(_) => h.tag(25),
        }
    }
}

#[cfg(test)]
mod field_row_tests {
    //! A field's row is its head column's slots, read at the field type's own positions (D148):
    //! `struct W<'a>(&'a u8)`'s field is `Lifetime(0)`, so the flow lowering ties a borrow
    //! stored in it to the value's `'a` (lib.rs `field_slot`: the referent must outlive it, or
    //! E0597). The control moves the column's one slot to another parameter and the row moves
    //! with it: the row is read from the column, not from the text or a guess (rule 23).

    use super::{
        Alloc, Arity, Covariant, DropNodeClass, FieldRegion, Region, Unlaid, Vec,
        classify_drop_node, drop_node_initial, field_row, tc,
    };
    use blaze_typeck::{Abi, FnPtrHeader, List, Mutbl, PNode, PortableTys, Safety, UintTy};

    const TR: tc::ItemKey = tc::ItemKey(0x7a);
    const RUST: FnPtrHeader = FnPtrHeader { abi: Abi::Rust, safety: Safety::Safe, c_variadic: false };

    /// `trait Tr<'x>`: one lifetime; no ADT, opaque or alias is known.
    struct Toy;

    impl Arity for Toy {
        fn adt_lifetimes(&self, _: tc::ItemKey) -> tc::regions::Count {
            tc::regions::Count::NotKnown
        }
        fn opaque_captures(&self, _: tc::ItemKey) -> tc::regions::Count {
            tc::regions::Count::NotKnown
        }
        fn alias_lifetimes(&self, trait_: tc::ItemKey, _: tc::Name) -> tc::regions::Count {
            if trait_ == TR { tc::regions::Count::Known(1) } else { tc::regions::Count::NotKnown }
        }
        fn trait_lifetimes(&self, trait_: tc::ItemKey) -> tc::regions::Count {
            if trait_ == TR { tc::regions::Count::Known(1) } else { tc::regions::Count::NotKnown }
        }
    }

    fn a() -> Alloc<'static> {
        Alloc::global()
    }

    fn row(t: &PortableTys<'_>, ty: tc::PTy, col: &[Region], lifetimes: u32) -> Result<std::vec::Vec<FieldRegion>, Unlaid> {
        let alloc = a();
        let mut out = Covariant::new(Vec::new(), alloc);
        with alloc = alloc {
            field_row(t.view(), ty, &Toy, col, lifetimes, |region| {
                with alloc = alloc {
                    out.push(region);
                }
            })?;
        }
        Ok(out.iter().copied().collect())
    }

    fn ref_u8(t: &mut PortableTys<'_>) -> tc::PTy {
        let u = crate::must_ok(t.intern(PNode::Uint(UintTy::U8)), "intern u");
        crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, u)), "intern reference type")
    }

    /// `struct W<'a>(&'a u8)`: the reference's slot is `'a`; the control, `struct W<'a, 'b>(&'b
    /// u8)` (the slot moved to the other parameter), reads `'b`.
    #[test]
    fn a_reference_field_is_its_adts_lifetime() {
        let mut t = PortableTys::new_in(a());
        let r = ref_u8(&mut t);
        assert_eq!(row(&t, r, &[Region::Param(0)], 1), Ok(std::vec![FieldRegion::Lifetime(0)]));
        assert_eq!(row(&t, r, &[Region::Param(1)], 2), Ok(std::vec![FieldRegion::Lifetime(1)]));
        assert_eq!(row(&t, r, &[Region::Static], 1), Ok(std::vec![FieldRegion::Static]));
    }

    /// A slot naming a lifetime the ADT does not declare, a column one short and one long: each
    /// refused by name, never read at a wrong index.
    #[test]
    fn a_column_that_does_not_line_up_is_refused() {
        let mut t = PortableTys::new_in(a());
        let r = ref_u8(&mut t);
        assert!(matches!(row(&t, r, &[Region::Param(1)], 1), Err(Unlaid::Shape(_))));
        assert!(matches!(row(&t, r, &[], 1), Err(Unlaid::Shape(_))));
        assert!(matches!(row(&t, r, &[Region::Param(0), Region::Static], 1), Err(Unlaid::Shape(_))));
    }

    /// `&'a (dyn Tr<'b> + 'c)` in `struct D<'a, 'b, 'c>`: the column is `['a, 'c, 'b]` (the
    /// reference's slot, the object's own slot, then its trait's); the row walks `Dynamic` and
    /// `ExTrait` in pre-order matching `RegionCol` / `RegionSlots`, yielding `['a, 'c, 'b]`.
    #[test]
    fn a_trait_objects_position_is_its_own_slot() {
        let mut t = PortableTys::new_in(a());
        let principal = crate::must_ok(t.intern(PNode::ExTrait(TR, List::EMPTY)), "intern principal");
        let d = crate::must_ok(t.dynamic(&[principal]), "intern d");
        let r = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, d)), "intern r");
        let col = [Region::Param(0), Region::Param(2), Region::Param(1)];
        assert_eq!(row(&t, r, &col, 3), Ok(std::vec![FieldRegion::Lifetime(0), FieldRegion::Lifetime(2), FieldRegion::Lifetime(1)]));
    }

    /// `fn(&u8, fn(&u8))`: two binders' variables are two bound regions, not one; a type
    /// parameter is its argument's positions.
    #[test]
    fn bound_regions_are_numbered_per_binder_variable() {
        let mut t = PortableTys::new_in(a());
        let r = ref_u8(&mut t);
        let unit = crate::must_ok(t.intern_list(&[]), "intern unit");
        let unit = crate::must_ok(t.intern(PNode::Tuple(unit)), "intern unit");
        let inner_io = crate::must_ok(t.intern_list(&[r, unit]), "intern inner_io");
        let inner = crate::must_ok(t.intern(PNode::FnPtr(inner_io, RUST)), "intern inner");
        let io = crate::must_ok(t.intern_list(&[r, inner, unit]), "intern io");
        let f = crate::must_ok(t.intern(PNode::FnPtr(io, RUST)), "intern f");
        let col = [Region::Late { binder: 0, var: 0 }, Region::Late { binder: 1, var: 0 }];
        assert_eq!(row(&t, f, &col, 0), Ok(std::vec![FieldRegion::Bound(0), FieldRegion::Bound(1)]));
        let p = crate::must_ok(t.intern(PNode::Param(0)), "intern p");
        assert_eq!(row(&t, p, &[], 0), Ok(std::vec![FieldRegion::Arg(0)]));
    }

    /// A field whose declared type holds a projection (`PNode::Alias`) lays its own lifetime
    /// slots followed by its arguments in pre-order (matching `RegionSlots` for unnormalized
    /// aliases); per-body normalization is guarded by [`FieldAliasGuard`].
    #[test]
    fn alias_field_lays_own_and_arg_slots() {
        let mut t = PortableTys::new_in(a());
        let p = crate::must_ok(t.intern(PNode::Param(0)), "intern p");
        let args = crate::must_ok(t.intern_list(&[p]), "intern args");
        let alias = crate::must_ok(t.intern(PNode::Alias { trait_: TR, name: tc::Name::of("Maker"), args }), "intern alias");
        assert_eq!(row(&t, alias, &[Region::Param(0)], 1), Ok(std::vec![FieldRegion::Lifetime(0), FieldRegion::Arg(0)]));
    }

    #[test]
    fn nested_union_with_explicit_drop_preserves_drop_lifetimes() {
        // Explicit `Drop` on a nested union must classify as `ConservativeDrop` and observe all
        // declared lifetimes, matching the root-level rule.
        let with_drop = classify_drop_node(false, false, true, true, 0, Some(true));
        assert_eq!(with_drop, DropNodeClass::ConservativeDrop);
        assert_eq!(drop_node_initial(with_drop, 2), (Some((true, 0)), 0b11));

        // Unknown `Drop` status on a nested union is also conservative.
        let unknown_drop = classify_drop_node(false, false, true, true, 0, None);
        assert_eq!(unknown_drop, DropNodeClass::ConservativeDrop);
        assert_eq!(drop_node_initial(unknown_drop, 1), (Some((true, 0)), 0b1));

        // Control: a plain union with no `Drop` impl skips fields and observes no lifetimes,
        // even when it declares >64 type/const generic parameters.
        let plain_union = classify_drop_node(false, false, true, true, 0, Some(false));
        assert_eq!(plain_union, DropNodeClass::PlainUnion);
        assert_eq!(drop_node_initial(plain_union, 2), (Some((false, 0)), 0));

        let wide_plain_union = classify_drop_node(false, false, true, true, 65, Some(false));
        assert_eq!(wide_plain_union, DropNodeClass::PlainUnion);
        assert_eq!(drop_node_initial(wide_plain_union, 2), (Some((false, 0)), 0));
    }
}
