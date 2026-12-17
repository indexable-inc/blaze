//! A trait fn's `impl Trait` (and an `async fn`'s future in a trait) as a synthetic associated
//! type of its trait: Rust's model. The Reference, "Impl trait", "`impl Trait` in traits"
//! (stable since 1.75): an impl's fn may write the same `impl Trait`, an `async fn`, or any type
//! meeting the bounds, and a call through that impl sees that type; through a generic `T: Tr`
//! only the trait's bounds are known. rustc lowers each return-position `impl Trait` of a trait
//! fn to an associated type `<Self as Tr>::{synthetic#i}` whose value in each impl is the type
//! at that place of the impl fn's return type, and whose DEFAULT, for a provided fn, is the
//! opaque type its default body defines (`rustc_ty_utils::assoc::associated_types_for_impl_
//! traits_in_associated_fn`, `associated_type_for_impl_trait_in_trait`).
//!
//! Here the trait fn's return type keeps the opaque `Opaque(o, ident)` at every use (borrowck,
//! regions and code read it unchanged); what changes is what the opaque REVEALS: its hidden type
//! is the projection `<Self as Tr<..>>::{o}` over the trait fn's generics ([`Synthetic::alias`]).
//! So an auto trait leaks through it as rustc's does:
//!
//! - a concrete receiver: the projection selects the impl, whose row ([`impl_assoc`]) is the type
//!   at the opaque's place of its fn's return type: the impl's own opaque (an `async fn`'s
//!   future, its body's coroutine), or a written type. `Send` then holds by that type. An impl
//!   that does not write the fn (a provided one) takes the trait's default: the opaque's
//!   [`Twin`], whose hidden type is what the default body gives `o`.
//! - a generic receiver: the projection is rigid, no impl answers it, and an auto trait of a
//!   rigid projection is not proved (E0277: rustc's "future cannot be sent between threads
//!   safely"), unless the trait fn wrote `+ Send`: the opaque's own bounds answer that first
//!   (blaze-solve structural.rs `assemble_auto`), with no reveal.
//!
//! A row is made for every opaque of the fn at a PLACE of its return type (the whole of it,
//! `-> Option<impl A>`, `-> (impl A, impl B)`): an impl's value is the type at the same place of
//! its fn's return type, found by walking both types together ([`impl_assoc`]). An impl whose
//! return type has another shape around that place (a projection or an alias written where the
//! trait wrote `Option<..>`) is refused by name, never guessed.
//!
//! Not yet (refused by name: opaque_auto.rs `HiddenFail::TraitFnInBounds`): an `impl Trait` in
//! the BOUNDS of another (`-> impl Iterator<Item = impl A>`): it has no place in the impl's type;
//! its value per impl is a projection of the outer place's value through the bound, which needs
//! the bound's arguments put in the impl's frame, not built.
//!
//! The rows are the world's answers (front2 world_items.rs `trait_def`, `impl_header`,
//! `assoc_generics`, `opaque_hidden`, `predicates`), derived from heads alone and made the same
//! way in every process, so each answer's digest is the same wherever it is asked (rule 25).

use crate::guarded::OwnedVec;
use blaze_typeck::dyn_compat::MemberShape;
use blaze_typeck::{AssocTyDef, ItemKey, List, Name, PClause, PNode, PTy, PTys};

use super::heads::{ImplHead, Store, TraitHead};

/// One synthetic associated type: an opaque at a place of a trait fn's return type.
#[derive(Clone, Copy, Debug)]
pub struct Synthetic {
    /// [`blaze_build::instance::rpitit_name`] hashes the opaque in a separate domain from written names.
    pub name: Name,
    /// The trait fn's opaque (its key, `keys::opaque_key`): the associated type's item, whose
    /// predicates are its bounds.
    pub opaque: ItemKey,
    /// The trait fn's name: the impl's fn of that name gives the value.
    pub fn_name: Name,
    /// The trait fn (its checker key): its return type is walked against an impl fn's.
    pub trait_fn: ItemKey,
    /// The trait fn's own type and const parameters: the associated type's own.
    pub own: u32,
    /// `<Self as Tr<..>>::{name}` with the opaque's own arguments (the trait fn's identity), in
    /// `Store::tys`: the opaque's hidden type.
    pub alias: PTy,
    /// A provided fn's: `Opaque(twin, ident)` ([`Twin`]), the associated type's default.
    pub default: Option<PTy>,
}

/// The opaque type that is a provided trait fn's synthetic associated type's default (rustc's
/// default-body opaque): its key is [`default_key`] of the fn's opaque `source`, filed in
/// `Store::rpitit_defaults`. It is not the trait fn's return type (that reveals the projection);
/// its hidden type is what the default body gives `source` (`Store::hidden`, filed under
/// `source`: [`filed_as`]), and its bounds are `source`'s with itself as `Self`.
pub struct Twin {
    pub source: ItemKey,
    /// The provided fn whose body defines `source`.
    pub owner: ItemKey,
    /// `source`'s bounds, `Opaque(source, ident)` replaced by `Opaque(twin, ident)`, in
    /// `Store::tys`.
    pub clauses: OwnedVec<'static, PClause>,
}

/// A trait's associated types with its synthetic ones after them (`TraitDef::assoc_types`), and
/// the synthetic ones.
pub struct TraitRows {
    pub assoc: OwnedVec<'static, AssocTyDef>,
    pub rows: OwnedVec<'static, Synthetic>,
}

/// What a row needs first.
#[derive(Clone, Copy, Debug)]
pub enum Need {
    /// The signature of this fn (checker key): the world wants it, then asks again.
    Fn(ItemKey),
    /// Refused, naming the item and why (rule 19).
    Refused(ItemKey, &'static str),
}

fn filing_error(item: ItemKey, error: super::rows::RowsError) -> Need {
    Need::Refused(item, match error {
        super::rows::RowsError::Full { .. } => "the synthetic associated type table is full",
        super::rows::RowsError::ReentrantInsert => "reentrant synthetic associated type insertion",
    })
}

/// The most type nodes one walk of a return type visits (rule 18): a signature's type is far
/// smaller.
const MOST_NODES: usize = 1 << 16;

/// The key of the [`Twin`] of a provided trait fn's opaque `opaque`: as `keys::opaque_key`, the
/// crate prefix kept (an opaque key's first eight bytes are its fn's), then 64 bits of a hash in
/// its own domain, so it is no fn's opaque and no library item.
pub fn default_key(opaque: ItemKey) -> ItemKey {
    let id = blaze_ids::ContentId::of("blaze-ladder front2 rpitit default key 1", &opaque.0.to_be_bytes());
    let mut first = opaque.0.to_be_bytes();
    for (dst, byte) in first.iter_mut().skip(8).zip(id.0.iter()) {
        *dst = *byte;
    }
    ItemKey(u128::from_be_bytes(first))
}

/// The opaque whose filed rows answer `k`: a [`Twin`]'s source, else `k` itself
/// (`Store::opaques` and `Store::hidden` hold the source only).
pub fn filed_as(store: &Store<'_>, k: ItemKey) -> ItemKey {
    store.rpitit_defaults.get(&k).map_or(k, |t| t.source)
}

/// Whether trait `head` declares a fn whose return type may be an `impl Trait` (an `async fn`, or
/// `-> impl Trait`): read from its head's member facts alone, so a trait without one costs no
/// member's signature.
pub fn may_have_rows(head: &TraitHead) -> bool {
    head.members.iter().any(|m| may_return_opaque(m.shape))
}

/// Whether a member of this shape may be a fn returning `impl Trait`: an `async fn`, one whose
/// facts say so (an `impl Trait` anywhere in its return type: front2 dyn_ty.rs `member`), and
/// every fn whose facts stopped before the return type (`where Self: Sized` reads no further,
/// an unread receiver is `Unread`): its signature then says.
fn may_return_opaque(shape: MemberShape) -> bool {
    match shape {
        MemberShape::Fn(f) => f.is_async || f.opaque_return || f.where_self_sized,
        MemberShape::Unread(_) => true,
        MemberShape::Const | MemberShape::Type { .. } => false,
    }
}

/// Trait `trait_`'s rows (its head `head`, its written associated types `assoc`), made once and
/// kept in `Store::rpitit_traits`; `None` when no fn of it returns an opaque. A trait fn whose
/// signature is not made yet is [`Need::Fn`]; one that was refused has no opaque at any use, so
/// it gives no row. A provided fn's rows carry their default ([`Twin`], filed here).
pub fn trait_rows<'s>(store: &'s Store<'_>, trait_: ItemKey, head: &TraitHead, assoc: &[AssocTyDef]) -> Result<Option<&'s TraitRows>, Need> {
    // A trait filed with no synthetic row (no fn returns an opaque) is filed too, so the scan
    // is made once.
    if let Some(r) = store.rpitit_traits.get(&trait_) {
        return Ok((!r.rows.is_empty()).then_some(r));
    }
    if !may_have_rows(head) {
        return Ok(None);
    }
    let alloc = store.tys.alloc();
    let view = store.tys.view();
    let mut rows: OwnedVec<'static, Synthetic> = OwnedVec::new_in(alloc);
    let mut placed = blaze_own::Vec::new_in(store.work_alloc());
    for m in head.members.iter() {
        if !may_return_opaque(m.shape) {
            continue;
        }
        // An `Unread` member may be no fn: then the trait's fns do not name it.
        let Some(&(_, fk)) = head.fns.iter().find(|&&(n, _)| n == m.name) else { continue };
        let Some(fh) = store.fns.get(&fk) else {
            if store.fn_gaps.contains_key(&fk) {
                continue;
            }
            return Err(Need::Fn(fk));
        };
        placed.clear();
        blaze_build::instance::rpitit_opaques(view, fh.output, &mut placed, store.work_alloc()).map_err(|why| Need::Refused(fk, why))?;
        for &(o, _, args) in placed.iter() {
            if store.opaques.get(&o).map(|&(owner, _)| owner) != Some(fk) {
                continue;
            }
            let name = blaze_build::instance::rpitit_name(o);
            let alias = store
                .tys
                .intern_shared(PNode::Alias { trait_, name, args })
                .map_err(|_| Need::Refused(fk, "the projection a trait fn's `impl Trait` reveals could not be put in the heads' type table"))?;
            let default = if fh.has_body { Some(twin(store, view, fk, o, args)?) } else { None };
            rows.push_in(Synthetic { name, opaque: o, fn_name: m.name, trait_fn: fk, own: fh.own, alias, default });
        }
    }
    let mut all: OwnedVec<'static, AssocTyDef> = OwnedVec::new_in(alloc);
    if !rows.is_empty() {
        all.extend_from_slice_in(assoc);
    }
    for s in rows.iter() {
        // A required fn's has no default: every impl's fn gives the value (an impl without the
        // fn is E0046, the checker's; its projection is the error type). A provided fn's
        // default is its body's opaque, taken by every impl that does not write the fn.
        all.push_in(AssocTyDef { name: s.name, item: s.opaque, default: s.default });
    }
    let filed = store
        .rpitit_traits
        .insert_absent(trait_, TraitRows { assoc: all, rows }).map_err(|error| filing_error(trait_, error))?
        .ok_or(Need::Refused(trait_, "the heads store kept no row of the trait's synthetic associated types it filed"))?;
    Ok((!filed.rows.is_empty()).then_some(filed))
}

/// The default of the provided trait fn `fk`'s opaque `o` (arguments `args`): `Opaque(twin,
/// args)`, its [`Twin`] filed once.
fn twin(store: &Store<'_>, view: PTys<'_>, fk: ItemKey, o: ItemKey, args: List) -> Result<PTy, Need> {
    const TABLE: &str = "the default of a provided trait fn's `impl Trait` could not be put in the heads' type table";
    let d = default_key(o);
    let me = store.tys.intern_shared(PNode::Opaque(d, args)).map_err(|_| Need::Refused(fk, TABLE))?;
    if store.rpitit_defaults.contains_key(&d) {
        return Ok(me);
    }
    let Some(p) = store.preds.get(&o) else {
        return Err(Need::Refused(fk, "its `impl Trait`'s bounds were not filed with its head, so the default's bounds are not known"));
    };
    if !p.conds.is_empty() {
        return Err(Need::Refused(fk, "its `impl Trait`'s bounds hold a `where const` condition, which the default's bounds do not carry"));
    }
    let mut clauses: OwnedVec<'static, PClause> = OwnedVec::with_capacity_in(p.clauses.len(), store.tys.alloc());
    let swap = |t: PTy| swap_self(store, view, t, o, args, me).map_err(|why| Need::Refused(fk, why));
    let swap_list = |l: List| -> Result<List, Need> {
        let tys = view.list(l).map_err(|_| Need::Refused(fk, TABLE))?;
        let mut new: OwnedVec<'static, PTy> = OwnedVec::with_capacity_in(tys.len(), store.work_alloc());
        for &t in tys {
            new.push_in(swap(t)?);
        }
        if new.as_slice() == tys {
            return Ok(l);
        }
        store.tys.intern_list_shared(&new).map_err(|_| Need::Refused(fk, TABLE))
    };
    for &c in p.clauses.iter() {
        clauses.push_in(match c {
            PClause::Trait { trait_, args } => PClause::Trait { trait_, args: swap_list(args)? },
            PClause::Projection { trait_, args, name, term } => PClause::Projection { trait_, args: swap_list(args)?, name, term: swap(term)? },
            PClause::Const { cond, args } => PClause::Const { cond, args: swap_list(args)? },
            PClause::ForFields { container, trait_, args } => PClause::ForFields { container: swap(container)?, trait_, args: swap_list(args)? },
            PClause::TypeOutlives { ty, region } => PClause::TypeOutlives { ty: swap(ty)?, region },
            PClause::RowLacks { row, field } => PClause::RowLacks { row: swap(row)?, field },
            c @ PClause::RegionOutlives { .. } => c,
        });
    }
    store.rpitit_defaults.insert_absent(d, Twin { source: o, owner: fk, clauses }).map_err(|error| filing_error(d, error))?;
    Ok(me)
}

/// `t`, or `me` where `t` is the opaque `Opaque(o, args)` itself (a bound's `Self`); refused
/// where `o` stands deeper in `t` (a written bound cannot name its own opaque, so none is
/// expected; a rebuild of the type around it is not made).
fn swap_self(store: &Store<'_>, view: PTys<'_>, t: PTy, o: ItemKey, args: List, me: PTy) -> Result<PTy, &'static str> {
    const PAST: &str = "its `impl Trait`'s bounds name a type past the heads' type table";
    if let PNode::Opaque(k, l) = view.node(t).map_err(|_| PAST)? {
        if k == o {
            return if l == args { Ok(me) } else { Err("its `impl Trait`'s bounds name that opaque with other arguments") };
        }
    }
    let mut work: OwnedVec<'static, PTy> = OwnedVec::new_in(store.work_alloc());
    work.push_in(t);
    let mut seen = 0usize;
    while let Some(x) = work.pop() {
        seen += 1;
        if seen > MOST_NODES {
            return Err("its `impl Trait`'s bounds have more type nodes than one walk visits (rule 18)");
        }
        let node = view.node(x).map_err(|_| PAST)?;
        if matches!(node, PNode::Opaque(k, _) if k == o) {
            return Err("its `impl Trait`'s bounds name that opaque below their `Self`");
        }
        view.children_of(node, &mut work).map_err(|_| PAST)?;
    }
    Ok(t)
}

/// Impl `impl_`'s (head `head`) associated types with one row per synthetic type of its trait
/// (`rows`): the value is the type at the opaque's place of the impl's fn of that name's return
/// type, over the impl's generics then the fn's own (as an associated type's value is). Made
/// once, in `Store::rpitit_impls`. An impl without the fn gives no row (the trait's default, or
/// E0046, the checker's); one whose fn's signature was refused is refused, naming the fn: its
/// projection has no value to give; so is one whose return type has another shape around the
/// place.
pub fn impl_assoc<'s>(store: &'s Store<'_>, impl_: ItemKey, head: &ImplHead, rows: &TraitRows) -> Result<&'s [(Name, PTy)], Need> {
    if let Some(v) = store.rpitit_impls.get(&impl_) {
        return Ok(v.as_slice());
    }
    let alloc = store.tys.alloc();
    let view = store.tys.view();
    let mut all: OwnedVec<'static, (Name, PTy)> = OwnedVec::new_in(alloc);
    all.extend_from_slice_in(&head.assoc);
    for s in rows.rows.iter() {
        let Some(&(_, f)) = head.fns.iter().find(|&&(n, _)| n == s.fn_name) else { continue };
        let Some(fh) = store.fns.get(&f) else {
            if store.fn_gaps.contains_key(&f) {
                return Err(Need::Refused(f, "its signature was refused, so the value it gives its trait fn's `impl Trait` is not known"));
            }
            return Err(Need::Fn(f));
        };
        // Made by `trait_rows` before the row was.
        let Some(tf) = store.fns.get(&s.trait_fn) else { return Err(Need::Fn(s.trait_fn)) };
        let value = blaze_build::instance::rpitit_place(view, tf.output, view, fh.output, s.opaque, store.work_alloc())
            .map_err(|why| Need::Refused(f, why))?;
        all.push_in((s.name, value));
    }
    store
        .rpitit_impls
        .insert_absent(impl_, all).map_err(|error| filing_error(impl_, error))?
        .map(|v| v.as_slice())
        .ok_or(Need::Refused(impl_, "the heads store kept no row of the impl's synthetic associated types it filed"))
}

/// The hidden type of opaque `opaque` when it is at a place of a trait fn's return type of a
/// trait with rows: its [`Synthetic::alias`]. `None`: not such an opaque (its owner is no trait
/// fn, it stands in another's bounds, or `rows` is `None`).
pub fn hidden_of(rows: Option<&TraitRows>, opaque: ItemKey) -> Option<PTy> {
    rows?.rows.iter().find(|s| s.opaque == opaque).map(|s| s.alias)
}
