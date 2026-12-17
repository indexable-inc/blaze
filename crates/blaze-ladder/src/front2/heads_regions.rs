//! The region columns of a head's clauses, an ADT's fields, an impl's header and an opaque
//! type's captures (D148, docs/plan/design/flow.md "Lifetimes are produced once and carried
//! beside the types"; piece L1b). The fn signature's own column is types.rs's and heads.rs's
//! (piece L1a); this file fills the rest of a [`HeadRegions`]: `clauses`, `outlives`,
//! `fields`, `impl_header`, `impl_assoc` (each `type X = U;` value of an impl) and
//! `opaque_captures`.
//!
//! The one home of counting, laying and numbering is blaze-typeck regions.rs; nothing here
//! counts a type's slots another way. A written type's slots come from the head lowering's
//! walk that interned it ([`Written`], L1a's `RegionSink`), in exactly the order
//! `regions::each_slot_node` walks; what this file adds is what the lifetimes NAME: a clause's
//! `for<..>` variables (`Late { binder: 0, var }`), the item's parameters (`Param(i)` by the
//! [`Scope`], declaration order), `'static`, and what an elided lifetime is where elision has a
//! rule (an impl header's fresh parameters, `Fn(..)` sugar's late inputs and its output).
//! Where none applies the language's error is a typed [`RegionsRefusal`] (E0106, E0261, E0637,
//! E0107), never a guess (rule 3).
//!
//! A clause's column is laid over the clause as one portable node: `T: Tr<A..>` over
//! `ExTrait(Tr, [T, A..])` (the trait's own lifetime arguments, then each argument's slots),
//! `<X as Tr>::N == U` over `ExProj { Tr, N, [X, A..], U }`, `T: 'r` over `T`. `'a: 'b` and a
//! `where const` have no type to lay: the first is in [`HeadRegions::outlives`] only.
//!
//! Binders. A clause's own variables (its where predicate's `for<..>`, then its bound's, then
//! one per elided input of `Fn(..)` sugar) are `Late { binder: 0, var }` and are counted in
//! `ClauseRegions::binders`; a binder inside the clause's types (a fn pointer's) is numbered
//! after it: each written type's inner binders, as the sink numbers them from 0 within that
//! type, are shifted past every binder before them in the column ([`St::next_binder`]).

use blaze_zir::body::{ZirBodyView, form as lf, head};
use crate::guarded::OwnedVec;
use blaze_own::{Alloc};
use blaze_surface::{Edition, Range};
use blaze_typeck::region_facts::{ClauseRegions, HeadRegions, Outlives};
use blaze_typeck::regions::{Arity, LifetimeParams, Region, RegionCol, RegionError, each_slot_node, region_arity, slots as slot_count};
use blaze_typeck::{ItemKey, List, PClause, PNode, PTy, PTys, PortableTys};

use super::preds::Preds;
use super::types::{NotLaidWhy, RegionRefusal, is_binder};

/// The allocator a head's regions are kept in: the store's.
type Mem = Alloc<'static>;

/// The most type nodes [`captures`] walks in one opaque type's bounds (rule 18).
const MOST_CAPTURE_STEPS: u32 = 4096;

// ---------------------------------------------------------------------------------------------
// What a clause was written as (recorded by preds.rs beside each clause).

/// The `for<..>` lists a clause is written under (each rows of [`lf::GenericParam`], lifetimes
/// only: preds.rs `lifetimes_only` refuses the rest): a where predicate's, then its bound's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binders {
    pub outer: lf::List,
    pub inner: lf::List,
}

impl Binders {
    /// No `for<..>`.
    pub const NONE: Binders = Binders { outer: List::EMPTY, inner: List::EMPTY };

    /// A where predicate's `for<..>`.
    pub fn outer(outer: lf::List) -> Binders {
        Binders { outer, inner: List::EMPTY }
    }

    /// These binders with a bound's own `for<..>` added: one bound under one where predicate
    /// has two lists at most. A third (a `for<..>` on an associated type bound nested in a
    /// bound that has one) is refused by name.
    pub fn with(self, bound: lf::List) -> Result<Binders, RegionsRefusal> {
        if bound.len == 0 {
            return Ok(self);
        }
        if self.inner.len == 0 {
            return Ok(Binders { outer: self.outer, inner: bound });
        }
        Err(RegionsRefusal::Unsupported { what: "a `for<..>` on an associated type bound inside a bound that has its own `for<..>`", at: Range::new(0, 0) })
    }
}

/// The `Self` of a clause, as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum On {
    /// A type written in the item's text: a where predicate's bounded type.
    Written(lf::TypeId),
    /// A type the lowering made with no text of its own: a type parameter, `Self`, an
    /// anonymous `impl Trait` parameter, the item's own opaque or associated type. Its column
    /// is empty, or the head's own ([`Cx::made`]); any other is refused by name.
    Made,
    /// `<Self as Owner>::Name` of the `Name: Bounds` written in the bound whose trait clause is
    /// clause `of`; `gat` the lifetime arguments written on `Name` (`Name<'a>: B`).
    Nested { of: u32, gat: lf::List },
}

/// What one clause of [`Preds::clauses`] was written as: what its column is laid from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Src {
    /// The trait clause of the trait bound whose path type is `bound`, on `on`.
    Trait { on: On, bound: lf::TypeId, binders: Binders },
    /// The projection of a `Name = T` (or `Fn(..) -> T`'s `Output`) of the bound whose trait
    /// clause is clause `of`: `term` the written type (`None`: the `()` of `Fn(..)` with no
    /// `->`), `gat` the lifetime arguments written on `Name`.
    Binding { of: u32, term: Option<lf::TypeId>, gat: lf::List },
    /// `on: 'lifetime`.
    TypeOutlives { on: On, lifetime: lf::NameIdx, binders: Binders },
    /// `'long: 'short`.
    RegionOutlives { long: lf::NameIdx, short: lf::NameIdx },
    /// A clause made from others with no text of its own (an implied `Sized`, a trait alias's
    /// expansion, a generic associated type binding with type arguments, a `where const`): its
    /// column is empty, and one whose types carry lifetimes is refused by name.
    Derived,
    /// The container's clause `nth` (an impl's, a trait's), inherited by a member: its column
    /// is the container's (the member's numbering puts the container's lifetimes first).
    Inherited { nth: u32 },
}

// ---------------------------------------------------------------------------------------------
// Refusals.

/// Why a head's regions were refused: the language's error by its code, or a construct by name
/// (rule 19). The caller names the item (types.rs `Why::Regions`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionsRefusal {
    /// E0106: a lifetime is elided where no elision rule gives one (a field's `&T`, `Fn(&A,
    /// &B) -> &C`, a bound on a trait with lifetime parameters written with none).
    Missing { at: Range },
    /// E0261: a lifetime no parameter, binder or `'static` declares.
    Undeclared { at: Range },
    /// E0637: `'_` or `&` with no lifetime where a name is required (a bound, a where clause).
    NotHere { at: Range },
    /// E0107: a trait path written with `got` lifetime arguments where it takes `want`.
    LifetimeArgs { at: Range, want: u32, got: u32 },
    /// Clause `nth` was made with no text of its own and its types carry lifetimes this head
    /// does not know (a trait alias's expansion, a defaulted argument, a GAT binding).
    Derived { nth: u32 },
    /// An impl header's defaulted trait argument whose type carries lifetimes.
    HeaderDefault { at: Range },
    /// Clause `nth`'s written arguments do not line up with its list (a producer's bug).
    Unaligned { nth: u32 },
    /// The producer's clause sources are out of step with its clauses (a producer's bug).
    Sources { clauses: u32, sources: u32 },
    /// A member's inherited clause `nth` that its container's regions hold no column of.
    Inherited { nth: u32 },
    /// An ADT's fields not in strict (variant, field) order (a producer's bug).
    FieldOrder { variant: u32, field: u32 },
    /// A construct this producer does not take yet, by its Rust name.
    Unsupported { what: &'static str, at: Range },
    /// The lowered text could not be read: what was being read.
    Text { what: &'static str },
    /// Counting, laying or numbering (blaze-typeck regions.rs).
    Region(RegionError),
    /// The type table is full.
    Table,
    /// A written type's slot names inner binder `binder` of a type with `binders` binder nodes:
    /// the walk's numbering and the column's disagree (a producer's bug).
    InnerBinder { binder: u32, binders: u32 },
    /// The head lowering's walk laid no slots for a written type this producer reads (types.rs
    /// `RegionSink`'s refusal, or the type was not walked).
    Walk(RegionRefusal),
    /// Where the head lowering's numbering (L1a's, heads.rs) and this file's meet, they
    /// disagree (a producer's bug): `what` names the place.
    Disagree { what: &'static str },
    /// E0201: an impl defines the associated type `name` twice.
    AssocTwice { name: blaze_typeck::Name },
    /// E0496: the lifetime declared at `at` (this item's generics, a GAT's, or a `for<..>`
    /// binder) has the name of one already in scope there, declared at `outer`. The Reference,
    /// "Generic parameters": a lifetime parameter "may not shadow" one in scope; rustc reports
    /// "lifetime name `'a` shadows a lifetime name that is already in scope". Refused, never
    /// read as either declaration.
    Shadowed { at: Range, outer: DeclaredAt },
}

/// Where a lifetime name of a [`Scope`] or a `for<..>` binder is declared: the second place
/// [`RegionsRefusal::Shadowed`] names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclaredAt {
    /// In the item's own text (its generics, an outer `for<..>`), at this item-relative range.
    Here(Range),
    /// In its container's text (the impl's or trait's generics), at this range relative to the
    /// container's text; `None` for a scope restored from the container's filed group
    /// ([`Scope::container`]), which keeps names and not ranges. `param`: which of the
    /// container's lifetime parameters it is, in declaration order (`None` for a name the
    /// container's scope holds that is no parameter of it).
    Container { at: Option<Range>, param: Option<u32> },
}

impl DeclaredAt {
    /// The same declaration, region `r`, seen from an item inside the one whose scope recorded
    /// it.
    fn from_inside(self, r: Region) -> DeclaredAt {
        match self {
            DeclaredAt::Here(at) => DeclaredAt::Container { at: Some(at), param: if let Region::Param(i) = r { Some(i) } else { None } },
            c @ DeclaredAt::Container { .. } => c,
        }
    }
}

impl From<RegionError> for RegionsRefusal {
    fn from(e: RegionError) -> RegionsRefusal {
        RegionsRefusal::Region(e)
    }
}

impl core::fmt::Display for RegionsRefusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RegionsRefusal::Missing { at } => write!(f, "missing lifetime specifier at {at:?} (E0106; D148)"),
            RegionsRefusal::Undeclared { at } => write!(f, "use of an undeclared lifetime name at {at:?} (E0261; D148)"),
            RegionsRefusal::NotHere { at } => write!(f, "`'_` or `&` without a lifetime name cannot be used here, at {at:?} (E0637; D148)"),
            RegionsRefusal::LifetimeArgs { at, want, got } => {
                write!(f, "a trait path written with {got} lifetime arguments where it takes {want}, at {at:?} (E0107; D148)")
            }
            RegionsRefusal::Derived { nth } => {
                write!(f, "clause {nth} was made from other clauses and its types carry lifetimes this head does not know (D148)")
            }
            RegionsRefusal::HeaderDefault { at } => write!(f, "an impl header's defaulted trait argument carries lifetimes, at {at:?} (D148)"),
            RegionsRefusal::Unaligned { nth } => write!(f, "clause {nth}'s written arguments do not line up with its list (D148, a producer's bug)"),
            RegionsRefusal::Sources { clauses, sources } => {
                write!(f, "{clauses} clauses with {sources} sources: the producer's lists are out of step (D148, a producer's bug)")
            }
            RegionsRefusal::Inherited { nth } => write!(f, "inherited clause {nth} has no column in the container's regions (D148)"),
            RegionsRefusal::FieldOrder { variant, field } => {
                write!(f, "field {field} of variant {variant} is not in (variant, field) order (D148, a producer's bug)")
            }
            RegionsRefusal::Unsupported { what, at } => write!(f, "{what} at {at:?}: not taken by the region producer yet (D148)"),
            RegionsRefusal::Text { what } => write!(f, "the lowered text could not be read: {what} (D148)"),
            RegionsRefusal::Region(e) => write!(f, "{e}"),
            RegionsRefusal::Table => f.write_str("the type table is full (D148)"),
            RegionsRefusal::InnerBinder { binder, binders } => {
                write!(f, "a written type's slot names inner binder {binder} of a type with {binders} binder nodes (D148, a producer's bug)")
            }
            RegionsRefusal::Walk(why) => write!(f, "a written type's slots were not laid by the head's walk: {why} (D148)"),
            RegionsRefusal::Disagree { what } => write!(f, "the head's two region numberings disagree at {what} (D148, a producer's bug)"),
            RegionsRefusal::AssocTwice { name } => write!(f, "the associated type {name:?} is defined twice in one impl (E0201; D148)"),
            RegionsRefusal::Shadowed { at, outer } => {
                write!(f, "the lifetime declared at {at:?} shadows a lifetime name that is already in scope, declared ")?;
                match outer {
                    DeclaredAt::Here(r) => write!(f, "at {r:?} of this item")?,
                    DeclaredAt::Container { at, param } => {
                        match at {
                            Some(r) => write!(f, "at {r:?} of its impl or trait")?,
                            None => f.write_str("by its impl or trait")?,
                        }
                        if let Some(i) = param {
                            write!(f, " (its lifetime parameter {i})")?;
                        }
                    }
                }
                f.write_str(" (E0496)")
            }
        }
    }
}

fn read<T, E>(r: Result<T, E>, what: &'static str) -> Result<T, RegionsRefusal> {
    r.map_err(|_| RegionsRefusal::Text { what })
}

fn name_site(v: &ZirBodyView<'_>, n: lf::NameIdx) -> Result<Range, RegionsRefusal> {
    let r = read(v.name_range(n), "a lifetime's range")?;
    read(v.site(r), "a lifetime's range")
}

fn type_site(v: &ZirBodyView<'_>, t: lf::TypeId) -> Result<Range, RegionsRefusal> {
    let r = read(v.type_range(t), "a type's range")?;
    read(v.site(r), "a type's range")
}

fn index(i: usize) -> Result<u32, RegionsRefusal> {
    u32::try_from(i).map_err(|_| RegionsRefusal::Region(RegionError::LifetimePast { index: u32::MAX, count: u32::MAX }))
}

// ---------------------------------------------------------------------------------------------
// Names.

/// The lifetimes an item's clauses and types name: the container's, then the item's own in
/// declaration order (`regions::Numbering`'s first two groups), each its `Param`.
#[derive(Clone, Debug)]
pub struct Scope {
    /// (the name's hash, as `ZirBodyView::name` gives it, its region, where it is declared),
    /// innermost last.
    names: OwnedVec<'static, (u64, Region, DeclaredAt)>,
    /// The `Param`s numbered so far: the container's and the item's own.
    params: u32,
    /// What `'_` names here: `None` where a name is required (a where clause, a generic
    /// parameter's bound: E0637, refused softly by name); the output rule's answer in a return
    /// opaque's bounds (`-> impl Trait + '_`, heads.rs `output_elided`), or why it gives none.
    elided: Option<Result<Region, RegionRefusal>>,
}

impl Scope {
    /// No lifetime in scope.
    pub fn new_in(alloc: Mem) -> Scope {
        Scope { names: OwnedVec::new_in(alloc), params: 0, elided: None }
    }

    /// A copy of this scope in `alloc`.
    pub fn clone_in(&self, alloc: Mem) -> Scope {
        Scope { names: self.names.clone_into_in(alloc), params: self.params, elided: self.elided }
    }

    /// This scope, with `'_` naming `elided` (the position's elision rule's answer, or why
    /// it has none): a return opaque's bounds' scope.
    pub fn with_elided(&self, elided: Result<Region, RegionRefusal>) -> Scope {
        let mut s = self.clone_in(self.alloc());
        s.elided = Some(elided);
        s
    }

    /// `container`'s names (none for a free item), then the item's own lifetime parameters of
    /// `v` (its GENERICS) numbered from `base` in declaration order. `base` is the container's
    /// lifetime count: an impl's own and its header's elided ones (the impl's
    /// `HeadRegions::params.count()`), a trait's own. An own lifetime named as one of the
    /// container's is E0496 ([`RegionsRefusal::Shadowed`]): `impl<'a> L<'a> { fn f<'a>() }`
    /// was read as the impl's `'a` before.
    pub fn item(v: &ZirBodyView<'_>, container: Option<&Scope>, base: u32, alloc: Mem) -> Result<Scope, RegionsRefusal> {
        let mut s = match container {
            Some(c) => c.inside(alloc),
            None => Scope::new_in(alloc),
        };
        let outer = s.names.len();
        s.params = base;
        for &n in read(v.rows(v.list(head::GENERICS)), "an item's generics")? {
            if let lf::GenericParam::Lifetime { name, .. } = read(lf::GenericParam::decode(n), "a generic parameter")? {
                let h = read(v.name(name), "a lifetime's name")?;
                let at = name_site(v, name)?;
                s.refuse_shadow(h, at, outer)?;
                s.names.push_in((h, Region::Param(s.params), DeclaredAt::Here(at)));
                s.params = s.params.checked_add(1).ok_or(RegionError::LifetimePast { index: u32::MAX, count: u32::MAX })?;
            }
        }
        Ok(s)
    }

    /// This scope extended with a GAT's own lifetime parameters of `v` (its GENERICS), each
    /// mapped to `Region::Late { binder: u32::MAX, var: j }` so `impl_assoc` can lay GAT values
    /// without altering the impl's own `Param` count. A GAT lifetime named as one of the
    /// container's is E0496 (`impl<'a> Tr for S<'a> { type X<'a> = .. }`).
    pub fn with_gat_lifetimes(&self, v: &ZirBodyView<'_>, alloc: Mem) -> Result<Scope, RegionsRefusal> {
        let mut s = self.inside(alloc);
        let outer = s.names.len();
        let mut gat = 0u32;
        for &n in read(v.rows(v.list(head::GENERICS)), "a GAT's generics")? {
            if let lf::GenericParam::Lifetime { name, .. } = read(lf::GenericParam::decode(n), "a GAT generic parameter")? {
                let h = read(v.name(name), "a GAT lifetime's name")?;
                let at = name_site(v, name)?;
                s.refuse_shadow(h, at, outer)?;
                s.names.push_in((h, Region::Late { binder: u32::MAX, var: gat }, DeclaredAt::Here(at)));
                gat = gat.checked_add(1).ok_or(RegionError::LifetimePast { index: u32::MAX, count: u32::MAX })?;
            }
        }
        Ok(s)
    }

    /// A copy of this scope for an item inside the one it is of (a member of an impl or trait):
    /// each name's declaration is its container's.
    fn inside(&self, alloc: Mem) -> Scope {
        let mut s = self.clone_in(alloc);
        for e in s.names.iter_mut() {
            e.2 = e.2.from_inside(e.1);
        }
        s
    }

    /// E0496 when `name`, declared at `at`, is one of the first `outer` names (the scope it
    /// is declared inside). A name repeated within one list is another error (E0403), not
    /// this one, and is not looked for here.
    fn refuse_shadow(&self, name: u64, at: Range, outer: usize) -> Result<(), RegionsRefusal> {
        match self.names.as_slice().get(..outer).and_then(|o| o.iter().rev().find(|e| e.0 == name)) {
            Some(e) => Err(RegionsRefusal::Shadowed { at, outer: e.2 }),
            None => Ok(()),
        }
    }

    /// Where `name` is declared, if this scope has it.
    fn declared(&self, name: u64) -> Option<DeclaredAt> {
        self.names.iter().rev().find(|e| e.0 == name).map(|e| e.2)
    }

    /// A container's scope from its filed group (heads.rs `ContainerRegions`): `names[i]` (a
    /// declared lifetime's hash, declaration order) is `Param(i)`, and `params` counts its
    /// declared and its header's elided lifetimes. More names than `params` is the producer's
    /// bug, refused.
    pub fn container(names: &[blaze_typeck::Name], params: u32, alloc: Mem) -> Result<Scope, RegionsRefusal> {
        let n = index(names.len())?;
        if n > params {
            return Err(RegionError::LifetimePast { index: n, count: params }.into());
        }
        let mut s = Scope { names: OwnedVec::with_capacity_in(names.len(), alloc), params, elided: None };
        for (i, &h) in names.iter().enumerate() {
            let i = index(i)?;
            s.names.push_in((h.0, Region::Param(i), DeclaredAt::Container { at: None, param: Some(i) }));
        }
        Ok(s)
    }

    /// The number of `Param`s the scope numbers.
    pub fn params(&self) -> u32 {
        self.params
    }

    /// The allocator the scope is kept in.
    pub fn alloc(&self) -> Mem {
        *self.names.allocator()
    }

    fn find(&self, name: u64) -> Option<Region> {
        self.names.iter().rev().find(|e| e.0 == name).map(|e| e.1)
    }
}

/// A clause's own binder: its `for<..>` names, then the variables elision made (`Fn(..)`
/// sugar's elided inputs), each `Late { binder: 0, var }`.
#[derive(Clone, Debug)]
struct ClauseBinder {
    names: OwnedVec<'static, u64>,
    vars: u32,
}

impl ClauseBinder {
    fn none(alloc: Mem) -> ClauseBinder {
        ClauseBinder { names: OwnedVec::new_in(alloc), vars: 0 }
    }

    fn clone_in(&self, alloc: Mem) -> ClauseBinder {
        ClauseBinder { names: self.names.clone_into_in(alloc), vars: self.vars }
    }

    /// The binder of a clause written under `b`, inside `scope`. A `for<'a>` naming a lifetime
    /// of `scope`, or the bound's `for<'a>` naming one of its where predicate's, is E0496
    /// (`fn f<'a>() where for<'a> &'a u8: Tr` was read as the binder's `'a` before, silently).
    fn of(v: &ZirBodyView<'_>, scope: &Scope, b: Binders, alloc: Mem) -> Result<ClauseBinder, RegionsRefusal> {
        let mut names = OwnedVec::new_in(alloc);
        let mut outer_at: OwnedVec<'static, Range> = OwnedVec::new_in(alloc);
        for (k, list) in [b.outer, b.inner].into_iter().enumerate() {
            let outer_len = names.len();
            for &n in read(v.rows(list), "a `for<..>` binder")? {
                match read(lf::GenericParam::decode(n), "a `for<..>` binder's parameter")? {
                    lf::GenericParam::Lifetime { name, .. } => {
                        let h = read(v.name(name), "a binder's lifetime name")?;
                        let at = name_site(v, name)?;
                        if let Some(outer) = scope.declared(h) {
                            return Err(RegionsRefusal::Shadowed { at, outer });
                        }
                        // The bound's list inside the where predicate's.
                        if k == 1 {
                            if let Some(i) = names.as_slice().get(..outer_len).and_then(|o| o.iter().position(|&x| x == h)) {
                                if let Some(&o) = outer_at.as_slice().get(i) {
                                    return Err(RegionsRefusal::Shadowed { at, outer: DeclaredAt::Here(o) });
                                }
                            }
                        }
                        names.push_in(h);
                        outer_at.push_in(at);
                    }
                    lf::GenericParam::Type { .. } | lf::GenericParam::Const { .. } => {
                        return Err(RegionsRefusal::Unsupported { what: "a type or const in a `for<..>` binder (non-lifetime binders)", at: Range::new(0, 0) });
                    }
                }
            }
        }
        let vars = index(names.len())?;
        Ok(ClauseBinder { names, vars })
    }

    fn find(&self, name: u64) -> Option<Region> {
        let i = self.names.iter().position(|&n| n == name)?;
        u32::try_from(i).ok().map(|var| Region::Late { binder: 0, var })
    }

    fn fresh(&mut self) -> Result<Region, RegionsRefusal> {
        let var = self.vars;
        self.vars = var.checked_add(1).ok_or(RegionError::LifetimePast { index: u32::MAX, count: u32::MAX })?;
        Ok(Region::Late { binder: 0, var })
    }
}

/// What a written lifetime name is.
enum Named {
    Is(Region),
    /// `'_`: what it is depends on where it is written.
    Underscore(Range),
}

fn named(v: &ZirBodyView<'_>, scope: &Scope, b: &ClauseBinder, n: lf::NameIdx) -> Result<Named, RegionsRefusal> {
    let text = read(v.name_text(n), "a lifetime's text")?;
    if text == "'static" {
        return Ok(Named::Is(Region::Static));
    }
    if text == "'_" {
        return match scope.elided {
            Some(Ok(r)) => Ok(Named::Is(r)),
            Some(Err(why)) => Err(RegionsRefusal::Walk(why)),
            None => Ok(Named::Underscore(name_site(v, n)?)),
        };
    }
    let h = read(v.name(n), "a lifetime's name")?;
    if let Some(r) = b.find(h).or_else(|| scope.find(h)) {
        return Ok(Named::Is(r));
    }
    Err(RegionsRefusal::Undeclared { at: name_site(v, n)? })
}

/// The region a lifetime written in a clause names (`T: 'a`, `'a: 'b`, under `binders`): a
/// variable of the clause's binder, a parameter of `scope`, or `'static`. `'_` is E0637 there.
/// What preds.rs puts in `PClause::TypeOutlives` and `RegionOutlives`.
pub fn lifetime(v: &ZirBodyView<'_>, scope: &Scope, binders: Binders, n: lf::NameIdx) -> Result<Region, RegionsRefusal> {
    let b = ClauseBinder::of(v, scope, binders, scope.alloc())?;
    match named(v, scope, &b, n)? {
        Named::Is(r) => Ok(r),
        Named::Underscore(at) => Err(RegionsRefusal::NotHere { at }),
    }
}

/// The written term and the lifetime arguments written on the name of each `Name = T` the
/// segment `seg` writes, in the order preds.rs `segment_args` gives its bindings: `Fn(..) ->
/// T`'s output only, or each `Name = T` whose arguments are lifetimes only (a binding with type
/// arguments is gat.rs's, made as a [`Src::Derived`] clause).
pub fn binding_terms(v: &ZirBodyView<'_>, seg: &lf::Segment, alloc: Mem) -> Result<OwnedVec<'static, (Option<lf::TypeId>, lf::List)>, RegionsRefusal> {
    let mut out = OwnedVec::new_in(alloc);
    if seg.parenthesized {
        out.push_in((seg.ty, List::EMPTY));
        return Ok(out);
    }
    if !seg.has_args {
        return Ok(out);
    }
    for &n in read(v.rows(seg.args), "a segment's arguments")? {
        if let lf::GenericArg::AssocType { args, ty, .. } = read(lf::GenericArg::decode(n), "a generic argument")? {
            if lifetimes_only(v, args)? {
                out.push_in((Some(ty), args));
            }
        }
    }
    Ok(out)
}

/// The lifetime arguments written on the name of each `Name: Bounds` the segment writes, in
/// the order preds.rs `segment_args` gives them (those whose arguments are lifetimes only).
pub fn nested_gats(v: &ZirBodyView<'_>, seg: &lf::Segment, alloc: Mem) -> Result<OwnedVec<'static, lf::List>, RegionsRefusal> {
    let mut out = OwnedVec::new_in(alloc);
    if seg.parenthesized || !seg.has_args {
        return Ok(out);
    }
    for &n in read(v.rows(seg.args), "a segment's arguments")? {
        if let lf::GenericArg::AssocBound { args, .. } = read(lf::GenericArg::decode(n), "a generic argument")? {
            if lifetimes_only(v, args)? {
                out.push_in(args);
            }
        }
    }
    Ok(out)
}

fn lifetimes_only(v: &ZirBodyView<'_>, args: lf::List) -> Result<bool, RegionsRefusal> {
    for &n in read(v.rows(args), "generic arguments")? {
        if !matches!(read(lf::GenericArg::decode(n), "a generic argument")?, lf::GenericArg::Lifetime(_)) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn last_segment(v: &ZirBodyView<'_>, path: lf::TypeId) -> Result<lf::Segment, RegionsRefusal> {
    let lf::TypeRef::Path(p) = read(v.ty(path), "a bound's type")? else {
        return Err(RegionsRefusal::Unsupported { what: "a bound that is no path", at: type_site(v, path)? });
    };
    let path_ref = read(v.path(p), "a bound's path")?;
    let segs = read(v.segments(path_ref), "a bound's segments")?;
    let Some(&last) = segs.last() else {
        return Err(RegionsRefusal::Unsupported { what: "a bound's path with no segment (a lang item's)", at: type_site(v, path)? });
    };
    read(lf::Segment::decode(last), "a bound's segment")
}

// ---------------------------------------------------------------------------------------------
// The seam to the head lowering's walk (L1a's `RegionSink`).

/// What the head lowering wrote at one region slot of a type it made from text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// A lifetime written by a name other than `'static` and `'_`, `name` its hash
    /// (`ZirBodyView::name`, blaze-typeck's `Name.0`; L1a's `SlotKind::Named`): what it names is this
    /// file's.
    Named { name: u64, at: Range },
    /// A slot no lifetime is written at, or `'_` (`&T`, `&'_ T`, `Foo` of `struct Foo<'a>`),
    /// at `at`: elision's.
    Elided(Range),
    /// A variable of a binder inside the type (a fn pointer's `for<..>` or its elided input):
    /// `Late { binder, var }`, `binder` counted from 0 within this type.
    Inner(Region),
    /// The same region as this type's slot `index` (before this one): a trait object's default
    /// lifetime bound under a reference or a bounded ADT parameter (`&'a dyn Tr` is
    /// `&'a (dyn Tr + 'a)`).
    SameAs(u32),
    /// `'static` with no name written: a trait object's default bound elsewhere.
    Static,
}

/// The head lowering's slots of the types it made from text (L1a's `RegionSink`, kept per head
/// while the head is lowered).
pub trait Written {
    /// The slots of the type written at `t` in `v`, which the lowering made into `made`: exactly
    /// one per region slot of `made`, in `regions::each_slot_node` order (an alias expanded, a
    /// default filled in, as the type was made).
    fn slots(&self, v: &ZirBodyView<'_>, t: lf::TypeId, made: PTy, out: &mut OwnedVec<'static, Slot>) -> Result<(), RegionsRefusal>;
}

/// The [`Written`] of one head over L1a's walk: each written type a producer here reads,
/// walked by `Builder::ty_regions` with a sink of its own (types.rs [`RegionSink`]), its one
/// fragment kept in this file's terms. Kept per head and per view (`lf::TypeId`s of two views
/// are not comparable).
///
/// The two numberings meet here. The sink's: a slot's `Late` binder is its binding node's
/// pre-order index among the made type's binder nodes, from 0 (types.rs `SlotKind::Late`),
/// which is what [`Slot::Inner`] takes; an elided lifetime is an id the sink gives a site,
/// which [`Slot::Elided`] takes as the site, a second slot of one id ([`Slot::SameAs`]) the
/// first's region. A slot of no meaning here (`Bound`, a variable of an object not yet placed;
/// `Given` a bound variable) is refused by name, never mapped by a guess.
pub struct Laid {
    /// (the written type, what the walk made of it, its slots in `slots` or why none).
    rows: OwnedVec<'static, (lf::TypeId, Option<PTy>, Result<(u32, u32), RegionRefusal>)>,
    slots: OwnedVec<'static, Slot>,
    /// Why the head's written types could not all be listed ([`written_types`] refused one):
    /// a type not laid is then refused with this, by name, when a producer reads it.
    unlisted: Option<RegionsRefusal>,
}

impl Laid {
    pub fn new_in(alloc: Mem) -> Laid {
        Laid { rows: OwnedVec::new_in(alloc), slots: OwnedVec::new_in(alloc), unlisted: None }
    }

    /// The written types were listed only in part, for `why`: every type not laid is refused
    /// with it (the first listing's refusal is kept).
    pub fn unlisted(&mut self, why: RegionsRefusal) {
        self.unlisted.get_or_insert(why);
    }

    /// Whether `t` is laid (or refused) already.
    pub fn has(&self, t: lf::TypeId) -> bool {
        self.rows.iter().any(|r| r.0 == t)
    }

    /// `t`, made into `made` by a walk whose sink is `sink` (fresh for this type: its top
    /// fragment is `t`'s).
    pub fn add(&mut self, t: lf::TypeId, made: PTy, sink: &super::types::RegionSink<'_>) -> Result<(), RegionsRefusal> {
        use super::types::SlotKind;
        if let Some(why) = sink.refused() {
            self.rows.push_in((t, Some(made), Err(why)));
            return Ok(());
        }
        let Some(&f) = sink.frags().last() else {
            self.rows.push_in((t, Some(made), Err(RegionRefusal::not_laid(NotLaidWhy::Stack, Range::new(0, 0)))));
            return Ok(());
        };
        if sink.frags().len() != 1 {
            self.rows.push_in((t, Some(made), Err(RegionRefusal::not_laid(NotLaidWhy::Stack, Range::new(0, 0)))));
            return Ok(());
        }
        let saved = self.slots.len();
        let start = index(saved)?;
        let laid = sink.slots_of(f);
        // Each elided id's first slot, within this type.
        let mut first: OwnedVec<'static, (u32, u32)> = OwnedVec::new_in(*self.slots.allocator());
        let mut refusal = None;
        for (i, s) in laid.iter().enumerate() {
            let i = index(i)?;
            let slot = match s.kind {
                SlotKind::Static => Slot::Static,
                SlotKind::Named(n, at) => Slot::Named { name: n.0, at },
                SlotKind::Elided(id) => match first.iter().find(|e| e.0 == id) {
                    Some(&(_, j)) => Slot::SameAs(j),
                    None => {
                        first.push_in((id, i));
                        match sink.elided_at(id) {
                            Some(at) => Slot::Elided(at),
                            None => {
                                refusal = Some(RegionRefusal::not_laid(NotLaidWhy::ElidedOutput, Range::new(0, 0)));
                                break;
                            }
                        }
                    }
                },
                SlotKind::Late { binder, var } => Slot::Inner(Region::Late { binder, var }),
                SlotKind::Given(r @ (Region::Static | Region::Param(_))) => Slot::Inner(r),
                // A trait object's default bound its own type does not decide: the context of a
                // written type a producer here reads (a field, a bound's argument, a where
                // predicate's type, an impl header) is no reference and no bounded parameter,
                // so it is `'static` (the Reference, "Default trait object lifetimes": "If
                // neither of those rules apply ... `'static`").
                SlotKind::ObjectDefault(_) => Slot::Static,
                SlotKind::Given(_) | SlotKind::Bound(_) => {
                    refusal = Some(RegionRefusal::not_laid(NotLaidWhy::BoundVariable, Range::new(0, 0)));
                    break;
                }
            };
            self.slots.push_in(slot);
        }
        match refusal {
            Some(why) => {
                self.slots.truncate(saved);
                self.rows.push_in((t, Some(made), Err(why)));
            }
            None => self.rows.push_in((t, Some(made), Ok((start, index(self.slots.len())? - start)))),
        }
        Ok(())
    }

    /// `t` could not be walked again (the walk's own error, which the head's first walk of the
    /// same type did not meet): refused when read.
    pub fn refuse(&mut self, t: lf::TypeId, why: RegionRefusal) {
        self.rows.push_in((t, None, Err(why)));
    }
}

impl Written for Laid {
    fn slots(&self, _v: &ZirBodyView<'_>, t: lf::TypeId, made: PTy, out: &mut OwnedVec<'static, Slot>) -> Result<(), RegionsRefusal> {
        let not_laid = RegionsRefusal::Walk(RegionRefusal::not_laid(NotLaidWhy::Unlisted, Range::new(0, 0)));
        // A type not listed is refused with why the listing stopped, when it did.
        let (_, was, got) = *self.rows.iter().find(|r| r.0 == t).ok_or(self.unlisted.unwrap_or(not_laid))?;
        let (start, len) = got.map_err(RegionsRefusal::Walk)?;
        // The producer's type and the walk's must be one: else the slots are another type's.
        if was != Some(made) {
            return Err(RegionsRefusal::Walk(RegionRefusal::not_laid(NotLaidWhy::OutOfStep, Range::new(0, 0))));
        }
        let end = start.checked_add(len).ok_or(not_laid)?;
        let start = usize::try_from(start).map_err(|_| not_laid)?;
        let end = usize::try_from(end).map_err(|_| not_laid)?;
        let s = self.slots.as_slice().get(start..end).ok_or(not_laid)?;
        out.extend_from_slice_in(s);
        Ok(())
    }
}

/// The written types `preds`' clauses were made from, which [`fill_clauses`] reads through
/// [`Written`]: each trait bound's `Self` when written and its last segment's type arguments
/// (`Fn(..)` sugar's inputs too), each binding's term, each `T: 'a`'s `T` when written. Into
/// `out`, each once.
pub fn written_types(v: &ZirBodyView<'_>, preds: &Preds, out: &mut OwnedVec<'static, lf::TypeId>) -> Result<(), RegionsRefusal> {
    let add = |t: lf::TypeId, out: &mut OwnedVec<'static, lf::TypeId>| {
        if !out.contains(&t) {
            out.push_in(t);
        }
    };
    for &src in preds.sources.iter() {
        match src {
            Src::Trait { on, bound, .. } => {
                if let On::Written(t) = on {
                    add(t, out);
                }
                let seg = last_segment(v, bound)?;
                if seg.has_args || seg.parenthesized {
                    for &n in read(v.rows(seg.args), "a bound's arguments")? {
                        if let lf::GenericArg::Type(t) = read(lf::GenericArg::decode(n), "a generic argument")? {
                            add(t, out);
                        }
                    }
                }
            }
            Src::Binding { term: Some(t), .. } => add(t, out),
            Src::TypeOutlives { on: On::Written(t), .. } => add(t, out),
            Src::Binding { term: None, .. } | Src::TypeOutlives { .. } | Src::RegionOutlives { .. } | Src::Derived | Src::Inherited { .. } => {}
        }
    }
    Ok(())
}

/// Written types of non-higher-ranked `Param(p): Trait<...>` clauses of `preds`, collected for
/// pre-laying local parameter bounds before laying the item's other types (e.g. `M::Visitor`
/// under `where M: MakeOutput<Writer<'writer>, Out>`).
pub fn param_bound_types(v: &ZirBodyView<'_>, tys: PTys<'_>, preds: &Preds, out: &mut OwnedVec<'static, lf::TypeId>) -> Result<(), RegionsRefusal> {
    let mut seen = blaze_hash::HashSet::new_in(*out.allocator());
    for &t in out.iter() {
        seen.insert(t);
    }
    let mut add = |t: lf::TypeId, out: &mut OwnedVec<'static, lf::TypeId>| {
        if seen.insert(t) {
            out.push_in(t);
        }
    };
    for (&c, &src) in preds.clauses.iter().zip(preds.sources.iter()) {
        let PClause::Trait { args, .. } = c else { continue };
        let Src::Trait { on, bound, binders } = src else { continue };
        if binders != Binders::NONE {
            continue;
        }
        let Ok(list) = tys.list(args) else { continue };
        if !list.first().is_some_and(|&f| matches!(tys.node(f), Ok(PNode::Param(_)))) {
            continue;
        }
        if let On::Written(t) = on {
            add(t, out);
        }
        let seg = last_segment(v, bound)?;
        if seg.has_args || seg.parenthesized {
            for &n in read(v.rows(seg.args), "a bound's arguments")? {
                if let lf::GenericArg::Type(t) = read(lf::GenericArg::decode(n), "a generic argument")? {
                    add(t, out);
                }
            }
        }
    }
    Ok(())
}

/// The written types of an impl header that [`impl_header_regions`] reads: the self type, then the
/// trait reference's type arguments.
pub fn header_types(v: &ZirBodyView<'_>, self_written: lf::TypeId, trait_path: Option<lf::TypeId>, out: &mut OwnedVec<'static, lf::TypeId>) -> Result<(), RegionsRefusal> {
    out.push_in(self_written);
    if let Some(p) = trait_path {
        let seg = last_segment(v, p)?;
        for &n in read(v.rows(seg.args), "a trait reference's arguments")? {
            if let lf::GenericArg::Type(t) = read(lf::GenericArg::decode(n), "a generic argument")? {
                if !out.contains(&t) {
                    out.push_in(t);
                }
            }
        }
    }
    Ok(())
}

/// Resolves a subtrait's own lifetime slots into an ancestor supertrait's lifetime slots
/// (for supertrait associated-type equality bindings like `where P: Choice<'a, Error = u32>`
/// where `Choice<'a>: Decode<'a>` declares `type Error`).
pub trait SuperSlots {
    /// Maps `sub`'s own lifetime slots `sub_slots` along transitive supertrait edges to `sup`,
    /// pushing `sup`'s own lifetime slots onto `out`. Returns `true` iff a unique, unambiguous
    /// mapping exists (every supertrait path to `sup` agrees and contains no `SuperLifetime::Other`).
    fn resolve(&self, sub: ItemKey, sup: ItemKey, sub_slots: &[Region], out: &mut OwnedVec<'static, Region>) -> bool;
}

/// What a producer here reads.
pub struct Cx<'c, 'n> {
    pub v: &'c ZirBodyView<'n>,
    pub facts: &'c dyn Arity,
    pub supers: Option<&'c dyn SuperSlots>,
    pub written: &'c dyn Written,
    /// The item's lifetimes by name.
    pub scope: &'c Scope,
    /// The whole columns of types the lowering made with no text of their own whose regions
    /// the head knows: its own opaque type (its captures), an associated type in its own bounds
    /// (its own lifetimes, `Param(0..)`).
    pub made: &'c [(PTy, &'c [Region])],
    pub alloc: Mem,
}

/// How a slot with no lifetime written is filled.
#[derive(Clone, Copy, Debug)]
enum Elide {
    /// A field: E0106 (`&T` and `&'_ T` alike).
    Field,
    /// A bound's argument, a where predicate's type: E0637.
    Clause,
    /// An input of `Fn(..)` sugar: a fresh variable of the clause's binder.
    FreshLate,
    /// An impl header: a fresh anonymous parameter of the impl.
    FreshParam,
    /// `Fn(..)` sugar's output: the one input lifetime, E0106 when there is not exactly one.
    Output(Option<Region>),
}

/// The state of one column being laid.
struct St {
    binder: ClauseBinder,
    /// The next anonymous `Param` an impl header's elision makes.
    anon: u32,
    /// The binder index the next written type's inner binder 0 takes.
    next_binder: u32,
}

impl St {
    fn plain(alloc: Mem) -> St {
        St { binder: ClauseBinder::none(alloc), anon: 0, next_binder: 0 }
    }

    fn clause(binder: ClauseBinder) -> St {
        St { binder, anon: 0, next_binder: 1 }
    }
}

fn elided(st: &mut St, mode: Elide, at: Range) -> Result<Region, RegionsRefusal> {
    match mode {
        Elide::Field => Err(RegionsRefusal::Missing { at }),
        Elide::Clause => Err(RegionsRefusal::NotHere { at }),
        Elide::FreshLate => st.binder.fresh(),
        Elide::FreshParam => {
            let r = Region::Param(st.anon);
            st.anon = st.anon.checked_add(1).ok_or(RegionError::LifetimePast { index: u32::MAX, count: u32::MAX })?;
            Ok(r)
        }
        Elide::Output(Some(r)) => Ok(r),
        Elide::Output(None) => Err(RegionsRefusal::Missing { at }),
    }
}

/// The slots of the written type `t`, made into `made`, appended to `out`.
fn written(cx: &Cx<'_, '_>, tys: PTys<'_>, st: &mut St, mode: Elide, t: lf::TypeId, made: PTy, out: &mut OwnedVec<'static, Region>) -> Result<(), RegionsRefusal> {
    // The slots and the binder nodes (fn pointers, trait objects) of `made`, by the one walk:
    // the column's binders are numbered in its pre-order (regions.rs `Region::Late`), so the
    // types after this one start past ALL of its binder nodes, binding or not.
    let mut binders = 0u32;
    let n = each_slot_node(tys, made, cx.facts, cx.alloc, &mut |_, node, _| {
        binders += u32::from(is_binder(node));
        Ok(())
    })?;
    if n == 0 {
        st.next_binder = st.next_binder.checked_add(binders).ok_or(RegionError::Overflow { ty: made })?;
        return Ok(());
    }
    let mut raw: OwnedVec<'static, Slot> = OwnedVec::new_in(cx.alloc);
    cx.written.slots(cx.v, t, made, &mut raw)?;
    let got = index(raw.len())?;
    if got != n {
        return Err(RegionError::Length { ty: made, want: n, got }.into());
    }
    let base = out.len();
    let mut deepest: Option<u32> = None;
    for &s in raw.iter() {
        let r = match s {
            Slot::Static => Region::Static,
            Slot::Named { name, at } => st.binder.find(name).or_else(|| cx.scope.find(name)).ok_or(RegionsRefusal::Undeclared { at })?,
            // In a return opaque's bounds a bound's elided argument (`-> impl Iterator<Item =
            // &u8>`) is the output rule's ([`Scope::with_elided`]); `Fn(..)` sugar's inputs and
            // output keep their own rules.
            Slot::Elided(at) => match (mode, cx.scope.elided) {
                (Elide::Clause, Some(e)) => e.map_err(RegionsRefusal::Walk)?,
                (Elide::Clause, None) | (Elide::Field | Elide::FreshLate | Elide::FreshParam | Elide::Output(_), _) => elided(st, mode, at)?,
            },
            Slot::Inner(Region::Late { binder, var }) => {
                deepest = Some(deepest.map_or(binder, |d| d.max(binder)));
                let binder = binder.checked_add(st.next_binder).ok_or(RegionError::Overflow { ty: made })?;
                Region::Late { binder, var }
            }
            Slot::Inner(r) => r,
            Slot::SameAs(j) => *out.as_slice().get(base..).and_then(|prior| prior.get(usize::try_from(j).ok()?)).ok_or(RegionError::Length { ty: made, want: n, got })?,
        };
        out.push_in(r);
    }
    // Where the walk's numbering (the sink's, within `made`) and the column's meet: a slot
    // naming a binder past `made`'s own binder nodes is the producer's bug, refused.
    if let Some(d) = deepest {
        if d >= binders {
            return Err(RegionsRefusal::InnerBinder { binder: d, binders });
        }
    }
    st.next_binder = st.next_binder.checked_add(binders).ok_or(RegionError::Overflow { ty: made })?;
    Ok(())
}

/// The slots of a type made with no text: none, or the head's own ([`Cx::made`]); any other is
/// refused (`nth` the clause it is in).
fn made(cx: &Cx<'_, '_>, tys: PTys<'_>, ty: PTy, nth: u32, out: &mut OwnedVec<'static, Region>) -> Result<(), RegionsRefusal> {
    let n = slot_count(tys, ty, cx.facts, cx.alloc)?;
    if n == 0 {
        return Ok(());
    }
    match cx.made.iter().find(|(p, col)| *p == ty && usize::try_from(n) == Ok(col.len())) {
        Some((_, col)) => {
            out.extend_from_slice_in(col);
            Ok(())
        }
        None => Err(RegionsRefusal::Derived { nth }),
    }
}

fn intern(tys: &mut PortableTys<'_>, n: PNode) -> Result<PTy, RegionsRefusal> {
    tys.intern(n).map_err(|_| RegionsRefusal::Table)
}

fn lay(cx: &Cx<'_, '_>, tys: &PTys<'_>, ty: PTy, slots: &[Region]) -> Result<RegionCol<Mem>, RegionsRefusal> {
    Ok(RegionCol::lay(tys, ty, cx.facts, slots, cx.alloc)?)
}

fn clause_name(cx: &Cx<'_, '_>, st: &St, n: lf::NameIdx) -> Result<Region, RegionsRefusal> {
    match named(cx.v, cx.scope, &st.binder, n)? {
        Named::Is(r) => Ok(r),
        Named::Underscore(at) => Err(RegionsRefusal::NotHere { at }),
    }
}

// ---------------------------------------------------------------------------------------------
// Clauses.

/// A trait clause's column as laid, kept for the clauses made from its bound (its bindings,
/// its nested bounds).
struct Parts {
    trait_: ItemKey,
    args: List,
    slots: OwnedVec<'static, Region>,
    /// The trait's own slots are `slots[..own]`, its arguments' `slots[own..]`.
    own: usize,
    binder: ClauseBinder,
    next_binder: u32,
    /// `Fn(..)` sugar: the inputs' slots, `slots[start..end]`.
    inputs: Option<(usize, usize)>,
}

/// The column of `on`, the clause's `Self` (made into `self_ty`), appended to `out`.
#[expect(clippy::too_many_arguments, reason = "the clause, its Self, and the column it goes in")]
fn self_col(cx: &Cx<'_, '_>, tys: PTys<'_>, st: &mut St, nth: u32, on: On, self_ty: PTy, parts: &[Option<Parts>], out: &mut OwnedVec<'static, Region>) -> Result<(), RegionsRefusal> {
    match on {
        On::Written(t) => written(cx, tys, st, Elide::Clause, t, self_ty, out),
        On::Made => made(cx, tys, self_ty, nth, out),
        On::Nested { of, gat } => {
            let parent = parts.get(usize::try_from(of).map_err(|_| RegionsRefusal::Unaligned { nth })?).and_then(Option::as_ref).ok_or(RegionsRefusal::Unaligned { nth })?;
            let &PNode::Alias { trait_: owner, args: oargs, .. } = tys.region_node(self_ty)? else {
                return Err(RegionsRefusal::Unaligned { nth });
            };
            let same = owner == parent.trait_ && tys.region_list(oargs)? == tys.region_list(parent.args)?;
            if same {
                out.extend_from_slice_in(parent.slots.as_slice().get(..parent.own).ok_or(RegionsRefusal::Unaligned { nth })?);
            }
            for &n in read(cx.v.rows(gat), "an associated type bound's arguments")? {
                if let lf::GenericArg::Lifetime(l) = read(lf::GenericArg::decode(n), "a generic argument")? {
                    out.push_in(clause_name(cx, st, l)?);
                }
            }
            if same {
                out.extend_from_slice_in(parent.slots.as_slice().get(parent.own..).ok_or(RegionsRefusal::Unaligned { nth })?);
            } else {
                for &a in tys.region_list(oargs)? {
                    made(cx, tys, a, nth, out)?;
                }
            }
            Ok(())
        }
    }
}

/// The trait clause `trait_<args>` written as the bound `bound` on `on`.
#[expect(clippy::too_many_arguments, reason = "the clause and what it was written as")]
fn trait_clause(
    cx: &Cx<'_, '_>,
    tys: &mut PortableTys<'_>,
    nth: u32,
    trait_: ItemKey,
    args: List,
    on: On,
    bound: lf::TypeId,
    binders: Binders,
    parts: &[Option<Parts>],
) -> Result<(RegionCol<Mem>, Parts), RegionsRefusal> {
    let v = cx.v;
    let node = PNode::ExTrait(trait_, args);
    let node_ty = intern(tys, node)?;
    let view = tys.view();
    let list = view.region_list(args)?;
    let own_n = region_arity(node_ty, node, cx.facts).map_err(RegionError::NotKnown)?;
    let seg = last_segment(v, bound)?;
    let at = type_site(v, bound)?;
    let mut st = St::clause(ClauseBinder::of(v, cx.scope, binders, cx.alloc)?);
    let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
    // The trait's own lifetime arguments (`Tr<'a, ..>`).
    let mut lts = 0u32;
    if !seg.parenthesized {
        for &n in read(v.rows(seg.args), "a bound's arguments")? {
            if let lf::GenericArg::Lifetime(l) = read(lf::GenericArg::decode(n), "a generic argument")? {
                out.push_in(clause_name(cx, &st, l)?);
                lts += 1;
            }
        }
    }
    if lts != own_n {
        return Err(if lts == 0 { RegionsRefusal::Missing { at } } else { RegionsRefusal::LifetimeArgs { at, want: own_n, got: lts } });
    }
    let own = out.len();
    let Some(&self_ty) = list.first() else { return Err(RegionsRefusal::Unaligned { nth }) };
    self_col(cx, view, &mut st, nth, on, self_ty, parts, &mut out)?;
    let self_end = out.len();
    let mut k = 0usize;
    let mut inputs = None;
    if seg.parenthesized {
        // `Fn(A, B) -> C`: the one argument is the tuple of the inputs (preds.rs `segment_args`).
        let &tuple = list.get(1).ok_or(RegionsRefusal::Unaligned { nth })?;
        let &PNode::Tuple(l) = view.region_node(tuple)? else { return Err(RegionsRefusal::Unaligned { nth }) };
        let kids = view.region_list(l)?;
        let start = out.len();
        let mut j = 0usize;
        for &n in read(v.rows(seg.args), "a bound's inputs")? {
            let lf::GenericArg::Type(t) = read(lf::GenericArg::decode(n), "a generic argument")? else {
                return Err(RegionsRefusal::Unaligned { nth });
            };
            let &made_ty = kids.get(j).ok_or(RegionsRefusal::Unaligned { nth })?;
            written(cx, view, &mut st, Elide::FreshLate, t, made_ty, &mut out)?;
            j += 1;
        }
        if j != kids.len() {
            return Err(RegionsRefusal::Unaligned { nth });
        }
        inputs = Some((start, out.len()));
        k = 1;
    } else if seg.has_args {
        for &n in read(v.rows(seg.args), "a bound's arguments")? {
            match read(lf::GenericArg::decode(n), "a generic argument")? {
                lf::GenericArg::Type(t) => {
                    let &made_ty = list.get(1 + k).ok_or(RegionsRefusal::Unaligned { nth })?;
                    written(cx, view, &mut st, Elide::Clause, t, made_ty, &mut out)?;
                    k += 1;
                }
                lf::GenericArg::Const(_) => {
                    let &made_ty = list.get(1 + k).ok_or(RegionsRefusal::Unaligned { nth })?;
                    if slot_count(view, made_ty, cx.facts, cx.alloc)? != 0 {
                        return Err(RegionsRefusal::Unaligned { nth });
                    }
                    k += 1;
                }
                lf::GenericArg::Lifetime(_) | lf::GenericArg::AssocType { .. } | lf::GenericArg::AssocBound { .. } | lf::GenericArg::AssocConst { .. } => {}
            }
        }
    }
    // The parameters not written take their defaults (types.rs `with_defaults`): `Self`'s
    // column for a default that is `Self` (`trait Add<Rhs = Self>`), none for one with no
    // regions; any other is refused by name.
    for &d in list.get(1 + k..).ok_or(RegionsRefusal::Unaligned { nth })? {
        if d == self_ty {
            let copy: OwnedVec<'static, Region> = OwnedVec::from_slice_in(out.as_slice().get(own..self_end).ok_or(RegionsRefusal::Unaligned { nth })?, cx.alloc);
            out.extend_from_slice_in(&copy);
        } else {
            made(cx, view, d, nth, &mut out)?;
        }
    }
    let col = lay(cx, &view, node_ty, &out)?;
    let next_binder = st.next_binder;
    Ok((col, Parts { trait_, args, slots: out, own, binder: st.binder, next_binder, inputs }))
}

/// The projection `<args as owner>::name == term` of a binding of the bound whose trait clause
/// is `parent`.
#[expect(clippy::too_many_arguments, reason = "the clause and what it was written as")]
fn binding(
    cx: &Cx<'_, '_>,
    tys: &mut PortableTys<'_>,
    nth: u32,
    (owner, oargs, name, term): (ItemKey, List, blaze_typeck::Name, PTy),
    parent: &Parts,
    written_term: Option<lf::TypeId>,
    gat: lf::List,
) -> Result<(RegionCol<Mem>, u32), RegionsRefusal> {
    let node_ty = intern(tys, PNode::ExProj { trait_: owner, name, args: oargs, term })?;
    let view = tys.view();
    let mut st = St { binder: parent.binder.clone_in(cx.alloc), anon: 0, next_binder: parent.next_binder };
    let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
    // The owner's lifetimes are the bound's when the owner is the bound's trait at the same
    // arguments; else (`Choice<'a, Error = E>` where `Choice<'a>: Decode<'a>` declares `type Error`)
    // resolve the supertrait's lifetime slots from `parent.trait_` via `cx.supers`.
    let same = owner == parent.trait_ && view.region_list(oargs)? == view.region_list(parent.args)?;
    if same {
        if let Some(own_slots) = parent.slots.as_slice().get(..parent.own) {
            out.extend_from_slice_in(own_slots);
        }
    } else if let Some(supers) = cx.supers {
        if let blaze_typeck::regions::Count::Known(owner_own) = cx.facts.trait_lifetimes(owner) {
            if owner_own > 0 {
                if let Some(parent_own_slots) = parent.slots.as_slice().get(..parent.own) {
                    let lo = out.len();
                    let want_own = usize::try_from(owner_own)
                        .map_err(|_| RegionsRefusal::Region(RegionError::LifetimePast { index: owner_own, count: owner_own }))?;
                    if !supers.resolve(parent.trait_, owner, parent_own_slots, &mut out)
                        || out.len().saturating_sub(lo) != want_own
                    {
                        out.truncate(lo);
                    }
                }
            }
        }
    }
    for &n in read(cx.v.rows(gat), "a binding's arguments")? {
        if let lf::GenericArg::Lifetime(l) = read(lf::GenericArg::decode(n), "a generic argument")? {
            out.push_in(clause_name(cx, &st, l)?);
        }
    }
    if same {
        if let Some(rest) = parent.slots.as_slice().get(parent.own..) {
            out.extend_from_slice_in(rest);
        }
    } else {
        let parent_args = view.region_list(parent.args)?;
        let oargs_list = view.region_list(oargs)?;
        // `Fn(A) -> B`'s `FnOnce<A>` or `Choice<'a>`'s `Decode<'a>`: the owner's arguments are the
        // bound's (a supertrait at the same arguments): each one's slots are the bound's argument's.
        if oargs_list.len() == parent_args.len() && oargs_list == parent_args {
            if let Some(rest) = parent.slots.as_slice().get(parent.own..) {
                out.extend_from_slice_in(rest);
            }
        } else {
            for (idx, &a) in oargs_list.iter().enumerate() {
                if idx == 0 && parent_args.first() == Some(&a) {
                    let n = slot_count(view, a, cx.facts, cx.alloc)?;
                    let n_usize = usize::try_from(n)
                        .map_err(|_| RegionsRefusal::Region(RegionError::LifetimePast { index: n, count: n }))?;
                    if let Some(end) = parent.own.checked_add(n_usize) {
                        if let Some(self_slots) = parent.slots.as_slice().get(parent.own..end) {
                            out.extend_from_slice_in(self_slots);
                            continue;
                        }
                    }
                }
                made(cx, view, a, nth, &mut out)?;
            }
        }
    }
    match written_term {
        Some(t) => {
            let mode = match parent.inputs {
                // The Reference, "Lifetime elision", "Function elision rules", as for a fn
                // pointer: exactly one lifetime position among the inputs is the output's.
                Some((s, e)) => Elide::Output(if e - s == 1 { parent.slots.as_slice().get(s).copied() } else { None }),
                None => Elide::Clause,
            };
            written(cx, view, &mut st, mode, t, term, &mut out)?;
        }
        None => made(cx, view, term, nth, &mut out)?,
    }
    let col = lay(cx, &view, node_ty, &out)?;
    Ok((col, st.binder.vars))
}

// A clause with no text of its own ([`Src::Derived`]: an implied sizedness, a supertrait copy,
// a GAT binding, a trait alias's expansion) has NO column, ever. Its regions are not the head's
// to lay (they are the clause it was derived from, or none), and counting its node's slots
// would need the lifetime count of a trait this head may never have made (the implied
// `Sized`'s): a column laid only when that count happens to be filed would make the head's
// bytes depend on what was made before it (rule 25). A consumer finds columns by `nth` and has
// none for it.

/// The column of every clause of `preds` into `head.clauses` (one per written trait, projection
/// and type-outlives clause, by `nth`; a `where const`, a `'a: 'b` and a derived clause have
/// none, nor a copy of a derived clause a member inherits), and every outlives
/// clause into `head.outlives` (`'a: 'b` into `head.params` too). `container` is the regions of
/// the container a member inherits clauses from. `head.params` must already have the item's
/// count.
pub fn fill_clauses(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, preds: &Preds, container: Option<&HeadRegions<Mem>>, head: &mut HeadRegions<Mem>) -> Result<(), RegionsRefusal> {
    if preds.sources.len() != preds.clauses.len() {
        return Err(RegionsRefusal::Sources { clauses: index(preds.clauses.len())?, sources: index(preds.sources.len())? });
    }
    // Sources the clauses' maker could not read as written (preds.rs `Preds::regions_gap`).
    if let Some(why) = preds.regions_gap {
        return Err(why);
    }
    let mut parts: OwnedVec<'static, Option<Parts>> = OwnedVec::new_in(cx.alloc);
    for (i, (&c, &src)) in preds.clauses.iter().zip(preds.sources.iter()).enumerate() {
        let nth = index(i)?;
        match c {
            PClause::TypeOutlives { region, .. } => head.outlives.push(Outlives::Type { clause: nth, region }),
            PClause::RegionOutlives { long, short } => {
                head.outlives.push(Outlives::Region { long, short });
                head.params.add_outlives(long, short)?;
            }
            PClause::Trait { .. } | PClause::Projection { .. } | PClause::Const { .. } | PClause::ForFields { .. } | PClause::RowLacks { .. } => {}
        }
        let mut part = None;
        let laid = match (c, src) {
            (PClause::Const { .. } | PClause::RegionOutlives { .. } | PClause::ForFields { .. } | PClause::RowLacks { .. }, _) => None,
            (_, Src::Inherited { nth: k }) => {
                // The container's columns were filled by this same function (or
                // `trait_inherited`): a trait, projection or type-outlives clause there with no
                // column is a derived one ([`Src::Derived`]), and its copy here has none either. No
                // container at all is refused.
                let h = container.ok_or(RegionsRefusal::Inherited { nth: k })?;
                match h.clauses.iter().find(|r| r.nth == k) {
                    Some(from) => Some((lay(cx, &tys.view(), from.col.ty(), from.col.as_slice())?, from.binders)),
                    None => None,
                }
            }
            // No column (see above `fill_clauses`).
            (_, Src::Derived) => None,
            (PClause::Trait { trait_, args }, Src::Trait { on, bound, binders }) => {
                let (col, p) = trait_clause(cx, tys, nth, trait_, args, on, bound, binders, &parts)?;
                let vars = p.binder.vars;
                part = Some(p);
                Some((col, vars))
            }
            (PClause::Projection { trait_, args, name, term }, Src::Binding { of, term: written_term, gat }) => {
                let parent = parts.as_slice().get(usize::try_from(of).map_err(|_| RegionsRefusal::Unaligned { nth })?).and_then(Option::as_ref).ok_or(RegionsRefusal::Unaligned { nth })?;
                Some(binding(cx, tys, nth, (trait_, args, name, term), parent, written_term, gat)?)
            }
            (PClause::TypeOutlives { ty, .. }, Src::TypeOutlives { on, binders, .. }) => {
                let mut st = St::clause(ClauseBinder::of(cx.v, cx.scope, binders, cx.alloc)?);
                let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
                let view = tys.view();
                self_col(cx, view, &mut st, nth, on, ty, &parts, &mut out)?;
                Some((lay(cx, &view, ty, &out)?, st.binder.vars))
            }
            (PClause::Trait { .. }, Src::Binding { .. } | Src::TypeOutlives { .. } | Src::RegionOutlives { .. })
            | (PClause::Projection { .. }, Src::Trait { .. } | Src::TypeOutlives { .. } | Src::RegionOutlives { .. })
            | (PClause::TypeOutlives { .. }, Src::Trait { .. } | Src::Binding { .. } | Src::RegionOutlives { .. }) => return Err(RegionsRefusal::Unaligned { nth }),
        };
        if let Some((col, binders)) = laid {
            head.clauses.push(ClauseRegions { nth, binders, col });
        }
        parts.push_in(part);
    }
    Ok(())
}

/// Pre-lays non-higher-ranked `Param(p): Trait<...>` clauses from `preds` into `out`. Any clause
/// whose bound type itself cannot yet be laid (e.g. chained projections) is skipped here and
/// handled by the full [`fill_clauses`] pass.
pub fn param_bound_clauses(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, preds: &Preds, out: &mut OwnedVec<'static, ClauseRegions<Mem>>) {
    if preds.sources.len() != preds.clauses.len() || preds.regions_gap.is_some() {
        return;
    }
    for (i, (&c, &src)) in preds.clauses.iter().zip(preds.sources.iter()).enumerate() {
        let PClause::Trait { trait_, args } = c else { continue };
        let Src::Trait { on, bound, binders } = src else { continue };
        if binders != Binders::NONE {
            continue;
        }
        let Ok(list) = tys.view().list(args) else { continue };
        if !list.first().is_some_and(|&f| matches!(tys.view().node(f), Ok(PNode::Param(_)))) {
            continue;
        }
        let Ok(nth) = index(i) else { continue };
        if let Ok((col, p)) = trait_clause(cx, tys, nth, trait_, args, on, bound, binders, &[]) {
            if p.binder.vars == 0 {
                out.push_in(ClauseRegions { nth, binders: 0, col });
            }
        }
    }
}

/// A head with only clauses (a trait's, an associated type's or const's, a type alias's): `count`
/// lifetime parameters, all early-bound, its clauses' columns and outlives.
pub fn clause_regions(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, preds: &Preds, count: u32, container: Option<&HeadRegions<Mem>>) -> Result<HeadRegions<Mem>, RegionsRefusal> {
    let mut head = HeadRegions::new_in(LifetimeParams::new_in(count, cx.alloc), cx.alloc);
    fill_clauses(cx, tys, preds, container, &mut head)?;
    Ok(head)
}

/// The columns a trait's members inherit, in the order heads.rs `Store::trait_members` hands
/// its members the trait's clauses: `self_clause` (`Self: Trait<params>`, over `ExTrait` its
/// own lifetimes `Param(0..count)` and its arguments', parameters with none) first, then each
/// of `trait_head`'s clause columns one place later, then `after` (an implied sizedness of
/// `Self`, made with no text: [`Src::Derived`], so no column, only its place). Its count is the
/// trait's.
pub fn trait_inherited(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, self_clause: PClause, trait_head: &HeadRegions<Mem>, own_clauses: u32, after: &[PClause]) -> Result<HeadRegions<Mem>, RegionsRefusal> {
    let count = trait_head.params.count();
    let mut head = HeadRegions::new_in(LifetimeParams::new_in(count, cx.alloc), cx.alloc);
    let PClause::Trait { trait_, args } = self_clause else { return Err(RegionsRefusal::Unaligned { nth: 0 }) };
    let node_ty = intern(tys, PNode::ExTrait(trait_, args))?;
    let mut own: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
    for i in 0..count {
        own.push_in(Region::Param(i));
    }
    head.clauses.push(ClauseRegions { nth: 0, binders: 0, col: lay(cx, &tys.view(), node_ty, &own)? });
    for c in trait_head.clauses.iter() {
        if c.nth >= own_clauses {
            return Err(RegionsRefusal::Unaligned { nth: c.nth });
        }
        head.clauses.push(ClauseRegions { nth: c.nth + 1, binders: c.binders, col: lay(cx, &tys.view(), c.col.ty(), c.col.as_slice())? });
    }
    // `after` sits after every clause of the trait, columned or not (`'a: 'b` and `where const`
    // have none): the caller's `inherited[1 + own_clauses + j]`. Each is derived, so it has no
    // column (above `fill_clauses`); only its numbering is checked.
    index(after.len())?.checked_add(1).and_then(|n| n.checked_add(own_clauses)).ok_or(RegionsRefusal::Unaligned { nth: u32::MAX })?;
    Ok(head)
}

// ---------------------------------------------------------------------------------------------
// ADTs.

/// One field of an ADT as the head lowered it: where it is, its written type and what it made.
#[derive(Clone, Copy, Debug)]
pub struct FieldAt {
    pub variant: u32,
    pub field: u32,
    pub written: lf::TypeId,
    pub ty: PTy,
}

/// An ADT's regions: its lifetime parameters (its own, all early-bound: [`Cx::scope`]), its
/// clauses, and one column per field (`fields` in strict (variant, field) order). A field's
/// elided lifetime is E0106 (`struct S { x: &u8 }`); an object default is the sink's.
pub fn adt_regions(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, preds: &Preds, fields: &[FieldAt]) -> Result<HeadRegions<Mem>, RegionsRefusal> {
    let mut head = clause_regions(cx, tys, preds, cx.scope.params(), None)?;
    let view = tys.view();
    let mut last: Option<(u32, u32)> = None;
    for f in fields {
        if last.is_some_and(|l| l >= (f.variant, f.field)) {
            return Err(RegionsRefusal::FieldOrder { variant: f.variant, field: f.field });
        }
        last = Some((f.variant, f.field));
        let mut st = St::plain(cx.alloc);
        let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
        written(cx, view, &mut st, Elide::Field, f.written, f.ty, &mut out)?;
        head.fields.push((f.variant, f.field, lay(cx, &view, f.ty, &out)?));
    }
    Ok(head)
}

// ---------------------------------------------------------------------------------------------
// Impls.

/// An impl's trait reference as the head lowered it: the trait's path type (head::TRAIT), the
/// trait's checker key and the clause arguments, `Self` first (heads.rs `Builder::trait_ref`).
#[derive(Clone, Copy, Debug)]
pub struct TraitRef {
    pub path: lf::TypeId,
    pub trait_: ItemKey,
    pub args: List,
}

/// An impl's header as the head lowered it.
#[derive(Clone, Copy, Debug)]
pub struct ImplAt {
    pub self_written: lf::TypeId,
    pub self_ty: PTy,
    pub trait_ref: Option<TraitRef>,
}

/// An impl's regions. Its lifetime parameters are its own (`Cx::scope`, declaration order),
/// then one per lifetime elided in its header, in slot order (the self type's first, then the
/// trait reference's): the Reference, "Lifetime elision", "Impl header lifetime elision"
/// (`impl Tr for &S` is `impl<'x> Tr for &'x S`; `'_` the same). Its members number the
/// container's lifetimes as `0..head.params.count()`. Then the self type's column and the
/// trait reference's (over `ExTrait(trait_, args)`); no clause. The header's columns come
/// FIRST and alone: the trait column is what a `Self::Name` of a trait with lifetimes reads
/// (types.rs `projection_slots`, `Through::SelfImpl`), in the impl's own where clauses and its
/// `type X = ..;` values as in its members, so those are walked after it, given it, and
/// filed into this head by the caller ([`fill_clauses`], [`file_impl_assoc`]; heads.rs
/// `impl_`). `cx.written` is the header types' walk ([`header_types`]).
pub fn impl_header_regions(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, at: ImplAt) -> Result<HeadRegions<Mem>, RegionsRefusal> {
    let mut st = St { binder: ClauseBinder::none(cx.alloc), anon: cx.scope.params(), next_binder: 0 };
    let mut self_slots: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
    written(cx, tys.view(), &mut st, Elide::FreshParam, at.self_written, at.self_ty, &mut self_slots)?;
    let trait_slots = match at.trait_ref {
        Some(tr) => Some(header_trait(cx, tys, &mut st, tr, at.self_ty, &self_slots)?),
        None => None,
    };
    let mut head = HeadRegions::new_in(LifetimeParams::new_in(st.anon, cx.alloc), cx.alloc);
    let view = tys.view();
    let self_col = lay(cx, &view, at.self_ty, &self_slots)?;
    let trait_col = match trait_slots {
        Some((node_ty, slots)) => Some(lay(cx, &view, node_ty, &slots)?),
        None => None,
    };
    head.impl_header = Some((self_col, trait_col));
    Ok(head)
}

/// The trait reference's node and slots: the trait's own lifetime arguments (each elided one
/// fresh), `Self`'s (the self type's), then each written argument's, then the defaults'.
fn header_trait(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, st: &mut St, tr: TraitRef, self_ty: PTy, self_slots: &[Region]) -> Result<(PTy, OwnedVec<'static, Region>), RegionsRefusal> {
    let v = cx.v;
    let node = PNode::ExTrait(tr.trait_, tr.args);
    let node_ty = intern(tys, node)?;
    let view = tys.view();
    let list = view.region_list(tr.args)?;
    let own_n = region_arity(node_ty, node, cx.facts).map_err(RegionError::NotKnown)?;
    let seg = last_segment(v, tr.path)?;
    let at = type_site(v, tr.path)?;
    if seg.parenthesized {
        return Err(RegionsRefusal::Unsupported { what: "`Fn(..)` sugar in an impl header", at });
    }
    let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
    let mut lts = 0u32;
    for &n in read(v.rows(seg.args), "a trait reference's arguments")? {
        if let lf::GenericArg::Lifetime(l) = read(lf::GenericArg::decode(n), "a generic argument")? {
            let r = match named(v, cx.scope, &st.binder, l)? {
                Named::Is(r) => r,
                Named::Underscore(at) => elided(st, Elide::FreshParam, at)?,
            };
            out.push_in(r);
            lts += 1;
        }
    }
    if lts == 0 {
        // `impl Tr for S` where `trait Tr<'a>`: each elided header lifetime is a fresh one.
        for _ in 0..own_n {
            let r = elided(st, Elide::FreshParam, at)?;
            out.push_in(r);
        }
    } else if lts != own_n {
        return Err(RegionsRefusal::LifetimeArgs { at, want: own_n, got: lts });
    }
    if list.first() != Some(&self_ty) {
        return Err(RegionsRefusal::Unaligned { nth: u32::MAX });
    }
    out.extend_from_slice_in(self_slots);
    let mut k = 0usize;
    if seg.has_args {
        for &n in read(v.rows(seg.args), "a trait reference's arguments")? {
            match read(lf::GenericArg::decode(n), "a generic argument")? {
                lf::GenericArg::Type(t) => {
                    let &made_ty = list.get(1 + k).ok_or(RegionsRefusal::Unaligned { nth: u32::MAX })?;
                    written(cx, view, st, Elide::FreshParam, t, made_ty, &mut out)?;
                    k += 1;
                }
                lf::GenericArg::Const(_) => {
                    let &made_ty = list.get(1 + k).ok_or(RegionsRefusal::Unaligned { nth: u32::MAX })?;
                    if slot_count(view, made_ty, cx.facts, cx.alloc)? != 0 {
                        return Err(RegionsRefusal::Unaligned { nth: u32::MAX });
                    }
                    k += 1;
                }
                lf::GenericArg::Lifetime(_) | lf::GenericArg::AssocType { .. } | lf::GenericArg::AssocBound { .. } | lf::GenericArg::AssocConst { .. } => {}
            }
        }
    }
    for &d in list.get(1 + k..).ok_or(RegionsRefusal::Unaligned { nth: u32::MAX })? {
        if d == self_ty {
            out.extend_from_slice_in(self_slots);
        } else if slot_count(view, d, cx.facts, cx.alloc)? != 0 {
            return Err(RegionsRefusal::HeaderDefault { at });
        }
    }
    Ok((node_ty, out))
}

/// One `type Name = U;` member of an impl as the head lowered it: its name, `U` as written (in
/// the MEMBER's view: [`Cx::v`] of the call is that view) and what the lowering made of it.
#[derive(Clone, Copy, Debug)]
pub struct AssocAt {
    pub name: blaze_typeck::Name,
    pub written: lf::TypeId,
    pub ty: PTy,
}

/// An impl's `type Name = U;` value's column (`HeadRegions::impl_assoc`, read by
/// `RegionFacts::impl_assoc`), in the impl's numbering: `cx.scope` is the impl's lifetimes by
/// name (`Param(i)`, declaration order), `cx.v` and `cx.written` the member's view and its walk.
/// No elision rule gives a lifetime there (the Reference, "Lifetime elision": an associated
/// type's value is no fn signature and no impl header), so an elided one is refused as a
/// field's is (E0106; `'_` there is rustc's E0637, the same slot: [`Slot::Elided`]); a name the
/// impl does not declare is E0261. A trait object's default bound there is `'static` (the
/// walk's `ObjectDefault`, [`Laid::add`]).
pub fn impl_assoc(cx: &Cx<'_, '_>, tys: PTys<'_>, at: AssocAt) -> Result<(blaze_typeck::Name, RegionCol<Mem>), RegionsRefusal> {
    let mut st = St::plain(cx.alloc);
    let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(cx.alloc);
    written(cx, tys, &mut st, Elide::Field, at.written, at.ty, &mut out)?;
    Ok((at.name, lay(cx, &tys, at.ty, &out)?))
}

/// `col` into `head`'s associated type columns, kept in strict name order (the head record's
/// one order, rule 25); a name filed twice is E0201.
pub fn file_impl_assoc(head: &mut HeadRegions<Mem>, name: blaze_typeck::Name, col: RegionCol<Mem>) -> Result<(), RegionsRefusal> {
    match head.impl_assoc.binary_search_by(|e| e.0.cmp(&name)) {
        Ok(_) => Err(RegionsRefusal::AssocTwice { name }),
        Err(i) => {
            head.impl_assoc.insert_shift(i, (name, col));
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Opaque types.

/// Which lifetimes an opaque type captures when no `use<..>` is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Capture {
    /// Every lifetime parameter in scope, `Param(0..count)` (the fn's numbering: its
    /// container's, its own, its elided inputs'): edition 2024's rule for return-position
    /// `impl Trait`, and every edition's for an async fn's future and for `impl Trait` in a
    /// trait's or a trait impl's fn (RFC 3498, "Lifetime capture rules 2024"; RFC 3425).
    All,
    /// Before edition 2024, elsewhere: only the lifetimes the bounds name (RFC 3498, "Rust
    /// 2021 and earlier"), `'_` and an elided `&` there being the fn's elided output lifetime.
    Named,
}

impl Capture {
    /// The rule for an opaque type of a fn written in `edition`.
    pub fn rule(edition: Edition, in_trait_or_trait_impl: bool, async_future: bool) -> Capture {
        if async_future || in_trait_or_trait_impl || matches!(edition, Edition::E2024) { Capture::All } else { Capture::Named }
    }
}

/// The lifetimes the opaque type written at `bounds` (an `impl ..` type; `None` for an async
/// fn's future, which has no text of its own) captures, in ascending `Param` order, into `out`:
/// a written `use<..>`'s lifetimes exactly; else by `rule`. `count` is the fn's lifetime count,
/// `output_elided` what an elided output lifetime is (L1a's elision: `None` where none
/// applies). Its length is the opaque's `opaque_captures`, its slots the `Opaque` node's own in
/// the fn's signature column. It reads only the text (`v`), the fn's names (`scope`) and the
/// allocator, so a fn's head asks it before the signature's column is laid (heads.rs
/// `fn_head`, the opaques' captures) as well as after (`opaque_filed`).
#[expect(clippy::too_many_arguments, reason = "the opaque's text and names, its rule, and the out list")]
pub fn captures(v: &ZirBodyView<'_>, scope: &Scope, alloc: Mem, bounds: Option<lf::TypeId>, rule: Capture, count: u32, output_elided: Option<Region>, out: &mut OwnedVec<'static, Region>) -> Result<(), RegionsRefusal> {
    let start = out.len();
    let list = match bounds {
        Some(t) => {
            let lf::TypeRef::Impl(l) = read(v.ty(t), "an opaque type")? else {
                return Err(RegionsRefusal::Unsupported { what: "an opaque type that is no `impl Trait`", at: type_site(v, t)? });
            };
            Some(l)
        }
        None => None,
    };
    let none = ClauseBinder::none(alloc);
    let elided_at = |at: Range| output_elided.ok_or(RegionsRefusal::Missing { at });
    let mut written_use = false;
    if let Some(l) = list {
        for &n in read(v.rows(l), "an opaque type's bounds")? {
            let lf::Bound::Use(ids) = read(lf::Bound::decode(n), "a bound")? else { continue };
            written_use = true;
            for &id in read(v.ids(ids), "a `use<..>` list")? {
                let name = lf::NameIdx(id);
                // A type or const parameter in `use<..>`: captured under every rule.
                if !read(v.name_text(name), "a `use<..>` name")?.starts_with('\'') {
                    continue;
                }
                match named(v, scope, &none, name)? {
                    Named::Is(Region::Static) => {
                        return Err(RegionsRefusal::Unsupported { what: "`'static` in `use<..>`", at: name_site(v, name)? });
                    }
                    Named::Is(r) => out.push_in(r),
                    Named::Underscore(at) => out.push_in(elided_at(at)?),
                }
            }
        }
    }
    if !written_use {
        match (rule, list) {
            (Capture::All, _) => {
                for i in 0..count {
                    out.push_in(Region::Param(i));
                }
            }
            (Capture::Named, Some(l)) => named_in_bounds((v, scope, alloc), l, output_elided, out)?,
            (Capture::Named, None) => {
                return Err(RegionsRefusal::Unsupported { what: "an opaque type with no text under the named-lifetimes capture rule", at: Range::new(0, 0) });
            }
        }
    }
    // One slot per captured lifetime, in `Param` order (the order a `use<..>` lists them in is
    // no input of what is captured).
    let missing = RegionsRefusal::Text { what: "the opaque type's capture list" };
    let suffix = out.get_mut(start..).ok_or(missing)?;
    suffix.sort_unstable();
    let kept = crate::guarded::unique_prefix_by(suffix, Region::eq).len();
    out.truncate(start + kept);
    for &r in out.as_slice().get(start..).ok_or(missing)? {
        if let Region::Param(index) = r {
            if index >= count {
                return Err(RegionError::LifetimePast { index, count }.into());
            }
        }
    }
    Ok(())
}

/// What the bounds of an `impl ..` name, pre-2024: each lifetime written in them that the
/// scope declares (not one their own `for<..>` binds), and the elided output lifetime for a
/// `'_` or a `&` with none outside a fn pointer.
fn named_in_bounds((v, scope, alloc): (&ZirBodyView<'_>, &Scope, Mem), bounds: lf::List, output_elided: Option<Region>, out: &mut OwnedVec<'static, Region>) -> Result<(), RegionsRefusal> {
    let none = ClauseBinder::none(alloc);
    // The names `for<..>` binds anywhere in the bounds (a lifetime name may not shadow one in
    // scope: E0496), so those are not captured.
    let mut bound_here: OwnedVec<'static, u64> = OwnedVec::new_in(alloc);
    // (a bounds list, or a type and whether it is under a fn pointer).
    enum Work {
        Bounds(lf::List),
        Ty(lf::TypeId, bool),
    }
    let mut todo: OwnedVec<'static, Work> = OwnedVec::new_in(alloc);
    todo.push_in(Work::Bounds(bounds));
    let mut steps = 0u32;
    let note = |n: lf::NameIdx, bound_here: &[u64], out: &mut OwnedVec<'static, Region>| -> Result<(), RegionsRefusal> {
        let text = read(v.name_text(n), "a lifetime's text")?;
        if text == "'static" {
            return Ok(());
        }
        if text == "'_" {
            out.push_in(output_elided.ok_or(RegionsRefusal::Missing { at: name_site(v, n)? })?);
            return Ok(());
        }
        if bound_here.contains(&read(v.name(n), "a lifetime's name")?) {
            return Ok(());
        }
        match named(v, scope, &none, n)? {
            Named::Is(Region::Static) => {}
            Named::Is(r) => out.push_in(r),
            Named::Underscore(at) => out.push_in(output_elided.ok_or(RegionsRefusal::Missing { at })?),
        }
        Ok(())
    };
    let binder_names = |list: lf::List, into: &mut OwnedVec<'static, u64>| -> Result<(), RegionsRefusal> {
        for &n in read(v.rows(list), "a `for<..>` binder")? {
            if let lf::GenericParam::Lifetime { name, .. } = read(lf::GenericParam::decode(n), "a binder's parameter")? {
                into.push_in(read(v.name(name), "a binder's lifetime name")?);
            }
        }
        Ok(())
    };
    while let Some(w) = todo.pop() {
        steps += 1;
        if steps > MOST_CAPTURE_STEPS {
            return Err(RegionsRefusal::Unsupported { what: "an opaque type's bounds past 4096 nodes", at: Range::new(0, 0) });
        }
        match w {
            Work::Bounds(l) => {
                for &n in read(v.rows(l), "bounds")? {
                    match read(lf::Bound::decode(n), "a bound")? {
                        lf::Bound::Trait { ty, binder, .. } => {
                            binder_names(binder, &mut bound_here)?;
                            todo.push_in(Work::Ty(ty, false));
                        }
                        lf::Bound::Lifetime(n) => note(n, &bound_here, out)?,
                        lf::Bound::Use(_) => {}
                    }
                }
            }
            Work::Ty(t, in_fn) => match read(v.ty(t), "a type")? {
                lf::TypeRef::Ref { lifetime, inner, .. }
                | lf::TypeRef::OutRef { lifetime, inner } => {
                    match lifetime {
                        Some(n) => note(n, &bound_here, out)?,
                        // An elided lifetime of a fn pointer's input or output is the fn
                        // pointer's own (late); elsewhere in return position it is the output's.
                        None if in_fn => {}
                        None => out.push_in(output_elided.ok_or(RegionsRefusal::Missing { at: type_site(v, t)? })?),
                    }
                    todo.push_in(Work::Ty(inner, in_fn));
                }
                lf::TypeRef::Ptr { inner, .. } | lf::TypeRef::Slice(inner) | lf::TypeRef::InRegion { ty: inner, .. } => todo.push_in(Work::Ty(inner, in_fn)),
                lf::TypeRef::Array { elem, .. } => todo.push_in(Work::Ty(elem, in_fn)),
                lf::TypeRef::Pat { base, .. } | lf::TypeRef::Refined { base, .. } => todo.push_in(Work::Ty(base, in_fn)),
                lf::TypeRef::Record(fields) => {
                    for &n in read(v.rows(fields), "a record's fields")? {
                        let f = read(lf::Field::decode(n), "a record's field")?;
                        if !f.omitted {
                            todo.push_in(Work::Ty(f.ty, in_fn));
                        }
                    }
                }
                lf::TypeRef::Tuple(l) | lf::TypeRef::Union(l) => {
                    for &id in read(v.ids(l), "a tuple's elements")? {
                        todo.push_in(Work::Ty(lf::TypeId(id), in_fn));
                    }
                }
                lf::TypeRef::For { binder, inner } => {
                    binder_names(binder, &mut bound_here)?;
                    todo.push_in(Work::Ty(inner, in_fn));
                }
                lf::TypeRef::FnPtr { params, ret, .. } => {
                    for &n in read(v.rows(params), "a fn pointer's parameters")? {
                        if let Some(pt) = read(lf::Param::decode(n), "a fn pointer's parameter")?.ty {
                            todo.push_in(Work::Ty(pt, true));
                        }
                    }
                    if let Some(r) = ret {
                        todo.push_in(Work::Ty(r, true));
                    }
                }
                lf::TypeRef::Dyn(l) | lf::TypeRef::Impl(l) => todo.push_in(Work::Bounds(l)),
                lf::TypeRef::Path(p) => {
                    let path = read(v.path(p), "a path")?;
                    for &s in read(v.segments(path), "a path's segments")? {
                        let seg = read(lf::Segment::decode(s), "a segment")?;
                        for &n in read(v.rows(seg.args), "a segment's arguments")? {
                            match read(lf::GenericArg::decode(n), "a generic argument")? {
                                lf::GenericArg::Type(a) => todo.push_in(Work::Ty(a, in_fn || seg.parenthesized)),
                                lf::GenericArg::Lifetime(l) => note(l, &bound_here, out)?,
                                lf::GenericArg::AssocType { args, ty, .. } => {
                                    for &g in read(v.rows(args), "a binding's arguments")? {
                                        if let lf::GenericArg::Lifetime(l) = read(lf::GenericArg::decode(g), "a generic argument")? {
                                            note(l, &bound_here, out)?;
                                        }
                                    }
                                    todo.push_in(Work::Ty(ty, in_fn));
                                }
                                lf::GenericArg::AssocBound { bounds, .. } => todo.push_in(Work::Bounds(bounds)),
                                lf::GenericArg::Const(_) | lf::GenericArg::AssocConst { .. } => {}
                            }
                        }
                        // `Fn(A) -> B`'s inputs are in `args`, its output here, both late like a
                        // fn pointer's; an anchor's type and trait are types of the path.
                        if let Some(o) = seg.ty {
                            todo.push_in(Work::Ty(o, in_fn || seg.parenthesized));
                        }
                        if let Some(tr) = seg.trait_ {
                            todo.push_in(Work::Ty(tr, in_fn));
                        }
                    }
                }
                lf::TypeRef::Macro(_) => return Err(RegionsRefusal::Unsupported { what: "a type macro in an opaque type's bounds", at: type_site(v, t)? }),
                lf::TypeRef::Never | lf::TypeRef::Infer | lf::TypeRef::Error => {}
            },
        }
    }
    Ok(())
}

/// An opaque type's regions: the fn's `count` lifetimes (its clause columns are in the fn's
/// numbering), its captured lifetimes' count, and its own clauses (its bounds with it as
/// `Self`: [`Cx::made`] must hold it with `captured`).
pub fn opaque_regions(cx: &Cx<'_, '_>, tys: &mut PortableTys<'_>, preds: &Preds, count: u32, captured: &[Region]) -> Result<HeadRegions<Mem>, RegionsRefusal> {
    let mut head = clause_regions(cx, tys, preds, count, None)?;
    head.opaque_captures = Some(index(captured.len())?);
    Ok(head)
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, Arity, Binders, Capture, ClauseBinder, Cx, DeclaredAt, Edition, FieldAt, HeadRegions,
        ImplAt, ItemKey, List, Mem, On, Outlives, OwnedVec, PClause, PNode, PTy, PortableTys, Preds,
        Region, RegionError, RegionsRefusal, Scope, Slot, Src, SuperSlots, TraitRef, Written,
        ZirBodyView, adt_regions, binding_terms, captures, clause_regions, head, impl_header_regions,
        last_segment, lf, lifetime, name_site, region_arity, type_site,
    };
    use blaze_zir::body::{Cfg, CfgAnswer, ZirBody, lower_signature};
    use blaze_typeck::regions::Count;
    use blaze_typeck::{Mutbl, Name, UintTy};

    struct NoCfg;

    impl Cfg for NoCfg {
        fn atom(&mut self, name: &str, _value: Option<&str>) -> CfgAnswer {
            panic!("a signature in these tests asked the cfg atom `{name}`")
        }
    }

    fn a() -> Mem {
        Alloc::global()
    }

    fn lower(text: &'static str) -> ZirBody<'static, 'static> {
        match lower_signature(text, Edition::E2021, &mut NoCfg, a()) {
            Ok(l) => l,
            Err(_) => panic!("`{text}` did not lower"),
        }
    }

    /// The traits' lifetime counts; every ADT and alias has none.
    struct Facts {
        traits: &'static [(ItemKey, u32)],
    }

    impl Arity for Facts {
        fn adt_lifetimes(&self, _: ItemKey) -> Count {
            Count::Known(0)
        }
        fn opaque_captures(&self, _: ItemKey) -> Count {
            Count::NotKnown
        }
        fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count {
            Count::Known(0)
        }
        fn trait_lifetimes(&self, t: ItemKey) -> Count {
            self.traits.iter().find(|e| e.0 == t).map_or(Count::NotKnown, |e| Count::Known(e.1))
        }
    }

    /// The test's sink: the syntax's own slots for references, paths' lifetime arguments (a
    /// path's lifetimes before its types, as an ADT's own slots come before its children's) and
    /// tuples: enough for the types these tests write.
    struct Syntax;

    /// A written lifetime as L1a's sink gives it: `'static` and `'_` by their meaning, any other
    /// by its name.
    fn named_slot(v: &ZirBodyView<'_>, n: lf::NameIdx) -> Slot {
        let at = crate::must_ok(name_site(v, n), "name site");
        match crate::must_ok(v.name_text(n), "name text") {
            "'static" => Slot::Static,
            "'_" => Slot::Elided(at),
            _ => Slot::Named { name: crate::must_ok(v.name(n), "name"), at },
        }
    }

    impl Written for Syntax {
        fn slots(&self, v: &ZirBodyView<'_>, t: lf::TypeId, _made: PTy, out: &mut OwnedVec<'static, Slot>) -> Result<(), RegionsRefusal> {
            let mut todo: OwnedVec<'static, lf::TypeId> = OwnedVec::new_in(a());
            todo.push_in(t);
            while let Some(t) = todo.pop() {
                match crate::must_ok(v.ty(t), "written type") {
                    lf::TypeRef::Ref { lifetime, inner, .. }
                | lf::TypeRef::OutRef { lifetime, inner } => {
                        out.push_in(match lifetime {
                            Some(n) => named_slot(v, n),
                            None => Slot::Elided(type_site(v, t)?),
                        });
                        todo.push_in(inner);
                    }
                    lf::TypeRef::Path(p) => {
                        let path = crate::must_ok(v.path(p), "type path");
                        let segments = crate::must_ok(v.segments(path), "path segments");
                        let last = crate::must_some(segments.last(), "last path segment");
                        let seg = crate::must_ok(lf::Segment::decode(*last), "decode path segment");
                        let mut kids: OwnedVec<'static, lf::TypeId> = OwnedVec::new_in(a());
                        for &n in crate::must_ok(v.rows(seg.args), "rows") {
                            match crate::must_ok(lf::GenericArg::decode(n), "lf::GenericArg::decode") {
                                lf::GenericArg::Lifetime(l) => out.push_in(named_slot(v, l)),
                                lf::GenericArg::Type(k) => kids.push_in(k),
                                lf::GenericArg::Const(_) | lf::GenericArg::AssocType { .. }
                                | lf::GenericArg::AssocConst { .. } | lf::GenericArg::AssocBound { .. } => {}
                            }
                        }
                        kids.iter().rev().for_each(|&k| todo.push_in(k));
                    }
                    lf::TypeRef::Tuple(l) => crate::must_ok(v.ids(l), "ids").iter().rev().for_each(|&id| todo.push_in(lf::TypeId(id))),
                    lf::TypeRef::Ptr { .. } | lf::TypeRef::Array { .. } | lf::TypeRef::Slice(_)
                    | lf::TypeRef::FnPtr { .. } | lf::TypeRef::Dyn(_) | lf::TypeRef::Impl(_)
                    | lf::TypeRef::Never | lf::TypeRef::Infer | lf::TypeRef::Macro(_)
                    | lf::TypeRef::For { .. } | lf::TypeRef::Pat { .. } | lf::TypeRef::Record(_)
                    | lf::TypeRef::Union(_) | lf::TypeRef::InRegion { .. } | lf::TypeRef::Refined { .. }
                    | lf::TypeRef::Error => {}
                }
            }
            Ok(())
        }
    }

    fn cx<'c, 'n>(v: &'c ZirBodyView<'n>, facts: &'c Facts, scope: &'c Scope) -> Cx<'c, 'n> {
        Cx { v, facts, supers: None, written: &Syntax, scope, made: &[], alloc: a() }
    }

    fn generic_rows<'v>(v: &ZirBodyView<'v>) -> std::vec::Vec<lf::GenericParam> {
        crate::must_ok(v.rows(v.list(head::GENERICS)), "rows").iter().map(|&n| crate::must_ok(lf::GenericParam::decode(n), "lf::GenericParam::decode")).collect()
    }

    const SIZED: ItemKey = ItemKey(0x51);
    const TR: ItemKey = ItemKey(0x71);
    const FN: ItemKey = ItemKey(0xf1);
    const FN_ONCE: ItemKey = ItemKey(0xf0);
    const S: ItemKey = ItemKey(0x5);

    /// `struct W<'a, T: 'a>(&'a T)`: the field's column is [Param(0)], `T: 'a` is
    /// `TypeOutlives(T, Param(0))` with an empty column over `T`, and the implied `Sized` (a
    /// derived clause) gets no column, with or without `Sized`'s count known (rule 25).
    /// CONTROL: `struct V<T>(&T)` is E0106, never a guessed lifetime.
    #[test]
    fn struct_field_column_and_outlives() {
        let low = lower("struct W<'a, T: 'a>(&'a T);");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        assert_eq!(scope.params(), 1);
        let facts = Facts { traits: &[(SIZED, 0)] };
        let mut tys = PortableTys::new_in(a());
        let t = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let mut preds = Preds::new_in(scope.clone());
        let lf::GenericParam::Type { bounds, .. } = *crate::must_some(generic_rows(&v).get(1), "second generic parameter T") else { panic!("T") };
        let bounds = crate::must_ok(v.rows(bounds), "T's bounds");
        let bound = *crate::must_some(bounds.first(), "T's lifetime bound");
        let lf::Bound::Lifetime(n) = crate::must_ok(lf::Bound::decode(bound), "lf::Bound::decode") else { panic!("'a") };
        let region = crate::must_ok(lifetime(&v, &scope, Binders::NONE, n), "lifetime");
        assert_eq!(region, Region::Param(0));
        preds.push(PClause::TypeOutlives { ty: t, region }, Src::TypeOutlives { on: On::Made, lifetime: n, binders: Binders::NONE });
        let sized_args = crate::must_ok(tys.intern_list(&[t]), "intern type list");
        preds.push(PClause::Trait { trait_: SIZED, args: sized_args }, Src::Derived);
        let fields = crate::must_ok(v.rows(v.list(head::FIELDS)), "W's fields");
        let field = crate::must_ok(lf::Field::decode(*crate::must_some(fields.first(), "W's first field")), "lf::Field::decode");
        let field_ty = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, t)), "intern type");
        let c = cx(&v, &facts, &scope);
        let head = crate::must_ok(adt_regions(&c, &mut tys, &preds, &[FieldAt { variant: 0, field: 0, written: field.ty, ty: field_ty }]), "adt regions");
        assert_eq!(head.params.count(), 1);
        assert_eq!(head.fields.len(), 1);
        let column = crate::must_some(head.fields.first(), "W's field column");
        assert_eq!((column.0, column.1), (0, 0));
        assert_eq!(column.2.as_slice(), [Region::Param(0)]);
        assert_eq!(head.outlives.as_slice(), [Outlives::Type { clause: 0, region: Region::Param(0) }]);
        // `T: 'a` (clause 0) has its empty column over `T`; the implied `Sized` (clause 1,
        // derived) has none, whatever counts the facts hold (rule 25).
        assert_eq!(head.clauses.len(), 1);
        let clause = crate::must_some(head.clauses.first(), "T's outlives clause");
        assert_eq!((clause.nth, clause.col.len()), (0, 0));
        assert!(head.clauses.iter().all(|c| c.nth != 1), "a derived clause was given a column");
        // The same with no count for `Sized` filed: the same columns (the derived clause needs
        // no count).
        let no_sized = Facts { traits: &[] };
        let c = cx(&v, &no_sized, &scope);
        let bare = crate::must_ok(adt_regions(&c, &mut tys, &preds, &[FieldAt { variant: 0, field: 0, written: field.ty, ty: field_ty }]), "adt regions");
        assert_eq!(bare.clauses.len(), 1);
        assert_eq!(crate::must_some(bare.clauses.first(), "outlives clause without Sized count").nth, 0);

        // CONTROL: the same field with its lifetime elided is the language's E0106.
        let low = lower("struct V<T>(&T);");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        let preds = Preds::new_in(scope.clone());
        let fields = crate::must_ok(v.rows(v.list(head::FIELDS)), "V's fields");
        let field = crate::must_ok(lf::Field::decode(*crate::must_some(fields.first(), "V's first field")), "lf::Field::decode");
        let c = cx(&v, &facts, &scope);
        let got = adt_regions(&c, &mut tys, &preds, &[FieldAt { variant: 0, field: 0, written: field.ty, ty: field_ty }]);
        assert!(matches!(got, Err(RegionsRefusal::Missing { .. })), "CONTROL: an elided field lifetime was filled: {got:?}");
    }

    /// `impl<'a> Tr<'a> for &'a S`: one parameter; the self column [Param(0)]; the trait
    /// reference's over `ExTrait(Tr, [&S])` is [Param(0) (Tr's own), Param(0) (Self's)].
    /// CONTROL: `impl Tr<'_> for &S` elides two lifetimes, which are two fresh parameters in
    /// slot order (self first): [Param(0)] and [Param(1), Param(0)]; one shared fresh
    /// parameter would fail.
    #[test]
    fn impl_header_columns() {
        let facts = Facts { traits: &[(TR, 1)] };
        let mut tys = PortableTys::new_in(a());
        let s = crate::must_ok(tys.intern(PNode::Adt(S, List::EMPTY)), "intern type");
        let self_ty = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, s)), "intern type");
        let args = crate::must_ok(tys.intern_list(&[self_ty]), "intern type list");
        let header = |v: &ZirBodyView<'_>| ImplAt {
            self_written: lf::TypeId(v.head[head::SELF_TY]),
            self_ty,
            trait_ref: Some(TraitRef { path: lf::TypeId(crate::must_some(v.head_opt(head::TRAIT), "head type")), trait_: TR, args }),
        };

        let low = lower("impl<'a> Tr<'a> for &'a S {}");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        let head = crate::must_ok(impl_header_regions(&cx(&v, &facts, &scope), &mut tys, header(&v)), "impl header regions");
        assert_eq!(head.params.count(), 1);
        let (self_col, trait_col) = crate::must_some(head.impl_header.as_ref(), "impl header");
        assert_eq!(self_col.as_slice(), [Region::Param(0)]);
        let trait_col = crate::must_some(trait_col.as_ref(), "trait column");
        assert_eq!(trait_col.as_slice(), [Region::Param(0), Region::Param(0)]);
        assert_eq!(trait_col.own(), [Region::Param(0)]);

        // CONTROL: elided header lifetimes are fresh and distinct, numbered in slot order.
        let low = lower("impl Tr<'_> for &S {}");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        let head = crate::must_ok(impl_header_regions(&cx(&v, &facts, &scope), &mut tys, header(&v)), "impl header regions");
        assert_eq!(head.params.count(), 2);
        let (self_col, trait_col) = crate::must_some(head.impl_header.as_ref(), "impl header");
        assert_eq!(self_col.as_slice(), [Region::Param(0)]);
        assert_eq!(crate::must_some(trait_col.as_ref(), "trait column").as_slice(), [Region::Param(1), Region::Param(0)], "CONTROL: elided header lifetimes not fresh");
    }

    /// `where T: Tr<'a>` with `trait Tr<'a>`: the clause's own slots as `trait_clause` writes
    /// them (`Tr`'s written lifetime arguments, [Param(0)]) are the count the one counter gives
    /// `ExTrait(Tr, [T])` (`regions::region_arity`, one), so the column lays and L4's `own()`
    /// reads `'a`. CONTROL: a counter that gives a trait no own slots (the bug before
    /// `Arity::trait_lifetimes`) refuses the clause as E0107, so no trait tie could be read.
    #[test]
    fn a_trait_clause_counts_its_lifetimes_as_the_counter_does() {
        let low = lower("fn f<'a, T>(t: T) where T: Tr<'a> {}");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        let mut tys = PortableTys::new_in(a());
        let t = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let args = crate::must_ok(tys.intern_list(&[t]), "intern type list");
        let predicates = crate::must_ok(v.rows(v.list(head::WHERE)), "where predicates");
        let predicate = *crate::must_some(predicates.first(), "first where predicate");
        let lf::WherePred::Type { binder, ty, bounds } = crate::must_ok(lf::WherePred::decode(predicate), "lf::WherePred::decode") else { panic!("a where predicate") };
        let bounds = crate::must_ok(v.rows(bounds), "where predicate bounds");
        let bound = *crate::must_some(bounds.first(), "first trait bound");
        let lf::Bound::Trait { ty: path, binder: inner, .. } = crate::must_ok(lf::Bound::decode(bound), "lf::Bound::decode") else { panic!("a trait bound") };
        let binders = crate::must_ok(Binders::outer(binder).with(inner), "combine binders");
        let mut preds = Preds::new_in(scope.clone());
        preds.push(PClause::Trait { trait_: TR, args }, Src::Trait { on: On::Written(ty), bound: path, binders });
        let facts = Facts { traits: &[(TR, 1)] };
        let node = PNode::ExTrait(TR, args);
        let node_ty = crate::must_ok(tys.intern(node), "intern type");
        assert_eq!(region_arity(node_ty, node, &facts), Ok(1), "the one counter: `Tr`'s own slots");
        let head = crate::must_ok(clause_regions(&cx(&v, &facts, &scope), &mut tys, &preds, scope.params(), None), "clause regions");
        assert_eq!(head.clauses.len(), 1);
        let clause = crate::must_some(head.clauses.first(), "T's trait clause");
        assert_eq!(clause.col.as_slice(), [Region::Param(0)], "ORACLE: `T: Tr<'a>`'s column");
        assert_eq!(clause.col.own(), [Region::Param(0)], "ORACLE: the clause's own slots are `Tr`'s arguments");

        // CONTROL: the counter that gave `ExTrait` none of its own.
        let none = Facts { traits: &[(TR, 0)] };
        let got = clause_regions(&cx(&v, &none, &scope), &mut tys, &preds, scope.params(), None);
        assert!(matches!(got, Err(RegionsRefusal::LifetimeArgs { want: 0, got: 1, .. })), "CONTROL: a trait with no own slots took `'a`: {got:?}");
    }

    /// `fn g<T: 'static>(t: T)` has `TypeOutlives(T, Static)`. CONTROL: `fn g<'a, T: 'a>` has
    /// `Param(0)` there (the name is resolved, not taken as `'static`), and `fn g<T: 'b>` is
    /// E0261.
    #[test]
    fn static_bound_is_type_outlives_static() {
        let facts = Facts { traits: &[] };
        let mut tys = PortableTys::new_in(a());
        let t = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let outlives_of = |text: &'static str, tys: &mut PortableTys<'static>| -> Result<(PClause, HeadRegions<Mem>), RegionsRefusal> {
            let low = lower(text);
            let v = low.view();
            let scope = Scope::item(&v, None, 0, a())?;
            let ty_param = crate::must_some(generic_rows(&v).into_iter().find(|g| matches!(g, lf::GenericParam::Type { .. })), "generic rows");
            let lf::GenericParam::Type { bounds, .. } = ty_param else { unreachable!() };
            let bounds = crate::must_ok(v.rows(bounds), "T's bounds");
            let bound = *crate::must_some(bounds.first(), "T's lifetime bound");
            let lf::Bound::Lifetime(n) = crate::must_ok(lf::Bound::decode(bound), "lf::Bound::decode") else { panic!("a lifetime bound") };
            let region = lifetime(&v, &scope, Binders::NONE, n)?;
            let mut preds = Preds::new_in(scope.clone());
            let clause = PClause::TypeOutlives { ty: t, region };
            preds.push(clause, Src::TypeOutlives { on: On::Made, lifetime: n, binders: Binders::NONE });
            let head = clause_regions(&cx(&v, &facts, &scope), tys, &preds, scope.params(), None)?;
            Ok((clause, head))
        };
        let (clause, head) = crate::must_ok(outlives_of("fn g<T: 'static>(t: T) {}", &mut tys), "outlives clause");
        assert_eq!(clause, PClause::TypeOutlives { ty: t, region: Region::Static });
        assert_eq!(head.outlives.as_slice(), [Outlives::Type { clause: 0, region: Region::Static }]);
        assert_eq!(head.clauses.len(), 1);
        assert_eq!(crate::must_some(head.clauses.first(), "T's static outlives clause").col.ty(), t);

        // CONTROL: a named lifetime is that parameter, and an undeclared one is refused.
        let (clause, _) = crate::must_ok(outlives_of("fn g<'a, T: 'a>(t: T) {}", &mut tys), "outlives clause");
        assert_eq!(clause, PClause::TypeOutlives { ty: t, region: Region::Param(0) }, "CONTROL: `'a` read as `'static`");
        let got = outlives_of("fn g<T: 'b>(t: T) {}", &mut tys);
        assert!(matches!(got, Err(RegionsRefusal::Undeclared { .. })), "CONTROL: an undeclared lifetime was taken: {got:?}");
    }

    /// The trait and projection clauses of `where F: Fn(INPUTS) -> OUT` as preds.rs makes them.
    fn fn_clauses(text: &'static str, inputs: usize, tys: &mut PortableTys<'static>) -> Result<HeadRegions<Mem>, RegionsRefusal> {
        let low = lower(text);
        let v = low.view();
        let scope = Scope::item(&v, None, 0, a())?;
        let facts = Facts { traits: &[(FN, 0), (FN_ONCE, 0)] };
        let predicates = crate::must_ok(v.rows(v.list(head::WHERE)), "where predicates");
        let predicate = *crate::must_some(predicates.first(), "first where predicate");
        let lf::WherePred::Type { binder, ty, bounds } = crate::must_ok(lf::WherePred::decode(predicate), "lf::WherePred::decode") else { panic!("a where predicate") };
        let bounds = crate::must_ok(v.rows(bounds), "where predicate bounds");
        let bound = *crate::must_some(bounds.first(), "first trait bound");
        let lf::Bound::Trait { ty: path, binder: inner, .. } = crate::must_ok(lf::Bound::decode(bound), "lf::Bound::decode") else { panic!("a trait bound") };
        let f = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let u8_ = crate::must_ok(tys.intern(PNode::Uint(UintTy::U8)), "intern type");
        let r = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, u8_)), "intern type");
        let ins: std::vec::Vec<PTy> = (0..inputs).map(|_| r).collect();
        let l = crate::must_ok(tys.intern_list(&ins), "intern type list");
        let tuple = crate::must_ok(tys.intern(PNode::Tuple(l)), "intern type");
        let args = crate::must_ok(tys.intern_list(&[f, tuple]), "intern type list");
        let seg = last_segment(&v, path)?;
        let binders = Binders::outer(binder).with(inner)?;
        let mut preds = Preds::new_in(scope.clone());
        preds.push(PClause::Trait { trait_: FN, args }, Src::Trait { on: On::Written(ty), bound: path, binders });
        let terms = binding_terms(&v, &seg, a())?;
        assert_eq!(terms.len(), 1);
        let (term, gat) = *crate::must_some(terms.first(), "Fn's Output binding");
        preds.push(PClause::Projection { trait_: FN_ONCE, args, name: Name::of("Output"), term: r }, Src::Binding { of: 0, term, gat });
        clause_regions(&cx(&v, &facts, &scope), tys, &preds, scope.params(), None)
    }

    /// `where for<'x> F: Fn(&'x u8) -> &'x u8` keeps its binder: both clauses bind one
    /// variable, `Fn`'s column is [Late(0, 0)] (the input), the `Output` projection's
    /// [Late(0, 0), Late(0, 0)] (the input, then the output). CONTROL: with the binder elided
    /// (`Fn(&u8) -> &u8`) the input is a fresh variable and the output takes it (the same
    /// columns); with two inputs (`Fn(&u8, &u8) -> &u8`) the output is E0106.
    #[test]
    fn higher_ranked_bound_keeps_its_binder() {
        let mut tys = PortableTys::new_in(a());
        let x = Region::Late { binder: 0, var: 0 };
        let head = crate::must_ok(fn_clauses("fn h<F>(f: F) where for<'x> F: Fn(&'x u8) -> &'x u8 {}", 1, &mut tys), "fn clauses");
        assert_eq!(head.clauses.len(), 2);
        let input = crate::must_some(head.clauses.first(), "Fn trait clause");
        let output = crate::must_some(head.clauses.get(1), "Output projection clause");
        assert_eq!((input.nth, input.binders), (0, 1));
        assert_eq!(input.col.as_slice(), [x]);
        assert_eq!((output.nth, output.binders), (1, 1));
        assert_eq!(output.col.as_slice(), [x, x]);

        let elided = crate::must_ok(fn_clauses("fn h<F>(f: F) where F: Fn(&u8) -> &u8 {}", 1, &mut tys), "fn clauses");
        assert_eq!(crate::must_some(elided.clauses.first(), "elided Fn trait clause").binders, 1);
        assert_eq!(crate::must_some(elided.clauses.get(1), "elided Output projection clause").col.as_slice(), [x, x]);

        // CONTROL: two input lifetimes leave the output's elided lifetime with no rule.
        let got = fn_clauses("fn h<F>(f: F) where F: Fn(&u8, &u8) -> &u8 {}", 2, &mut tys);
        assert!(matches!(got, Err(RegionsRefusal::Missing { .. })), "CONTROL: an ambiguous elided output was filled: {got:?}");
    }

    /// Captures: 2024 takes every lifetime in scope, 2021 the named ones, `use<..>` exactly
    /// its list. CONTROL: 2021 with no named lifetime captures none, not all.
    #[test]
    fn opaque_captures_by_edition_and_use() {
        let caps = |text: &'static str, rule: Capture| -> std::vec::Vec<Region> {
            let low = lower(text);
            let v = low.view();
            let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
            let ret = lf::TypeId(crate::must_some(v.head_opt(head::TY), "head type"));
            let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(a());
            crate::must_ok(captures(&v, &scope, a(), Some(ret), rule, scope.params(), None, &mut out), "captures");
            out.iter().copied().collect()
        };
        assert_eq!(caps("fn f<'a, 'b>(x: &'a u8, y: &'b u8) -> impl Sized {}", Capture::All), [Region::Param(0), Region::Param(1)]);
        assert_eq!(caps("fn f<'a, 'b>(x: &'a u8, y: &'b u8) -> impl Tr<'b> {}", Capture::Named), [Region::Param(1)]);
        assert_eq!(caps("fn f<'a, 'b>(x: &'a u8, y: &'b u8) -> impl Sized + use<'b, 'a> {}", Capture::All), [Region::Param(0), Region::Param(1)]);
        assert_eq!(caps("fn f<'a, 'b>(x: &'a u8, y: &'b u8) -> impl Sized + use<'b> {}", Capture::All), [Region::Param(1)]);
        // CONTROL: the 2021 rule is not the 2024 one.
        assert!(caps("fn f<'a, 'b>(x: &'a u8, y: &'b u8) -> impl Sized {}", Capture::Named).is_empty(), "CONTROL: 2021 captured unnamed lifetimes");
        assert_eq!(Capture::rule(Edition::E2021, false, false), Capture::Named);
        assert_eq!(Capture::rule(Edition::E2021, false, true), Capture::All);
        assert_eq!(Capture::rule(Edition::E2024, false, false), Capture::All);
    }

    /// Removing an implied `Sized` keeps every later clause's link to its bound: the
    /// `Binding { of }` past it moves down by one. CONTROL: without the fix-up the binding would
    /// name the clause after its bound.
    #[test]
    fn removing_a_clause_keeps_links() {
        let mut tys = PortableTys::new_in(a());
        let t = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let l = crate::must_ok(tys.intern_list(&[t]), "intern type list");
        let mut preds = Preds::new_in(Scope::new_in(a()));
        preds.push(PClause::Trait { trait_: SIZED, args: l }, Src::Derived);
        preds.push(PClause::Trait { trait_: TR, args: l }, Src::Trait { on: On::Made, bound: lf::TypeId(0), binders: Binders::NONE });
        preds.push(PClause::Projection { trait_: TR, args: l, name: Name::of("X"), term: t }, Src::Binding { of: 1, term: None, gat: List::EMPTY });
        preds.remove_clause(0);
        assert_eq!(preds.clauses.len(), 2);
        assert_eq!(preds.sources.len(), 2);
        let source = crate::must_some(preds.sources.get(1), "projection source after clause removal");
        assert_eq!(*source, Src::Binding { of: 0, term: None, gat: List::EMPTY }, "CONTROL: a binding's link was not moved");
    }

    /// The first where predicate's binders (its `for<..>`, then its first bound's).
    fn first_binders(v: &ZirBodyView<'_>) -> Binders {
        let predicates = crate::must_ok(v.rows(v.list(head::WHERE)), "where predicates");
        let predicate = *crate::must_some(predicates.first(), "first where predicate");
        let lf::WherePred::Type { binder, bounds, .. } = crate::must_ok(lf::WherePred::decode(predicate), "lf::WherePred::decode") else { panic!("a where predicate") };
        let bounds = crate::must_ok(v.rows(bounds), "where predicate bounds");
        let bound = *crate::must_some(bounds.first(), "first trait bound");
        let lf::Bound::Trait { binder: inner, .. } = crate::must_ok(lf::Bound::decode(bound), "lf::Bound::decode") else { panic!("a trait bound") };
        crate::must_ok(Binders::outer(binder).with(inner), "combine binders")
    }

    /// E0496 (the Reference, "Generic parameters": no shadowing of a lifetime in scope). An
    /// item's own lifetime, a GAT's and a `for<..>` binder's are each refused when named as one
    /// in scope, naming both declarations; the impl's `'a` was read for the method's before.
    /// CONTROLS: other names, and one name in sibling items, each in no other's scope.
    #[test]
    fn a_lifetime_shadowing_one_in_scope_is_e0496() {
        let imp = lower("impl<'a> L<'a> {}");
        let iv = imp.view();
        let outer = crate::must_ok(Scope::item(&iv, None, 0, a()), "Scope::item");
        let params = generic_rows(&iv);
        let &lf::GenericParam::Lifetime { name, .. } = crate::must_some(params.first(), "impl parameter") else {
            panic!("the impl's `'a`");
        };
        let outer_at = crate::must_ok(name_site(&iv, name), "impl lifetime range");

        // The brief's method: `fn f<'a>` inside `impl<'a>`.
        let f = lower("fn f<'a>(&self, x: &'a u8) -> &'a u8 { x }");
        let fv = f.view();
        match Scope::item(&fv, Some(&outer), outer.params(), a()) {
            Err(RegionsRefusal::Shadowed { at, outer: DeclaredAt::Container { at: Some(o), param: Some(0) } }) => {
                assert!(at.start < at.end && o == outer_at, "both declarations named: {at:?}, {o:?}");
            }
            got => panic!("`fn f<'a>` in `impl<'a>` must be E0496 naming the impl's `'a`: {got:?}"),
        }
        // The same from a container scope restored from its filed group (no ranges kept).
        let outer_name = Name(crate::must_ok(iv.name(name), "impl lifetime name"));
        let filed = crate::must_ok(Scope::container(&[outer_name], 1, a()), "filed impl scope");
        let got = Scope::item(&fv, Some(&filed), filed.params(), a());
        assert!(matches!(got, Err(RegionsRefusal::Shadowed { outer: DeclaredAt::Container { at: None, param: Some(0) }, .. })), "restored container: {got:?}");

        // CONTROLS: another name inside the impl; `'b` in two sibling methods; `'a` in two free fns.
        for text in ["fn g<'b>(&self, x: &'b u8) -> &'b u8 { x }", "fn h<'b>(&self) {}"] {
            let low = lower(text);
            let v = low.view();
            assert!(Scope::item(&v, Some(&outer), outer.params(), a()).is_ok(), "CONTROL: `{text}` in `impl<'a>`");
        }
        for text in ["fn p<'a>(x: &'a u8) -> &'a u8 { x }", "fn q<'a>(x: &'a u8) {}"] {
            let low = lower(text);
            let v = low.view();
            assert!(Scope::item(&v, None, 0, a()).is_ok(), "CONTROL: sibling free fn `{text}`");
        }

        // A GAT's own `'a` inside `impl<'a>`.
        let gat = lower("type X<'a> = &'a u8;");
        let gv = gat.view();
        let got = outer.with_gat_lifetimes(&gv, a());
        assert!(matches!(got, Err(RegionsRefusal::Shadowed { outer: DeclaredAt::Container { at: Some(_), param: Some(0) }, .. })), "GAT `type X<'a>` in `impl<'a>`: {got:?}");
        let gat = lower("type X<'b> = &'b u8;");
        let gv = gat.view();
        assert!(outer.with_gat_lifetimes(&gv, a()).is_ok(), "CONTROL: GAT `type X<'b>` in `impl<'a>`");

        // A where predicate's `for<'a>` inside `fn f<'a>`, and a bound's `for<'a>` inside the
        // predicate's.
        let low = lower("fn f<'a>(x: &'a u8) where for<'a> &'a u8: Tr {}");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        let got = ClauseBinder::of(&v, &scope, first_binders(&v), a());
        assert!(matches!(got, Err(RegionsRefusal::Shadowed { outer: DeclaredAt::Here(_), .. })), "`for<'a>` in `fn f<'a>`: {got:?}");
        let low = lower("fn f() where for<'a> &'a u8: for<'a> Tr<'a> {}");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        let got = ClauseBinder::of(&v, &scope, first_binders(&v), a());
        assert!(matches!(got, Err(RegionsRefusal::Shadowed { outer: DeclaredAt::Here(_), .. })), "a bound's `for<'a>` under the predicate's: {got:?}");
        // CONTROL: a binder of another name.
        let low = lower("fn f<'b>(x: &'b u8) where for<'a> &'a u8: Tr {}");
        let v = low.view();
        let scope = crate::must_ok(Scope::item(&v, None, 0, a()), "Scope::item");
        assert!(ClauseBinder::of(&v, &scope, first_binders(&v), a()).is_ok(), "CONTROL: `for<'a>` in `fn f<'b>`");
    }

    /// Wave 19B (4): `named_in_bounds` treats parenthesized `FnMut(&T, &T) -> Ordering` input
    /// arguments as late-bound (as in `itertools::k_smallest_by_key`'s `key_to_cmp` helper), so
    /// elided input references do NOT fail with `RegionsRefusal::Missing` (`NotLaid/OpaqueCaptures`).
    /// - POSITIVE 1: `-> impl FnMut(&T, &T) -> Ordering` captures 0 lifetimes.
    /// - POSITIVE 2: `fn f<'a, T>(x: &'a T) -> impl FnMut(&T) -> &'a T` captures `[Param(0)]`.
    /// - NEGATIVE CONTROL: non-parenthesized `-> impl Iterator<Item = &T>` MUST still refuse `Missing`.
    #[test]
    fn opaque_parenthesized_fn_bound_treats_inputs_as_late_bound() {
        let run_caps = |text: &'static str| -> Result<OwnedVec<'static, Region>, RegionsRefusal> {
            let low = lower(text);
            let v = low.view();
            let scope = Scope::item(&v, None, 0, a())?;
            let ret = lf::TypeId(crate::must_some(v.head_opt(head::TY), "return type"));
            let mut out: OwnedVec<'static, Region> = OwnedVec::new_in(a());
            captures(&v, &scope, a(), Some(ret), Capture::Named, scope.params(), None, &mut out)?;
            Ok(out)
        };

        let cmp_caps = crate::must_ok(run_caps("fn key_to_cmp<T, K, F>(key: F) -> impl FnMut(&T, &T) -> Ordering {}"), "POSITIVE 1: FnMut(&T, &T) -> Ordering inputs are late-bound");
        assert!(cmp_caps.is_empty(), "POSITIVE 1: expected 0 captured lifetimes, got {cmp_caps:?}");

        let ret_caps = crate::must_ok(run_caps("fn capture_ret<'a, T>(x: &'a T) -> impl FnMut(&T) -> &'a T {}"), "POSITIVE 2: FnMut(&T) -> &'a T captures 'a");
        assert!(ret_caps.as_slice() == [Region::Param(0)], "POSITIVE 2: expected ['a], got {ret_caps:?}");

        let bad_assoc = run_caps("fn bad_assoc<T>() -> impl Iterator<Item = &T> {}");
        assert!(
            matches!(bad_assoc, Err(RegionsRefusal::Missing { .. })),
            "NEGATIVE CONTROL: non-parenthesized Iterator<Item = &T> must still refuse Missing: {bad_assoc:?}"
        );
    }

    const CHOICE_TR: ItemKey = ItemKey(0x19b2_01);
    const DECODE_TR: ItemKey = ItemKey(0x19b2_02);

    struct SuperFacts;
    impl Arity for SuperFacts {
        fn adt_lifetimes(&self, _: ItemKey) -> Count {
            Count::Known(0)
        }
        fn opaque_captures(&self, _: ItemKey) -> Count {
            Count::NotKnown
        }
        fn alias_lifetimes(&self, t: ItemKey, _: Name) -> Count {
            if t == DECODE_TR { Count::Known(1) } else { Count::Known(0) }
        }
        fn trait_lifetimes(&self, t: ItemKey) -> Count {
            if t == CHOICE_TR || t == DECODE_TR { Count::Known(1) } else { Count::NotKnown }
        }
    }

    struct MockSupers {
        mode: u8, // 0 = forward Param(0), 1 = Static, 2 = reject (false)
    }
    impl SuperSlots for MockSupers {
        fn resolve(&self, sub: ItemKey, sup: ItemKey, sub_slots: &[Region], out: &mut OwnedVec<'static, Region>) -> bool {
            if sub != CHOICE_TR || sup != DECODE_TR {
                return false;
            }
            match self.mode {
                0 => {
                    let Some(&first) = sub_slots.first() else { return false };
                    out.push_in(first);
                    true
                }
                1 => {
                    out.push_in(Region::Static);
                    true
                }
                _ => false,
            }
        }
    }

    /// Wave 19B (2): `binding` resolves a supertrait's own lifetime slots via `Cx::supers` for
    /// supertrait associated-type equalities like `where P: Choice<'a, Error = &'a u8>` where
    /// `Choice<'a>: Decode<'a>` declares `type Error` (`spki`, `pkcs8`, `tracing-subscriber`,
    /// `derivative`, `backon` `[NoContainer]`).
    /// - POSITIVE 1: `Choice<'a>: Decode<'a>` lays `<P as Decode<'a>>::Error == &'a u8` as `[Param(0), Param(0)]`.
    /// - POSITIVE 2: `Choice<'a>: Decode<'static>` maps `Decode`'s own slot to `Region::Static` (`[Static, Param(0)]`).
    /// - NEGATIVE CONTROL: when `SuperSlots::resolve` returns `false` (ambiguous / `Other`), laying
    ///   refuses with `RegionsRefusal::Region(RegionError::Length { .. })` (never guesses).
    #[test]
    fn supertrait_binding_resolves_ancestor_lifetime_slots() {
        let run_mode = |mode: u8| -> Result<HeadRegions<Mem>, RegionsRefusal> {
            let low = lower("fn f<'a, P>() where P: Choice<'a, Error = &'a u8> {}");
            let v = low.view();
            let scope = Scope::item(&v, None, 0, a())?;
            let mut tys = PortableTys::new_in(a());
            let p = crate::must_ok(tys.intern(PNode::Param(0)), "P");
            let u8_ = crate::must_ok(tys.intern(PNode::Uint(UintTy::U8)), "u8");
            let ref_u8 = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, u8_)), "&u8");
            let args = crate::must_ok(tys.intern_list(&[p]), "args");
            let where_rows = crate::must_ok(v.rows(v.list(head::WHERE)), "where rows");
            let first_where = *crate::must_some(where_rows.first(), "first where");
            let lf::WherePred::Type { binder, ty, bounds } = crate::must_ok(lf::WherePred::decode(first_where), "where pred") else {
                panic!("expected type where pred");
            };
            let bound_rows = crate::must_ok(v.rows(bounds), "bound rows");
            let first_bound = *crate::must_some(bound_rows.first(), "first bound");
            let lf::Bound::Trait { ty: path, binder: inner, .. } = crate::must_ok(lf::Bound::decode(first_bound), "trait bound") else {
                panic!("expected trait bound");
            };
            let seg = last_segment(&v, path)?;
            let binders = Binders::outer(binder).with(inner)?;
            let preds_scope = Scope::item(&v, None, 0, a())?;
            let mut preds = Preds::new_in(preds_scope);
            preds.push(PClause::Trait { trait_: CHOICE_TR, args }, Src::Trait { on: On::Written(ty), bound: path, binders });
            let terms = binding_terms(&v, &seg, a())?;
            let first_term = *crate::must_some(terms.first(), "Error binding term");
            preds.push(
                PClause::Projection { trait_: DECODE_TR, args, name: Name::of("Error"), term: ref_u8 },
                Src::Binding { of: 0, term: first_term.0, gat: first_term.1 },
            );
            let supers = MockSupers { mode };
            let c = Cx { v: &v, facts: &SuperFacts, supers: Some(&supers), written: &Syntax, scope: &scope, made: &[], alloc: a() };
            clause_regions(&c, &mut tys, &preds, scope.params(), None)
        };

        let ok_fwd = crate::must_ok(run_mode(0), "POSITIVE 1: Choice<'a>: Decode<'a> lays cleanly");
        assert!(ok_fwd.clauses.len() == 2, "POSITIVE 1: expected 2 clauses");
        assert!(
            ok_fwd.clauses.get(1).is_some_and(|c| c.col.as_slice() == [Region::Param(0), Region::Param(0)]),
            "POSITIVE 1: Decode<'a>::Error == &'a u8 must have ['a, 'a]"
        );

        let ok_static = crate::must_ok(run_mode(1), "POSITIVE 2: Choice<'a>: Decode<'static> lays cleanly");
        assert!(
            ok_static.clauses.get(1).is_some_and(|c| c.col.as_slice() == [Region::Static, Region::Param(0)]),
            "POSITIVE 2: Decode<'static>::Error == &'a u8 must have ['static, 'a]"
        );

        let err_reject = run_mode(2);
        assert!(
            matches!(err_reject, Err(RegionsRefusal::Region(RegionError::Length { want: 2, got: 1, .. }))),
            "NEGATIVE CONTROL: rejected supertrait mapping must refuse cleanly with Length: {err_reject:?}"
        );
    }
}
