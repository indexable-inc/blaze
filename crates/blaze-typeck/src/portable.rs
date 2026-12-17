//! The portable type form: what a world's answer and the body's record hold (typeck.md,
//! "`TypeCtx`: what is asked of blaze-ty"). Items by key, generic parameters by index, children
//! before parents in one node column, lists of children in one side column. Becomes blaze-ty's
//! portable type table; what this crate needs of it is exactly this shape.

use blaze_own::{Alloc, CloneIn, DropWith, LinearGuard, Vec, blaze_int::Cast};
use blaze_own::cap::Vec as CapVec;
use crate::{scratch_vec, table_index, u32_to_usize};
use crate::checked_record::{float_tag, mutbl_tag};

use crate::error::{CheckError, Malformed, table_alloc};
use crate::hash::{ContentHash, StableHasher};
use crate::ids::{ExprId, FloatTy, FnPtrHeader, IntTy, ItemKey, List, Mutbl, Name, RecordSchema, UintTy};
use crate::intern::ListIndex;
use blaze_hash::HashMap;
use blaze_own::Box;
use core::cell::{Cell, RefCell};
use core::hash::BuildHasher;

/// A type of a portable table, by its node's index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PTy(pub u32);

const _: () = assert!(core::mem::size_of::<PTy>() == 4);

impl PTy {
    /// The whole table's length must fit in a u32 after insertion. This also
    /// keeps the vacant ordinal out of both own and overlay node IDs.
    fn from_parts(base: usize, own: usize) -> Result<Self, CheckError> {
        let index = table_index(base.checked_add(own).ok_or_else(|| table_full(Full))?)?;
        if index == u32::MAX {
            return Err(table_full(Full));
        }
        Ok(PTy(index))
    }
}

/// One node of a portable type. Its children are `PTy`s of the same table with smaller indices.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PNode {
    Bool,
    Char,
    Int(IntTy),
    Uint(UintTy),
    Float(FloatTy),
    Str,
    Never,
    /// Elements in the list column; `()` is the empty tuple.
    Tuple(List),
    /// Structural record: canonical schema hash and field types in sorted name order.
    Record(RecordSchema, List),
    /// Structural union members in canonical order.
    Union(List),
    Ref(Mutbl, PTy),
    /// `&out T` or `&out [T]`: write-only definite-initialization output reference.
    OutRef(PTy),
    Ptr(Mutbl, PTy),
    /// `[elem; len]`: `len` a `ConstValue` of `usize`, a `ConstParam`, or (in a body's types
    /// only) an `Infer` hole.
    Array(PTy, PTy),
    Slice(PTy),
    /// A pattern type `base is PAT` (typeck.md, "Pattern types"): either
    /// - a range pattern (`PortableTys::pattern`): the values of `base` in `ranges`, a list of
    ///   `ConstValue` terms in pairs, `start ..= end` each, canonical (sorted, merged,
    ///   `start > end` a wrapping range; for a raw pointer the values are `usize`s of its address),
    /// - or a finite const value-set pattern (`PortableTys::pattern_const_set`, `T is in CONST`):
    ///   a leading `PNode::Never` sentinel followed by canonical sorted, deduplicated
    ///   `ConstValue { ty: u128, bits: digest }` member digests.
    /// Equal only to a pattern type with the same base and canonical pattern list; never to its
    /// base.
    Pat(PTy, List),
    /// An ADT and its generic arguments.
    Adt(ItemKey, List),
    /// A fn item (or a ctor) and its generic arguments.
    FnDef(ItemKey, List),
    /// A fn pointer: the inputs, then the output last; its ABI and safety.
    FnPtr(List, FnPtrHeader),
    /// A closure (the Reference, "Closure types": each closure expression has its own type):
    /// `owner` the item whose body holds the expression, `ordinal` its index among that body's
    /// closure expressions in `ExprId` order, `args` the owner's generic arguments in scope
    /// (`Param(0..n)` in the owner's own record). Its signature and kind are facts, not
    /// identity: the owner's `Checked::closures[ordinal]`, `Question::Closure` from elsewhere.
    Closure { owner: ItemKey, ordinal: u32, args: List },
    /// An async block's future, by its expression: its output and its interior
    /// (`TyView::Future`).
    Future(ExprId, PTy, PTy),
    /// An async block's future of another body (the sibling of `Closure`): `owner`'s body,
    /// its ordinal among that body's `Expr::AsyncBlock`s in expression order (blaze-build
    /// `coroutines_in`), the owner's generic arguments. Output and interior are facts:
    /// `World::coroutine`.
    Coroutine { owner: ItemKey, ordinal: u32, args: List },
    /// A generic parameter of the item, by its index in the item's generics (parents first;
    /// a trait's `Self` is index 0).
    Param(u32),
    /// `<args[0] as trait<args[1..]>>::name`.
    Alias { trait_: ItemKey, name: Name, args: List },
    /// An opaque type (`impl Trait`) and its arguments.
    Opaque(ItemKey, List),
    /// A hole (`_`): only in types written in the body.
    Infer,
    /// The error type: a type error already reported.
    Error,
    /// A value of a const generic (an array length, a const argument): its type, a `Bool`,
    /// `Char`, `Int` or `Uint` node, and its bits, little-endian as consteval writes them; or,
    /// under `adt_const_params`, an `Adt` node of a fieldless enum and its variant's index
    /// (made only by [`PortableTys::variant_value`]: the enum's key types the index).
    ConstValue { ty: PTy, bits: u128 },
    /// A const generic parameter of the item, by its index in the item's generics (as `Param`).
    ConstParam(u32),
    /// A trait object `dyn ..` (typeck.md, "Trait objects"): its predicates, an `ExTrait`
    /// first if it has a principal, then `ExProj`s by (trait, name), then `ExAuto`s by key,
    /// no repeats: the one form [`PortableTys::dynamic`] makes. Regions are erased.
    Dynamic(List),
    /// A trait object's principal: the trait and its arguments after `Self`.
    ExTrait(ItemKey, List),
    /// A trait object's `name = term` of `trait_` (the principal or a supertrait): the
    /// trait's arguments after `Self`.
    ExProj { trait_: ItemKey, name: Name, args: List, term: PTy },
    /// A trait object's auto trait (`+ Send`).
    ExAuto(ItemKey),
    /// An extern type (`extern { type T; }`, feature `extern_types`; core's `Code`, which
    /// `FnPtr::as_ptr` points to), by its item: equal only to itself; no size and no alignment
    /// (neither `Sized` nor `MetaSized`), so a pointer to it is thin; no fields, no drop glue;
    /// no auto trait unless an impl says so (rustc's `ty::Foreign`). A leaf: no children.
    Foreign(ItemKey),
}

/// A borrowed portable table: a base (the shared table as it stood, read in place) and the
/// nodes and list entries after it (a body's own, numbered on from the base's lengths; empty
/// for a table read whole). One numbering over both: `PTy(i)` below the base's length is the
/// base's node `i`, from it up the own node `i - base`; a list lies wholly in one part. The
/// parts are private, so no reader can take the base for the whole table.
///
/// LIVE (lane VH, 2026-11-17): a view of a table over [`Stable`] columns
/// ([`PortableTys::new_stable`]) also holds the column itself, so a type interned through
/// `&self` AFTER the view was taken is readable through it: a lookup indexes the snapshot as
/// before and reads the column only past the snapshot's end (one never-taken branch for a body
/// that imports nothing). The lengths (`len`, `lists_len`) and the walks (`nodes`, `lists`) are
/// the snapshot's: a later entry is found by its id, never by counting.
#[derive(Clone, Copy, Debug)]
pub struct PTys<'a> {
    // These columns describe occurrences, never interned type identities.
    pub(crate) block_hazards: &'a [(ExprId, blaze_zir::UnsafeHazards)],
    pub(crate) fn_hazards: Option<blaze_zir::UnsafeHazards>,
    pub(crate) is_patterns: &'a [(ExprId, blaze_zir::body::view::IsPatternExpr)],
    pub(crate) callables: &'a [(ExprId, crate::effect_row::Callable)],
    pub(crate) param_callables: &'a [(usize, crate::effect_row::Callable)],
    default_slot: Option<usize>,
    nodes: Col<'a, PNode>,
    lists: Col<'a, PTy>,
    record_schemas: Col<'a, (RecordSchema, List)>,
    record_names: Col<'a, Name>,
    record_defaults: Col<'a, (PTy, u64)>,
    // Kept snapshots have no index. A live table's index covers later registrations too.
    schema_index: Option<&'a PortableTys<'a>>,
}

/// Identity for a memo scoped to the lifetime of the borrowed columns.
/// An ordinal depends on all five columns, including the overlay split.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct MemoIdentity([[usize; 6]; 5]);

/// Bootstrap captures a delta by skipping the previous snapshot's row count. Seek
/// by ordinal before resolving names, so skipping a shared prefix costs O(1).
struct RecordSchemas<'a> {
    rows: Col<'a, (RecordSchema, List)>,
    names: Col<'a, Name>,
    remaining: core::ops::Range<usize>,
}

impl<'a> Iterator for RecordSchemas<'a> {
    type Item = (RecordSchema, &'a [Name]);

    fn next(&mut self) -> Option<Self::Item> {
        self.nth(0)
    }

    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let i = self.remaining.nth(n)?;
        let &(schema, list) = self.rows.at(i..i.checked_add(1)?)?.first()?;
        // Registration publishes a row only after its whole list. Kept views
        // also check the base split before exposing these columns.
        Some((schema, self.names.list(list)?))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.remaining.size_hint()
    }
}

/// One column of a [`PTys`]: the base's part and the own part as they stood (one numbering),
/// and, for a stable table, the column they are a prefix of.
#[derive(Clone, Copy, Debug)]
struct Col<'a, T> {
    base: &'a [T],
    own: &'a [T],
    live: Option<Live<'a, T>>,
}

/// A [`Stable`] column a view reads past its snapshot: its element `i` is the view's entry
/// `from + i` (`from`: the start of the part the column holds, 0 for a table of its own).
/// Entries never move once written ([`Stable`]'s promise), so what it reads stays read.
#[derive(Clone, Copy)]
struct Live<'a, T> {
    col: &'a dyn Stable<T>,
    from: usize,
}

impl<T> core::fmt::Debug for Live<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Live").field("from", &self.from).field("len", &self.col.as_slice().len()).finish()
    }
}

impl<'a, T> Col<'a, T> {
    const EMPTY: Col<'a, T> = Col { base: &[], own: &[], live: None };

    fn list(&self, list: List) -> Option<&'a [T]> {
        let end = list.start.checked_add(list.len)?;
        self.at(u32_to_usize(list.start)..u32_to_usize(end))
    }

    fn memo_identity(&self) -> [usize; 6] {
        let (live, from) = match &self.live {
            Some(l) => (core::ptr::from_ref(l.col).cast::<()>().addr(), l.from),
            None => (0, 0),
        };
        [self.base.as_ptr().addr(), self.base.len(), self.own.as_ptr().addr(),
            self.own.len(), live, from]
    }

    /// The snapshot's length.
    #[inline]
    fn len(&self) -> usize {
        self.base.len() + self.own.len()
    }

    /// The length with the live column as it stands (the snapshot's without one).
    fn len_now(&self) -> usize {
        match &self.live {
            Some(l) => self.len().max(l.from + l.col.as_slice().len()),
            None => self.len(),
        }
    }

    /// THE ONE READ of a column: the entries in `r`, from the base's part, the own part, or,
    /// past the snapshot, the live column; `None` past all of them or across the base's end (a
    /// list never straddles it, and one appended after the snapshot lies wholly past it).
    #[inline]
    fn at(&self, r: core::ops::Range<usize>) -> Option<&'a [T]> {
        let b = self.base.len();
        if r.end <= b {
            return self.base.get(r);
        }
        let own = r.start.checked_sub(b)?..r.end - b;
        if own.end <= self.own.len() {
            return self.own.get(own);
        }
        let live = self.live.as_ref()?;
        let col: &'a dyn Stable<T> = live.col;
        col.as_slice().get(r.start.checked_sub(live.from)?..r.end.checked_sub(live.from)?)
    }
}

impl<'a> PTys<'a> {
    pub(crate) fn with_hazards(
        self, blocks: &'a [(ExprId, blaze_zir::UnsafeHazards)], function: Option<blaze_zir::UnsafeHazards>,
    ) -> Self {
        Self { block_hazards: blocks, fn_hazards: function, ..self }
    }

    pub(crate) fn with_is_patterns(self, patterns: &'a [(ExprId, blaze_zir::body::view::IsPatternExpr)]) -> Self {
        Self { is_patterns: patterns, ..self }
    }

    pub(crate) fn with_param_default(self, slot: usize) -> Self {
        Self { default_slot: Some(slot), ..self }
    }

    pub(crate) fn param_default(self) -> Option<usize> {
        self.default_slot
    }

    pub(crate) fn callable(&self, expr: ExprId) -> Option<crate::effect_row::Callable> {
        crate::effect_row::contract(self.callables, expr)
    }

    pub(crate) fn collect_children(
        &self, node: PNode, out: &mut blaze_own::cap::Vec<PTy>,
    ) -> Result<(), CheckError> using alloc: Alloc<'_> {
        self.collect_bounded(node, out, usize::MAX, crate::error::Limit::Steps)
    }

    /// Stop before allocating space for a child beyond the caller's budget.
    pub(crate) fn collect_bounded(
        &self, node: PNode, out: &mut CapVec<PTy>, mut remaining: usize, limit: crate::error::Limit,
    ) -> Result<(), CheckError> using alloc: Alloc<'_> {
        let mut sink = ChildSink {
            push: |p| {
                remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(limit))?;
                with alloc = alloc { out.try_push(p) }.map_err(|r| table_alloc(r.why))
            },
            result: Ok(()),
        };
        self.children_of(node, &mut sink)?;
        sink.result
    }

    /// Appends every child in declaration order. A projection's arguments precede its term.
    pub fn children_of(self, node: PNode, out: &mut impl Extend<PTy>) -> Result<(), CheckError> {
        let children = |list: List| {
            let entries = self.list(list)?;
            if entries.len() > crate::machine::MAX_TYPE_STEPS {
                return Err(CheckError::Limit(crate::error::Limit::Steps));
            }
            Ok(entries.iter().copied())
        };
        match node {
            PNode::Dynamic(l) if u32_to_usize(l.len) > MAX_OBJECT_PREDS => {
                return Err(CheckError::Limit(crate::error::Limit::ObjectPreds));
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) | PNode::FnDef(_, l) | PNode::FnPtr(l, _)
            | PNode::Opaque(_, l) | PNode::Closure { args: l, .. } | PNode::Coroutine { args: l, .. }
            | PNode::Alias { args: l, .. } | PNode::Dynamic(l) | PNode::ExTrait(_, l) => {
                out.extend(children(l)?);
            }
            PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => out.extend([t]),
            PNode::Future(_, a, b) | PNode::Array(a, b) => out.extend([a, b]),
            PNode::Pat(base, ranges) => {
                let values = children(ranges)?;
                out.extend([base]);
                out.extend(values);
            }
            PNode::ExProj { args, term, .. } => {
                out.extend(children(args)?);
                out.extend([term]);
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
            | PNode::Never | PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer | PNode::Error | PNode::ExAuto(_)
            | PNode::Foreign(_) => {}
        }
        Ok(())
    }

    /// The empty table.
    pub const EMPTY: PTys<'static> = PTys {
        block_hazards: &[],
        fn_hazards: None,
        is_patterns: &[],
        callables: &[],
        param_callables: &[],
        default_slot: None,
        nodes: Col::EMPTY,
        lists: Col::EMPTY,
        record_schemas: Col::EMPTY,
        record_names: Col::EMPTY,
        record_defaults: Col::EMPTY,
        schema_index: None,
    };

    /// A table held in two columns, nodes and list entries.
    pub const fn flat(nodes: &'a [PNode], lists: &'a [PTy]) -> PTys<'a> {
        PTys {
            nodes: Col { base: nodes, own: &[], live: None },
            lists: Col { base: lists, own: &[], live: None },
            record_schemas: Col::EMPTY,
            record_names: Col::EMPTY,
            record_defaults: Col::EMPTY,
            schema_index: None,
            block_hazards: &[],
            fn_hazards: None,
            is_patterns: &[],
            callables: &[],
            param_callables: &[],
            default_slot: None,
        }
    }

    pub(crate) const fn flat_with_record_defaults(
        nodes: &'a [PNode],
        lists: &'a [PTy],
        record_schemas: &'a [(RecordSchema, List)],
        record_names: &'a [Name],
        record_defaults: &'a [(PTy, u64)],
    ) -> PTys<'a> {
        PTys {
            nodes: Col { base: nodes, own: &[], live: None },
            lists: Col { base: lists, own: &[], live: None },
            record_schemas: Col { base: record_schemas, own: &[], live: None },
            record_names: Col { base: record_names, own: &[], live: None },
            record_defaults: Col { base: record_defaults, own: &[], live: None },
            schema_index: None,
            block_hazards: &[],
            fn_hazards: None,
            is_patterns: &[],
            callables: &[],
            param_callables: &[],
            default_slot: None,
        }
    }

    /// The base `base` with `own_nodes` and `own_lists` numbered on after it. The base's
    /// snapshot only: a base under an overlay does not grow while the overlay lives.
    pub(crate) const fn overlay(
        base: PTys<'a>,
        own_nodes: &'a [PNode],
        own_lists: &'a [PTy],
        own_record_schemas: &'a [(RecordSchema, List)],
        own_record_names: &'a [Name],
        own_record_defaults: &'a [(PTy, u64)],
    ) -> PTys<'a> {
        PTys {
            nodes: Col { base: base.nodes.base, own: own_nodes, live: None },
            lists: Col { base: base.lists.base, own: own_lists, live: None },
            record_schemas: Col { base: base.record_schemas.base, own: own_record_schemas, live: None },
            record_names: Col { base: base.record_names.base, own: own_record_names, live: None },
            record_defaults: Col { base: base.record_defaults.base, own: own_record_defaults, live: None },
            schema_index: None,
            ..base
        }
    }

    /// This view reading on past its snapshot in `nodes`, `lists`, `record_schemas`,
    /// `record_names` and `record_defaults`, the columns its last part is a prefix of: the own
    /// part of an overlay (`over`), else the whole table.
    fn with_live(
        mut self,
        over: bool,
        nodes: &'a dyn Stable<PNode>,
        lists: &'a dyn Stable<PTy>,
        record_schemas: &'a dyn Stable<(RecordSchema, List)>,
        record_names: &'a dyn Stable<Name>,
        record_defaults: &'a dyn Stable<(PTy, u64)>,
    ) -> PTys<'a> {
        let (nf, lf, rsf, rnf, rdf) = if over {
            (
                self.nodes.base.len(),
                self.lists.base.len(),
                self.record_schemas.base.len(),
                self.record_names.base.len(),
                self.record_defaults.base.len(),
            )
        } else {
            (0, 0, 0, 0, 0)
        };
        self.nodes.live = Some(Live { col: nodes, from: nf });
        self.lists.live = Some(Live { col: lists, from: lf });
        self.record_schemas.live = Some(Live { col: record_schemas, from: rsf });
        self.record_names.live = Some(Live { col: record_names, from: rnf });
        self.record_defaults.live = Some(Live { col: record_defaults, from: rdf });
        self
    }

    /// The node of `t`, borrowed; `None` past the table.
    #[inline]
    pub fn get(&self, t: PTy) -> Option<&'a PNode> {
        let i = u32_to_usize(t.0);
        self.nodes.at(i..i.checked_add(1)?)?.first()
    }

    /// The number of nodes in the snapshot (a live view may read later ones by id).
    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether the table has no node.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The number of nodes in the base (the first own node's index).
    pub fn base_len(&self) -> usize {
        self.nodes.base.len()
    }

    /// Every node of the snapshot, in index order (`PTy(0)` first).
    pub fn nodes(&self) -> impl Iterator<Item = &'a PNode> + Clone + 'a {
        self.nodes.base.iter().chain(self.nodes.own.iter())
    }

    /// Every list entry of the snapshot, in the list column's order.
    pub fn lists(&self) -> impl Iterator<Item = &'a PTy> + Clone + 'a {
        self.lists.base.iter().chain(self.lists.own.iter())
    }

    /// The number of list entries in the snapshot (the list column's length).
    pub fn lists_len(&self) -> usize {
        self.lists.len()
    }

    /// The number of nodes now: the snapshot's, or a live view's column's as it stands (for a
    /// bound over what an id may reach; never a count to walk, which is the snapshot's).
    pub fn len_now(&self) -> usize {
        self.nodes.len_now()
    }

    /// [`PTys::len_now`] for the list entries.
    pub fn lists_len_now(&self) -> usize {
        self.lists.len_now()
    }

    /// The list entry at `i` of the list column; `None` past it.
    #[inline]
    pub fn list_slot(&self, i: usize) -> Option<PTy> {
        self.lists.at(i..i.checked_add(1)?)?.first().copied()
    }

    /// The list entries in `r`; `None` when `r` is not within one part of the column (a list
    /// never straddles the base's end).
    pub fn list_at(&self, r: core::ops::Range<usize>) -> Option<&'a [PTy]> {
        self.lists.at(r)
    }

    pub(crate) fn memo_identity(&self) -> MemoIdentity {
        MemoIdentity([
            self.nodes.memo_identity(),
            self.lists.memo_identity(),
            self.record_schemas.memo_identity(),
            self.record_names.memo_identity(),
            self.record_defaults.memo_identity(),
        ])
    }

    /// The table's identity while it is borrowed: two views of one table are one identity. For
    /// a memo only; never part of a key, a record or an output. Two overlays of one base
    /// differ in their own parts' addresses (an empty own part has nothing to tell apart). A
    /// live view's later entries are of the same table (they never change an earlier entry),
    /// so a memo by identity stays true while it grows.
    pub fn identity(&self) -> (usize, usize) {
        (self.nodes.base.as_ptr().addr(), self.nodes.own.as_ptr().addr())
    }

    /// The node of `t`.
    pub fn node(&self, t: PTy) -> Result<PNode, CheckError> {
        match self.get(t) {
            Some(n) => Ok(*n),
            None => Err(CheckError::Malformed(Malformed::TypeOrder { node: t.0, child: t.0 })),
        }
    }

    /// The value of the const term `t` when it is a `ConstValue` that fits in a `u64` (an array
    /// length once its item is instantiated); `None` for a parameter, a hole or anything else.
    pub fn value_u64(&self, t: PTy) -> Option<u64> {
        let PNode::ConstValue { bits, .. } = self.get(t)? else { return None };
        u64::try_from(*bits).ok()
    }

    /// The children of a list.
    pub fn list(&self, l: List) -> Result<&'a [PTy], CheckError> {
        match self.list_slice(l) {
            Some(s) => Ok(s),
            None => Err(CheckError::Malformed(Malformed::List {
                column: "types.lists",
                start: l.start,
                len: l.len,
            })),
        }
    }

    pub(crate) fn list_slice(&self, l: List) -> Option<&'a [PTy]> {
        self.lists.list(l)
    }

    fn find_record_schema_list(&self, schema: RecordSchema) -> Option<List> {
        match self.schema_index {
            Some(table) => table.own.schema(schema).or_else(|| table.base.and_then(|b| b.own.schema(schema))),
            None => self.record_schema_rows().find(|&&(s, _)| s == schema).map(|&(_, list)| list),
        }
    }

    /// Canonical sorted field names registered for `schema`, if present in this table.
    pub fn record_names(&self, schema: RecordSchema) -> Option<&'a [Name]> {
        let list = self.find_record_schema_list(schema)?;
        if list.len == 0 {
            return Some(&[]);
        }
        self.record_names.list(list)
    }

    /// Canonical field index of `name` in `schema`, if registered.
    pub fn record_field_index(&self, schema: RecordSchema, name: Name) -> Option<u32> {
        let names = self.record_names(schema)?;
        names.iter().position(|&n| n == name).and_then(|i| u32::try_from(i).ok())
    }

    /// Every registered `(RecordSchema, &[Name])` in this view (base then own).
    pub fn record_schemas(&self) -> impl Iterator<Item = (RecordSchema, &'a [Name])> + 'a {
        RecordSchemas { rows: self.record_schemas, names: self.record_names, remaining: 0..self.record_schemas_len() }
    }

    /// Number of record schema rows in the snapshot.
    pub fn record_schemas_len(&self) -> usize {
        self.record_schemas.len()
    }

    /// Number of record field name entries in the snapshot.
    pub fn record_names_len(&self) -> usize {
        self.record_names.len()
    }

    /// Every `(RecordSchema, List)` row in the snapshot (base then own).
    pub fn record_schema_rows(&self) -> impl Iterator<Item = &'a (RecordSchema, List)> + Clone + 'a {
        self.record_schemas.base.iter().chain(self.record_schemas.own.iter())
    }

    /// Every record field name entry in the snapshot (base then own).
    pub fn record_names_iter(&self) -> impl Iterator<Item = &'a Name> + Clone + 'a {
        self.record_names.base.iter().chain(self.record_names.own.iter())
    }

    /// Owner-scoped defaults tag for record node `ty` (0 if untagged or not a record with defaults).
    #[inline]
    pub fn record_defaults_tag(&self, ty: PTy) -> u64 {
        // intern_tagged_record appends in node order. Encoding asks once per node,
        // so a linear search here would be quadratic in the number of defaults.
        let rows = &self.record_defaults;
        let part = match &rows.live {
            Some(live) if live.from == 0 || u32_to_usize(ty.0) >= self.nodes.base.len() => live.col.as_slice(),
            Some(_) | None if u32_to_usize(ty.0) < self.nodes.base.len() => rows.base,
            Some(_) | None => rows.own,
        };
        let i = part.partition_point(|row| row.0 < ty);
        part.get(i).filter(|row| row.0 == ty).map_or(0, |row| row.1)
    }

    /// Number of record default tag rows in the snapshot.
    pub fn record_defaults_len(&self) -> usize {
        self.record_defaults.len()
    }

    /// Every `(PTy, u64)` record defaults row in the snapshot (base then own).
    pub fn record_defaults_iter(&self) -> impl Iterator<Item = &'a (PTy, u64)> + Clone + 'a {
        self.record_defaults.base.iter().chain(self.record_defaults.own.iter())
    }

    /// Extracts the base type and canonical sorted 128-bit member digests of a finite const
    /// value-set pattern type constructed by [`PortableTys::pattern_const_set`]; returns `None`
    /// for range patterns or any other node.
    pub fn const_set_parts(&self, pat: PTy) -> Option<(PTy, [u128; MAX_PATTERN_SET_MEMBERS], usize)> {
        let PNode::Pat(base, list) = *self.get(pat)? else { return None };
        let (&tag, members) = self.lists.list(list)?.split_first()?;
        if members.is_empty() || members.len() > MAX_PATTERN_SET_MEMBERS {
            return None;
        }
        if base >= pat || tag >= pat || !matches!(self.get(tag), Some(PNode::Never)) {
            return None;
        }
        let mut out = [0u128; MAX_PATTERN_SET_MEMBERS];
        let mut previous = None;
        for (slot, &item) in out.iter_mut().zip(members) {
            let PNode::ConstValue { ty, bits } = *self.get(item)? else { return None };
            if item >= pat || ty >= item || !matches!(self.get(ty), Some(PNode::Uint(UintTy::U128)))
                || previous.is_some_and(|value| value >= bits)
            {
                return None;
            }
            *slot = bits;
            previous = Some(bits);
        }
        Some((base, out, members.len()))
    }

    /// Whether `sub` and `sup` are canonical finite const value-set pattern types over the same
    /// base type with `members(sub) ⊆ members(sup)` (`(SemVer is in OLD) <: (SemVer is in ALL)`).
    pub fn const_set_is_subset(&self, sub: PTy, sup: PTy) -> bool {
        let Some((sub_base, sub_digests, sub_n)) = self.const_set_parts(sub) else { return false };
        let Some((sup_base, sup_digests, sup_n)) = self.const_set_parts(sup) else { return false };
        let (Some(sub_slice), Some(sup_slice)) = (sub_digests.get(..sub_n), sup_digests.get(..sup_n)) else {
            return false;
        };
        sub_base == sup_base && sorted_digests_is_subset(sub_slice, sup_slice)
    }
}

/// Hashed as one table (base then own), so an overlay hashes as the copy it stands for.
impl ContentHash for PTys<'_> {
    fn hash_into(&self, h: &mut StableHasher) {
        hash_table_len(h, self.len(), self.record_schemas_len(), self.record_names_len());
        for (i, n) in self.nodes().enumerate() {
            hash_node(n, h);
            if matches!(n, PNode::Record(..)) {
                let tag = u32::try_from(i).map_or(0, |idx| self.record_defaults_tag(PTy(idx)));
                h.u64(tag);
            }
        }
        h.u64(Cast::<usize, u64>::widen(self.lists_len()));
        for t in self.lists() {
            h.u32(t.0);
        }
        hash_record_columns(
            h,
            self.record_schemas_len(),
            self.record_schema_rows().map(|&(s, l)| [s.0, u64::from(l.start) | (u64::from(l.len) << 32)]),
            self.record_names_len(),
            self.record_names_iter().map(|n| n.0),
        );
    }
}

/// Node ordinals fit in u32. Flag the optional suffix in the length word
/// so the next hashed value cannot be mistaken for this table's metadata.
fn hash_table_len(h: &mut StableHasher, nodes: usize, rows: usize, fields: usize) {
    let has_metadata = u64::from(rows != 0 || fields != 0);
    h.u64(Cast::<usize, u64>::widen(nodes) | (has_metadata << 63));
}

/// Bind the field lookup table as well as the record nodes. Preserve the
/// existing digest for tables that have no record metadata.
fn hash_record_columns(
    h: &mut StableHasher,
    rows: usize,
    schemas: impl Iterator<Item = [u64; 2]>,
    fields: usize,
    names: impl Iterator<Item = u64>,
) {
    if rows == 0 && fields == 0 {
        return;
    }
    h.u64(Cast::<usize, u64>::widen(rows));
    for [schema, list] in schemas {
        h.u64(schema);
        h.u64(list);
    }
    h.u64(Cast::<usize, u64>::widen(fields));
    for name in names {
        h.u64(name);
    }
}

impl ContentHash for PTy {
    fn hash_into(&self, h: &mut StableHasher) {
        h.u32(self.0);
    }
}

fn hash_list(l: List, h: &mut StableHasher) {
    h.u32(l.start);
    h.u32(l.len);
}

/// Pushes the children of `n` in `t` onto `out` in order (a list's terms in order; a
/// `ConstValue`'s type too; a `Future` skipped, as record conversion refuses it): the one walk
/// order of a record's terms, for converting them (infer/facts.rs) and for hashing them
/// (world.rs `Hashes`).
pub(crate) fn node_children(
    t: PTys<'_>, n: PNode, out: &mut blaze_own::cap::Vec<u32>,
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    if matches!(n, PNode::Future(..)) {
        return Ok(());
    }
    let mut ids = ChildSink {
        push: |p: PTy| with alloc = alloc { out.try_push(p.0) }.map_err(|r| table_alloc(r.why)),
        result: Ok(()),
    };
    t.children_of(n, &mut ids)?;
    ids.result
}

// The external children_of contract uses Extend. Remember its first allocation
// failure even for nodes which emit their children in more than one batch.
struct ChildSink<F> {
    push: F,
    result: Result<(), CheckError>,
}

impl<F: FnMut(PTy) -> Result<(), CheckError>> Extend<PTy> for ChildSink<F> {
    fn extend<I: IntoIterator<Item = PTy>>(&mut self, iter: I) {
        if self.result.is_ok() {
            self.result = iter.into_iter().try_for_each(&mut self.push);
        }
    }
}

/// The content of one node, its children by index.
pub(crate) fn hash_node(n: &PNode, h: &mut StableHasher) {
    match *n {
        PNode::Bool => h.tag(0),
        PNode::Char => h.tag(1),
        PNode::Int(i) => {
            h.tag(2);
            h.tag(i.code_u8());
        }
        PNode::Uint(u) => {
            h.tag(3);
            h.tag(u.code_u8());
        }
        PNode::Float(f) => {
            h.tag(4);
            h.tag(float_tag(f));
        }
        PNode::Str => h.tag(5),
        PNode::Never => h.tag(6),
        PNode::Tuple(l) => {
            h.tag(7);
            hash_list(l, h);
        }
        PNode::Ref(m, t) => {
            h.tag(8);
            h.tag(mutbl_tag(m));
            h.u32(t.0);
        }
        PNode::Ptr(m, t) => {
            h.tag(9);
            h.tag(mutbl_tag(m));
            h.u32(t.0);
        }
        PNode::Array(t, n) => {
            h.tag(10);
            h.u32(t.0);
            h.u32(n.0);
        }
        PNode::Slice(t) => {
            h.tag(11);
            h.u32(t.0);
        }
        PNode::Pat(t, l) => {
            h.tag(24);
            h.u32(t.0);
            hash_list(l, h);
        }
        PNode::Adt(k, l) => {
            h.tag(12);
            h.u128(k.0);
            hash_list(l, h);
        }
        PNode::FnDef(k, l) => {
            h.tag(13);
            h.u128(k.0);
            hash_list(l, h);
        }
        PNode::FnPtr(l, hdr) => {
            h.tag(14);
            hash_list(l, h);
            h.u32(u32::from(hdr.bits()));
        }
        PNode::Closure { owner, ordinal, args } => {
            h.tag(15);
            h.u128(owner.0);
            h.u32(ordinal);
            hash_list(args, h);
        }
        PNode::Param(i) => {
            h.tag(16);
            h.u32(i);
        }
        PNode::Alias { trait_, name, args } => {
            h.tag(17);
            h.u128(trait_.0);
            h.u64(name.0);
            hash_list(args, h);
        }
        PNode::Opaque(k, l) => {
            h.tag(18);
            h.u128(k.0);
            hash_list(l, h);
        }
        PNode::Infer => h.tag(19),
        PNode::Error => h.tag(20),
        PNode::Coroutine { owner, ordinal, args } => {
            h.tag(29);
            h.u128(owner.0);
            h.u32(ordinal);
            hash_list(args, h);
        }
        PNode::Future(e, output, interior) => {
            h.tag(21);
            h.u32(e.0);
            h.u32(output.0);
            h.u32(interior.0);
        }
        PNode::ConstValue { ty, bits } => {
            h.tag(22);
            h.u32(ty.0);
            h.u128(bits);
        }
        PNode::ConstParam(i) => {
            h.tag(23);
            h.u32(i);
        }
        PNode::Dynamic(l) => {
            h.tag(25);
            hash_list(l, h);
        }
        PNode::ExTrait(k, l) => {
            h.tag(26);
            h.u128(k.0);
            hash_list(l, h);
        }
        PNode::ExProj { trait_, name, args, term } => {
            h.tag(27);
            h.u128(trait_.0);
            h.u64(name.0);
            hash_list(args, h);
            h.u32(term.0);
        }
        PNode::ExAuto(k) => {
            h.tag(28);
            h.u128(k.0);
        }
        PNode::Foreign(k) => {
            h.tag(30);
            h.u128(k.0);
        }
        PNode::Record(s, l) => {
            h.tag(31);
            h.u64(s.0);
            hash_list(l, h);
        }
        PNode::Union(l) => {
            h.tag(32);
            hash_list(l, h);
        }
        PNode::OutRef(t) => {
            h.tag(33);
            h.u32(t.0);
        }
    }
}

/// A node with its handles cleared: every handle to a term becomes `PTy(0)` and every list starts
/// at 0 (its length kept), so the shape carries what the node is and not where its children sit
/// in its table.
pub fn node_shape(n: PNode) -> PNode {
    let p = PTy(0);
    let l = |l: List| List { start: 0, len: l.len };
    match n {
        PNode::Tuple(x) => PNode::Tuple(l(x)),
        PNode::Record(s, x) => PNode::Record(s, l(x)),
        PNode::Union(x) => PNode::Union(l(x)),
        PNode::Ref(m, _) => PNode::Ref(m, p),
        PNode::OutRef(_) => PNode::OutRef(p),
        PNode::Ptr(m, _) => PNode::Ptr(m, p),
        PNode::Array(..) => PNode::Array(p, p),
        PNode::Slice(_) => PNode::Slice(p),
        PNode::Pat(_, x) => PNode::Pat(p, l(x)),
        PNode::Adt(k, x) => PNode::Adt(k, l(x)),
        PNode::FnDef(k, x) => PNode::FnDef(k, l(x)),
        PNode::FnPtr(x, hdr) => PNode::FnPtr(l(x), hdr),
        PNode::Closure { owner, ordinal, args } => PNode::Closure { owner, ordinal, args: l(args) },
        PNode::Future(e, ..) => PNode::Future(e, p, p),
        PNode::Coroutine { owner, ordinal, args } => PNode::Coroutine { owner, ordinal, args: l(args) },
        PNode::Alias { trait_, name, args } => PNode::Alias { trait_, name, args: l(args) },
        PNode::Opaque(k, x) => PNode::Opaque(k, l(x)),
        PNode::ConstValue { bits, .. } => PNode::ConstValue { ty: p, bits },
        PNode::Dynamic(x) => PNode::Dynamic(l(x)),
        PNode::ExTrait(k, x) => PNode::ExTrait(k, l(x)),
        PNode::ExProj { trait_, name, args, .. } => PNode::ExProj { trait_, name, args: l(args), term: p },
        leaf @ (PNode::Bool
        | PNode::Char
        | PNode::Int(_)
        | PNode::Uint(_)
        | PNode::Float(_)
        | PNode::Str
        | PNode::Never
        | PNode::Param(_)
        | PNode::Infer
        | PNode::Error
        | PNode::ConstParam(_)
        | PNode::ExAuto(_)
        | PNode::Foreign(_)) => leaf,
    }
}

/// The content of one node WITHOUT where its children sit in its table: every handle to a
/// term is `PTy(0)` and every list starts at 0 (its length kept), so two tables that interned
/// the same terms in different orders give one hash. The children's own digests are hashed
/// after it, in [`node_children`]'s order (world.rs `Hashes::term`). A read-list digest takes
/// this form, never [`hash_node`]'s: a store's table numbers terms in the order its run met
/// them, which is not content (the `front2_records` test's body 1, 2026-11-16: `Box::leak`'s
/// signature equal over records and over solved names, its input at `PTy(478)` in one store
/// and `PTy(486)` in the other).
pub(crate) fn hash_node_shape(n: &PNode, h: &mut StableHasher) {
    hash_node(&node_shape(*n), h);
}

/// A trait object's impl-lookup shape key: its principal trait, from its rows `l` of `t`
/// (`None`: auto traits only, or a list past the table).
pub fn object_principal(t: PTys<'_>, l: List) -> Option<ItemKey> {
    let PNode::ExTrait(k, _) = t.get(*t.list(l).ok()?.first()?)? else { return None };
    Some(*k)
}

/// The most predicates one trait object holds (a principal, its bindings, its auto traits).
pub const MAX_OBJECT_PREDS: usize = 32;

/// The order of a trait object's predicates (`PNode::Dynamic`): the principal, then bindings
/// by (trait, name), then auto traits by key. `None`: not a predicate node.
pub fn object_pred_key(n: PNode) -> Option<(u8, u128, u64)> {
    match n {
        PNode::ExTrait(..) => Some((0, 0, 0)),
        PNode::ExProj { trait_, name, .. } => Some((1, trait_.0, name.0)),
        PNode::ExAuto(k) => Some((2, k.0, 0)),
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
        | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..)
        | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
        | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
        | PNode::Dynamic(_) | PNode::Foreign(_) => None,
    }
}

/// The most ranges one pattern type holds; core writes at most two (`..0 | 1..`).
pub const MAX_PATTERN_RANGES: usize = 16;

/// The canonical form of a pattern's ranges over `width` bits (`PortableTys::pattern`): each
/// `start ..= end`, `start > end` wrapping past the maximum; returned sorted by start, merged
/// where they overlap or touch, a run ending at the maximum and one starting at zero merged
/// into one wrapping range (put first), with the count of runs. One set of values has one
/// form. `width` is 1 to 128; more than `MAX_PATTERN_RANGES` ranges is `Limit::PatternRanges`.
pub fn canonical_ranges(
    width: u32,
    ranges: &[(u128, u128)],
) -> Result<([(u128, u128); MAX_PATTERN_RANGES], usize), CheckError> {
    let limit = || CheckError::Limit(crate::error::Limit::PatternRanges);
    if width == 0 || width > 128 || ranges.len() > MAX_PATTERN_RANGES {
        return Err(limit());
    }
    let max = if width == 128 { u128::MAX } else { (1u128 << width) - 1 };
    // A wrapping range splits at the maximum, so every run here is `start <= end`.
    let mut split = [(0u128, 0u128); 2 * MAX_PATTERN_RANGES];
    let mut n = 0;
    for &(start, end) in ranges {
        let (start, end) = (start & max, end & max);
        if start <= end {
            *split.get_mut(n).ok_or_else(limit)? = (start, end);
            n += 1;
        } else {
            let Some([high, low, ..]) = split.get_mut(n..) else { return Err(limit()) };
            *high = (start, max);
            *low = (0, end);
            n += 2;
        }
    }
    let split = split.get_mut(..n).ok_or_else(limit)?;
    split.sort_unstable();
    let mut merged = [(0u128, 0u128); 2 * MAX_PATTERN_RANGES];
    let mut m = 0;
    for &(start, end) in split.iter() {
        // Sorted by start, so a run touches the last one exactly when it starts at most one
        // past its end (and the last one reaching the maximum covers everything after it).
        match merged.get_mut(..m).ok_or_else(limit)?.last_mut() {
            Some(last) if start <= last.1.saturating_add(1) => last.1 = last.1.max(end),
            Some(_) | None => {
                *merged.get_mut(m).ok_or_else(limit)? = (start, end);
                m += 1;
            }
        }
    }
    let merged = merged.get_mut(..m).ok_or_else(limit)?;
    if let [first, .., last] = merged {
        if first.0 == 0 && last.1 == max {
            first.0 = last.0;
            m -= 1;
        }
    }
    let mut out = [(0u128, 0u128); MAX_PATTERN_RANGES];
    out.get_mut(..m).ok_or_else(limit)?.copy_from_slice(merged.get(..m).ok_or_else(limit)?);
    Ok((out, m))
}

/// The most members one finite const value-set pattern type (`T is in CONST_SLICE`) holds
/// (rule 18: bounded stack canonicalization, zero heap allocation).
pub const MAX_PATTERN_SET_MEMBERS: usize = 64;

/// The canonical form of a finite const value-set pattern's 128-bit member digests
/// (`PortableTys::pattern_const_set`): sorted ascending and deduplicated into a fixed stack array,
/// with the count of distinct members. Declaration order and duplicates do not change type
/// identity. Empty slices are refused (`Malformed::EmptyPatternSet`); more than
/// `MAX_PATTERN_SET_MEMBERS` inputs is `Limit::PatternSetMembers`.
pub fn canonical_const_set(
    member_digests: &[u128],
) -> Result<([u128; MAX_PATTERN_SET_MEMBERS], usize), CheckError> {
    if member_digests.is_empty() {
        return Err(CheckError::Malformed(Malformed::EmptyPatternSet));
    }
    let limit = CheckError::Limit(crate::error::Limit::PatternSetMembers);
    let mut out = [0u128; MAX_PATTERN_SET_MEMBERS];
    let sorted = out.get_mut(..member_digests.len()).ok_or(limit)?;
    sorted.copy_from_slice(member_digests);
    sorted.sort_unstable();
    let mut n = 0;
    let mut previous = None;
    for i in 0..sorted.len() {
        let digest = *sorted.get(i).ok_or(limit)?;
        if previous != Some(digest) {
            *sorted.get_mut(n).ok_or(limit)? = digest;
            previous = Some(digest);
            n += 1;
        }
    }
    Ok((out, n))
}

/// Whether two non-empty, strictly ascending slices of canonical const-set member digests satisfy
/// `sub ⊆ sup`. Returns `false` if either slice is empty or not strictly ascending.
pub(crate) fn sorted_digests_is_subset(sub: &[u128], sup: &[u128]) -> bool {
    if sub.is_empty() || sup.is_empty() || sub.len() > sup.len() {
        return false;
    }
    let ascending = |s: &[u128]| s.iter().zip(s.iter().skip(1)).all(|(a, b)| a < b);
    if !ascending(sub) || !ascending(sup) {
        return false;
    }
    let mut remaining = sup.iter();
    sub.iter().all(|a| remaining.find(|&b| b >= a) == Some(a))
}

/// Source occurrences belong to one body's table, independent of type interning.
#[derive(Debug)]
pub(crate) struct BodyMetadata<'a> {
    pub(crate) block_hazards: Vec<(ExprId, blaze_zir::UnsafeHazards), Alloc<'a>>,
    pub(crate) fn_hazards: Option<blaze_zir::UnsafeHazards>,
    pub(crate) is_patterns: Vec<(ExprId, blaze_zir::body::view::IsPatternExpr), Alloc<'a>>,
    pub(crate) callables: Vec<(ExprId, crate::effect_row::Callable), Alloc<'a>>,
    pub(crate) param_callables: Vec<(usize, crate::effect_row::Callable), Alloc<'a>>,
}

impl<'a> BodyMetadata<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            block_hazards: Vec::new_in(alloc),
            fn_hazards: None,
            is_patterns: Vec::new_in(alloc),
            callables: Vec::new_in(alloc),
            param_callables: Vec::new_in(alloc),
        }
    }

    pub(crate) fn clear(&mut self) {
        self.block_hazards.clear();
        self.fn_hazards = None;
        self.is_patterns.clear();
        self.callables.clear();
        self.param_callables.clear();
    }

    pub(crate) fn view<'b>(&'b self, types: PTys<'b>) -> PTys<'b> {
        PTys {
            callables: &self.callables,
            param_callables: &self.param_callables,
            ..types.with_hazards(&self.block_hazards, self.fn_hazards).with_is_patterns(&self.is_patterns)
        }
    }
}

impl<'a> CloneIn<Alloc<'a>> for BodyMetadata<'_> {
    type In = BodyMetadata<'a>;

    fn try_clone_in(&self, alloc: Alloc<'a>) -> Result<Self::In, blaze_own::AllocFailure> {
        let mut out = BodyMetadata::new_in(alloc);
        out.fn_hazards = self.fn_hazards;
        out.block_hazards.try_extend_from_slice(&self.block_hazards)?;
        out.is_patterns.try_extend_from_slice(&self.is_patterns)?;
        out.callables.try_extend_from_slice(&self.callables)?;
        out.param_callables.try_extend_from_slice(&self.param_callables)?;
        Ok(out)
    }
}

/// An owned portable table, hash-consed: equal structure is an equal `PTy`, and an equal list
/// is an equal `List`, so the table's bytes depend on structure and the order of first use
/// only (rule 25).
///
/// A body's table is an OVERLAY ([`PortableTys::over`]): the shared table, borrowed and read in
/// place, then the body's own nodes and lists numbered on after it. Making one copies nothing;
/// interning looks in the shared table's index first, then the overlay's own. The borrow keeps
/// the shared table unchanged while the overlay lives, and what the body keeps after it is only
/// its own part ([`PortableTys::keep_in`], [`OwnTys`]), so a body-only type never enters a
/// table a record is answered from (`Malformed::BodyTypeInRecord`), and a body's ids and bytes
/// depend only on the shared table as it stood when the body began.
///
/// TWO FORMS of the own part (lane VE, 2026-11-17), chosen by the maker:
/// - [`PortableTys::new_in`] / [`PortableTys::over`]: owned columns, interned through `&mut`;
/// - [`PortableTys::new_stable`] / [`PortableTys::over_stable`]: [`Stable`] columns the caller
///   hands in (rule 75: the memory they take is the caller's to name), interned through `&self`
///   as well ([`PortableTys::intern_shared`]): a body's world interns a head it imports on the
///   spot while earlier answers still hold `PTys` views, each a shorter prefix of columns that
///   never move. No `unsafe` here: the `Stable` impl promises its own addresses.
pub struct PortableTys<'a> {
    /// The shared table this one extends (an overlay); `None`: a table of its own.
    base: Option<&'a PortableTys<'a>>,
    /// A shared borrow alone cannot prevent a Stable base growing under our IDs.
    lease: Option<OverlayLease<'a>>,
    /// The allocator of the index and the owned columns.
    alloc: Alloc<'a>,
    own: Own<'a>,
    pub(crate) body: BodyMetadata<'a>,
    // Error-path payload conversions, separate from success-value adjustments.
    pub(crate) try_adjusts: crate::columns::Adjusts<'a>,
}

struct OverlayLease<'a>(&'a Cell<u32>);

impl Drop for OverlayLease<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

/// Append-only storage whose elements never move once written: a reference from
/// [`Stable::as_slice`] stays valid, reading what it read, while later `extend`s run through
/// `&self`. Implemented by the caller (blaze-ladder front2 rows.rs `StableColumn`, in the
/// allocator it is handed).
pub trait Stable<T> {
    /// Appends `values` and returns the index of the first; [`Full`] at the storage's cap (or
    /// when its memory cannot be had), appending nothing.
    fn extend(&self, values: &[T]) -> Result<u32, Full>;
    /// Every element appended so far.
    fn as_slice(&self) -> &[T];
    /// Resets the column to empty (`&mut self`: no live slices exist), retaining bounded backing
    /// capacity for reuse.
    fn clear(&mut self);
}

/// A [`Stable`] column at its cap: interned as `Limit::Table`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full;

/// Stable storage has a u32 capacity, including the committed prefix.
fn stable_end(start: u32, count: usize) -> Result<u32, Full> {
    if count > u32_to_usize(u32::MAX - start) {
        return Err(Full);
    }
    Ok(start + Cast::<usize, u32>::truncate(count))
}

/// A table's own nodes and list entries in one of its two forms.
enum Own<'a> {
    Owned {
        nodes: CapVec<PNode>,
        lists: CapVec<PTy>,
        record_schemas: CapVec<(RecordSchema, List)>,
        record_names: CapVec<Name>,
        record_defaults: CapVec<(PTy, u64)>,
        index: OwnIndex<'a>,
    },
    /// Behind a box of a trait object: the index's cell is invariant in its lifetime, and the
    /// object keeps the table covariant (the check below).
    Stable(Box<dyn StableOwn + 'a, Alloc<'a>>),
}

impl Drop for Own<'_> {
    fn drop(&mut self) {
        if let Own::Owned { nodes, lists, record_schemas, record_names, record_defaults, index } = self {
            with alloc = index.list_index.alloc() {
                nodes.clear_and_free();
                lists.clear_and_free();
                record_schemas.clear_and_free();
                record_names.clear_and_free();
                record_defaults.clear_and_free();
            }
        }
    }
}

type NodeSlot = u32;

/// Open addressing over the existing node column. A slot holds only the own
/// ordinal. Tagged records live exclusively in the defaults index, so growing
/// must walk the old slots, never all nodes.
struct NodeIndex {
    slots: CapVec<NodeSlot>,
}

const _: () = assert!(core::mem::size_of::<NodeSlot>() == 4);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<NodeIndex>() == 24);

impl DropWith<Alloc<'_>> for NodeIndex {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slots.drop_with(alloc);
    }
}

impl NodeIndex {
    const EMPTY: u32 = u32::MAX;

    fn with_capacity_in(count: usize, alloc: Alloc<'_>) -> Result<Self, CheckError> {
        let mut slots = scratch_vec(alloc);
        if count != 0 {
            let spare = count / 3 + usize::from(count % 3 != 0);
            let capacity = count.checked_add(spare).and_then(usize::checked_next_power_of_two)
                .ok_or_else(|| table_full(Full))?;
            with alloc = alloc { slots.try_resize(capacity.max(8), Self::EMPTY) }.map_err(table_alloc)?;
        }
        Ok(Self { slots: LinearGuard::dismiss(slots) })
    }

    /// At most 3/4 full, with no deletions. A vacant slot ends every probe.
    /// An invalid ordinal in the backing column is not a vacant slot.
    fn probe(&self, nodes: &[PNode], n: &PNode) -> Result<u32, Option<usize>> {
        if self.slots.is_empty() {
            return Err(Some(0));
        }
        let mask = self.slots.len() - 1;
        let hash = blaze_hash::FixedState.hash_one(n) & Cast::<usize, u64>::widen(mask);
        let Ok(mut slot) = usize::try_from(hash) else { return Err(None) };
        for _ in 0..self.slots.len() {
            let Some(&ordinal) = self.slots.get(slot) else { return Err(None) };
            if ordinal == Self::EMPTY {
                return Err(Some(slot));
            }
            let Some(node) = nodes.get(u32_to_usize(ordinal)) else { return Err(None) };
            if node == n {
                return Ok(ordinal);
            }
            slot = (slot + 1) & mask;
        }
        Err(None)
    }

    fn grow(&mut self, nodes: &[PNode], count: usize, alloc: Alloc<'_>) -> Result<(), CheckError> {
        let mut next = LinearGuard::new(Self::with_capacity_in(count, alloc)?, |v| v.drop_with(alloc));
        for &ordinal in self.slots.iter() {
            if ordinal != Self::EMPTY {
                let node = nodes.get(u32_to_usize(ordinal)).ok_or_else(|| table_full(Full))?;
                let Err(Some(slot)) = next.probe(nodes, node) else {
                    return Err(table_full(Full));
                };
                *next.slots.get_mut(slot).ok_or_else(|| table_full(Full))? = ordinal;
            }
        }
        core::mem::swap(self, &mut *next);
        Ok(())
    }

    fn clear(&mut self, alloc: Alloc<'_>) {
        if self.slots.capacity() > 2048 {
            with alloc = alloc { self.slots.clear_and_free(); }
        } else {
            self.slots.as_mut_slice().fill(Self::EMPTY);
        }
    }
}

/// Only tables containing records pay for the two maps. Schema ranges use
/// whole-table offsets, just like defaults use whole-table node IDs.
struct RecordIndex<'a> {
    schemas: HashMap<RecordSchema, List, Alloc<'a>>,
    defaults: HashMap<(RecordSchema, List, u64), PTy, Alloc<'a>>,
}

/// What finds an own node or list by content.
struct OwnIndex<'a> {
    /// Own nodes by content, to their own index (`i`, not the `PTy`).
    node_index: NodeIndex,
    records: Option<Box<RecordIndex<'a>, Alloc<'a>>>,
    list_index: ListIndex<'a>,
    /// Per own interned list, in the order interned: where it is in the whole list column.
    list_rows: CapVec<List>,
}

impl Drop for OwnIndex<'_> {
    fn drop(&mut self) {
        with alloc = self.list_index.alloc() {
            self.node_index.slots.clear_and_free();
            self.list_rows.clear_and_free();
        }
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<OwnIndex<'static>>() <= 192);

impl<'a> OwnIndex<'a> {
    fn new_in(alloc: Alloc<'a>) -> OwnIndex<'a> {
        OwnIndex {
            node_index: NodeIndex { slots: CapVec::new() },
            records: None,
            list_index: ListIndex::new_in(alloc),
            list_rows: CapVec::new(),
        }
    }

    fn reserve_list(&mut self) -> Result<(), CheckError> {
        self.list_index.reserve_one()?;
        with alloc = self.list_index.alloc() { self.list_rows.try_reserve(1) }.map_err(table_alloc)
    }

    fn records_mut(&mut self) -> Result<&mut RecordIndex<'a>, CheckError> {
        match &mut self.records {
            Some(records) => Ok(records),
            slot @ None => {
                let alloc = self.list_index.alloc();
                let records = RecordIndex {
                    schemas: HashMap::new_in(alloc),
                    defaults: HashMap::new_in(alloc),
                };
                Ok(slot.insert(Box::try_new_in(records, alloc).map_err(|r| table_alloc(r.why))?))
            }
        }
    }

    // Stable columns cannot roll back an append. Reserve the index slot first.
    fn reserve_schema(&mut self) -> Result<&mut HashMap<RecordSchema, List, Alloc<'a>>, CheckError> {
        let schemas = &mut self.records_mut()?.schemas;
        schemas.try_reserve(1).map_err(table_alloc)?;
        Ok(schemas)
    }

    fn schema(&self, schema: RecordSchema) -> Option<List> {
        self.records.as_ref()?.schemas.get(&schema).copied()
    }

    fn record_default(&self, key: &(RecordSchema, List, u64)) -> Option<PTy> {
        self.records.as_ref()?.defaults.get(key).copied()
    }

    /// The own list equal to `tys` (hash `hash`), its entries `offset` on in the whole column.
    fn find_list(&self, lists: &[PTy], offset: usize, hash: u64, tys: &[PTy]) -> Option<List> {
        let rows = &self.list_rows;
        let found = self.list_index.find(hash, |id| {
            let Some(row) = rows.get(u32_to_usize(id)) else { return false };
            let Some(start) = u32_to_usize(row.start).checked_sub(offset) else { return false };
            lists.get(start..).and_then(|rest| rest.get(..u32_to_usize(row.len))) == Some(tys)
        })?;
        rows.get(u32_to_usize(found)).copied()
    }

    fn clear(&mut self) {
        self.node_index.clear(self.list_index.alloc());
        self.records = None;
        self.list_index.clear();
        self.list_rows.clear();
        if self.list_rows.capacity() > 2048 {
            with alloc = self.list_index.alloc() { self.list_rows.clear_and_free(); }
        }
    }
}

/// Stable columns cannot undo an append. Hide a tagged node or a name list
/// until its matching defaults or schema row has also been written.
struct Committed<'a, T> {
    column: Box<dyn Stable<T> + 'a, Alloc<'a>>,
    committed: Cell<u32>,
}

impl<T> Committed<'_, T> {
    fn extend_with(&self, values: &[T], finish: impl FnOnce() -> Result<(), Full>) -> Result<u32, Full> {
        let start = self.committed.get();
        if self.column.as_slice().len() != u32_to_usize(start) {
            // A failed second append left a hidden tail. Only clear can remove it.
            return Err(Full);
        }
        let end = stable_end(start, values.len())?;
        let first = self.column.extend(values)?;
        finish()?;
        self.committed.set(end);
        Ok(first)
    }
}

impl<T> Stable<T> for Committed<'_, T> {
    fn extend(&self, values: &[T]) -> Result<u32, Full> {
        self.extend_with(values, || Ok(()))
    }

    fn as_slice(&self) -> &[T] {
        // A broken backing column cannot establish any committed prefix.
        self.column.as_slice().get(..u32_to_usize(self.committed.get())).unwrap_or_default()
    }

    fn clear(&mut self) {
        self.column.clear();
        self.committed.set(0);
    }
}

/// The `&self` form's own part: its columns and its index in a cell (borrowed only inside one
/// intern, never across a return).
struct StableCols<'a> {
    nodes: Committed<'a, PNode>,
    overlays: Cell<u32>,
    lists: Box<dyn Stable<PTy> + 'a, Alloc<'a>>,
    record_schemas: Committed<'a, (RecordSchema, List)>,
    record_names: Committed<'a, Name>,
    record_defaults: Box<dyn Stable<(PTy, u64)> + 'a, Alloc<'a>>,
    index: RefCell<OwnIndex<'a>>,
}

// Five trait-object boxes, two committed lengths, overlay count, index and borrow word.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<StableCols<'static>>() <= 328);
// Five 32-byte allocator-carrying vectors plus the index and a full tag word.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<Own<'static>>() <= 360);
// One word each for the base, stable overlay lease and Alloc, plus body columns and residual adjustments.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<PortableTys<'static>>() <= 384
    + core::mem::size_of::<BodyMetadata<'static>>() + core::mem::size_of::<crate::columns::Adjusts<'static>>());

/// [`StableCols`] with its lifetime behind the object.
trait StableOwn {
    fn lease(&self) -> Result<OverlayLease<'_>, CheckError>;
    fn nodes(&self) -> &[PNode];
    fn lists(&self) -> &[PTy];
    fn record_schemas(&self) -> &[(RecordSchema, List)];
    fn record_names(&self) -> &[Name];
    fn record_defaults(&self) -> &[(PTy, u64)];
    fn find_node(&self, n: &PNode) -> Result<Option<u32>, CheckError>;
    fn schema(&self, schema: RecordSchema) -> Option<List>;
    fn find_record_default(&self, key: &(RecordSchema, List, u64)) -> Result<Option<PTy>, CheckError>;
    fn find_list(&self, offset: usize, hash: u64, tys: &[PTy]) -> Result<Option<List>, CheckError>;
    fn intern(&self, base: Option<&PortableTys<'_>>, n: PNode) -> Result<PTy, CheckError>;
    fn intern_record_with_defaults(&self, base: Option<&PortableTys<'_>>, schema: RecordSchema, list: List, defaults_tag: u64) -> Result<PTy, CheckError>;
    fn intern_list(&self, base: Option<&PortableTys<'_>>, hash: u64, tys: &[PTy]) -> Result<List, CheckError>;
    fn register_record_schema(&self, base: Option<&PortableTys<'_>>, schema: RecordSchema, sorted_names: &[Name]) -> Result<(), CheckError>;
    fn list_rows(&self, each: &mut dyn FnMut(List) -> Result<(), CheckError>) -> Result<(), CheckError>;
    /// The columns themselves, for a live view ([`PTys`]).
    fn node_col(&self) -> &dyn Stable<PNode>;
    fn list_col(&self) -> &dyn Stable<PTy>;
    fn record_schema_col(&self) -> &dyn Stable<(RecordSchema, List)>;
    fn record_name_col(&self) -> &dyn Stable<Name>;
    fn record_defaults_col(&self) -> &dyn Stable<(PTy, u64)>;
    fn clear(&mut self);
}

fn index_borrowed(_: core::cell::BorrowError) -> CheckError {
    CheckError::Malformed(Malformed::SharedIntern)
}

fn index_borrowed_mut(_: core::cell::BorrowMutError) -> CheckError {
    CheckError::Malformed(Malformed::SharedIntern)
}

fn table_full(_: Full) -> CheckError {
    CheckError::Limit(crate::error::Limit::Table)
}

impl StableOwn for StableCols<'_> {
    fn lease(&self) -> Result<OverlayLease<'_>, CheckError> {
        // Refuse a reentrant overlay while a Stable::extend is in flight.
        let _guard = self.index.try_borrow().map_err(index_borrowed)?;
        let count = &self.overlays;
        count.set(count.get().checked_add(1).ok_or_else(|| table_full(Full))?);
        Ok(OverlayLease(count))
    }

    fn nodes(&self) -> &[PNode] {
        self.nodes.as_slice()
    }

    fn lists(&self) -> &[PTy] {
        self.lists.as_slice()
    }

    fn record_schemas(&self) -> &[(RecordSchema, List)] {
        self.record_schemas.as_slice()
    }

    fn record_names(&self) -> &[Name] {
        self.record_names.as_slice()
    }

    fn record_defaults(&self) -> &[(PTy, u64)] {
        self.record_defaults.as_slice()
    }

    fn find_node(&self, n: &PNode) -> Result<Option<u32>, CheckError> {
        let index = self.index.try_borrow().map_err(index_borrowed)?;
        Ok(index.node_index.probe(self.nodes.as_slice(), n).ok())
    }

    fn schema(&self, schema: RecordSchema) -> Option<List> {
        // A caller-supplied Stable::extend can consult an earlier view while
        // the index is mutably borrowed. Only committed names are readable.
        match self.index.try_borrow() {
            Ok(index) => index.schema(schema),
            Err(_) => self.record_schemas().iter().find(|&&(s, _)| s == schema).map(|&(_, list)| list),
        }
    }

    fn find_record_default(&self, key: &(RecordSchema, List, u64)) -> Result<Option<PTy>, CheckError> {
        let index = self.index.try_borrow().map_err(index_borrowed)?;
        Ok(index.record_default(key))
    }

    fn find_list(&self, offset: usize, hash: u64, tys: &[PTy]) -> Result<Option<List>, CheckError> {
        let index = self.index.try_borrow().map_err(index_borrowed)?;
        Ok(index.find_list(self.lists.as_slice(), offset, hash, tys))
    }

    fn intern(&self, base: Option<&PortableTys<'_>>, n: PNode) -> Result<PTy, CheckError> {
        let mut index = self.index.try_borrow_mut().map_err(index_borrowed_mut)?;
        place_node(base, &mut index, self.nodes.as_slice(), n)?
            .finish(|| {
                if self.overlays.get() != 0 {
                    return Err(table_full(Full));
                }
                self.nodes.extend(&[n]).map(drop).map_err(table_full)
            })
    }

    fn intern_record_with_defaults(&self, base: Option<&PortableTys<'_>>, schema: RecordSchema, list: List, defaults_tag: u64) -> Result<PTy, CheckError> {
        if defaults_tag == 0 {
            return self.intern(base, PNode::Record(schema, list));
        }
        let mut index = self.index.try_borrow_mut().map_err(index_borrowed_mut)?;
        intern_tagged_record(
            base,
            &mut index,
            self.nodes.as_slice().len(),
            schema,
            list,
            defaults_tag,
            |n, row| {
                if self.overlays.get() != 0 {
                    return Err(table_full(Full));
                }
                self.nodes.extend_with(&[n], || self.record_defaults.extend(&[row]).map(drop))
                    .map(drop).map_err(table_full)
            },
        )
    }

    fn intern_list(&self, base: Option<&PortableTys<'_>>, hash: u64, tys: &[PTy]) -> Result<List, CheckError> {
        let mut index = self.index.try_borrow_mut().map_err(index_borrowed_mut)?;
        match place_list(base, &index, self.lists.as_slice(), hash, tys)? {
            Ok(found) => Ok(found),
            Err(new) => {
                if self.overlays.get() != 0 {
                    return Err(CheckError::Malformed(Malformed::SharedIntern));
                }
                index.reserve_list()?;
                self.lists.extend(tys).map_err(table_full)?;
                file_list(&mut index, hash, new)
            }
        }
    }

    fn register_record_schema(&self, base: Option<&PortableTys<'_>>, schema: RecordSchema, sorted_names: &[Name]) -> Result<(), CheckError> {
        let mut index = self.index.try_borrow_mut().map_err(index_borrowed_mut)?;
        if self.overlays.get() != 0 {
            return Err(CheckError::Malformed(Malformed::SharedIntern));
        }
        let schemas = index.reserve_schema()?;
        let base_n = base.map_or(0, |b| b.own.record_names().len());
        let list = if sorted_names.is_empty() {
            self.record_schemas.extend(&[(schema, List::EMPTY)]).map_err(table_full)?;
            List::EMPTY
        } else {
            let names = appended_list(base_n, self.record_names.as_slice().len(), sorted_names.len())?;
            self.record_names.extend_with(sorted_names, || self.record_schemas.extend(&[(schema, names)]).map(drop))
                .map_err(table_full)?;
            names
        };
        schemas.insert(schema, list);
        Ok(())
    }

    fn list_rows(&self, each: &mut dyn FnMut(List) -> Result<(), CheckError>) -> Result<(), CheckError> {
        let index = self.index.try_borrow().map_err(index_borrowed)?;
        index.list_rows.iter().try_for_each(|&l| each(l))
    }

    fn node_col(&self) -> &dyn Stable<PNode> {
        &self.nodes
    }

    fn list_col(&self) -> &dyn Stable<PTy> {
        &*self.lists
    }

    fn record_schema_col(&self) -> &dyn Stable<(RecordSchema, List)> {
        &self.record_schemas
    }

    fn record_name_col(&self) -> &dyn Stable<Name> {
        &self.record_names
    }

    fn record_defaults_col(&self) -> &dyn Stable<(PTy, u64)> {
        &*self.record_defaults
    }

    fn clear(&mut self) {
        self.nodes.clear();
        self.overlays.set(0);
        self.lists.clear();
        self.record_schemas.clear();
        self.record_names.clear();
        self.record_defaults.clear();
        self.index.get_mut().clear();
    }
}

enum NodePlace<'a> {
    Found(PTy),
    New { at: PTy, own: u32, slot: &'a mut u32 },
}

impl NodePlace<'_> {
    /// Release the node slice before appending, and publish only after a
    /// successful append (a stable column can be full).
    fn finish(self, push: impl FnOnce() -> Result<(), CheckError>) -> Result<PTy, CheckError> {
        match self {
            Self::Found(at) => Ok(at),
            Self::New { at, own, slot } => {
                push()?;
                *slot = own;
                Ok(at)
            }
        }
    }
}

fn place_node<'a>(
    base: Option<&PortableTys<'_>>, index: &'a mut OwnIndex<'_>, nodes: &[PNode], n: PNode,
) -> Result<NodePlace<'a>, CheckError> {
    if let Some(found) = base.map_or(Ok(None), |b| b.find_node(&n))? {
        return Ok(NodePlace::Found(PTy(found)));
    }
    let base_n = base.map_or(0, PortableTys::len);
    let table = &mut index.node_index;
    let mut slot = match table.probe(nodes, &n) {
        Ok(own) => return Ok(NodePlace::Found(PTy::from_parts(base_n, u32_to_usize(own))?)),
        Err(slot) => slot.ok_or_else(|| table_full(Full))?,
    };
    let at = PTy::from_parts(base_n, nodes.len())?;
    let own = table_index(nodes.len())?;
    // Each indexed default owns a separate committed node outside this index.
    let count = nodes.len().checked_sub(index.records.as_ref().map_or(0, |r| r.defaults.len()))
        .ok_or_else(|| table_full(Full))?;
    if count >= table.slots.len() - table.slots.len() / 4 {
        table.grow(nodes, count + 1, index.list_index.alloc())?;
        slot = match table.probe(nodes, &n) {
            Err(slot) => slot.ok_or_else(|| table_full(Full))?,
            Ok(duplicate) => return Ok(NodePlace::Found(PTy::from_parts(base_n, u32_to_usize(duplicate))?)),
        };
    }
    let slot = table.slots.get_mut(slot).ok_or_else(|| table_full(Full))?;
    Ok(NodePlace::New { at, own, slot })
}

/// Interns a `PNode::Record(schema, list)` carrying a non-zero owner-scoped `defaults_tag` at its
/// own distinct `PTy` index, deduplicated by `(schema, list, defaults_tag)` across base and own.
fn intern_tagged_record(
    base: Option<&PortableTys<'_>>,
    index: &mut OwnIndex<'_>,
    own_len: usize,
    schema: RecordSchema,
    list: List,
    defaults_tag: u64,
    push: impl FnOnce(PNode, (PTy, u64)) -> Result<(), CheckError>,
) -> Result<PTy, CheckError> {
    let key = (schema, list, defaults_tag);
    if let Some(found) = base.map_or(Ok(None), |b| b.find_record_default(&key))? {
        return Ok(found);
    }
    if let Some(found) = index.record_default(&key) {
        return Ok(found);
    }
    let base_n = base.map_or(0, PortableTys::len);
    let at = PTy::from_parts(base_n, own_len)?;
    let defaults = &mut index.records_mut()?.defaults;
    defaults.try_reserve(1).map_err(table_alloc)?;
    push(PNode::Record(schema, list), (at, defaults_tag))?;
    defaults.insert(key, at);
    Ok(at)
}

/// Check the end as well as each field before publishing a range. List::range
/// checks the sum in u32 before widening to usize.
fn appended_list(base: usize, own: usize, count: usize) -> Result<List, CheckError> {
    let start = table_index(base.checked_add(own).ok_or_else(|| table_full(Full))?)?;
    let len = table_index(count)?;
    start.checked_add(len).ok_or_else(|| table_full(Full))?;
    Ok(List { start, len })
}

/// Where the list `tys` (hash `hash`, not empty) is in an own part (`index`, its `lists`)
/// over `base`: `Ok` found, `Err` the list it is once its entries are appended
/// ([`file_list`]), as [`place_node`] does for a node.
fn place_list(base: Option<&PortableTys<'_>>, index: &OwnIndex<'_>, lists: &[PTy], hash: u64, tys: &[PTy]) -> Result<Result<List, List>, CheckError> {
    if let Some(found) = base.map_or(Ok(None), |b| b.find_list(hash, tys))? {
        return Ok(Ok(found));
    }
    let base_l = base.map_or(0, |b| b.own.lists().len());
    if let Some(found) = index.find_list(lists, base_l, hash, tys) {
        return Ok(Ok(found));
    }
    Ok(Err(appended_list(base_l, lists.len(), tys.len())?))
}

/// The index hash of the list `tys`.
fn list_hash(tys: &[PTy]) -> u64 {
    let mut h = StableHasher::new("ptys.list");
    for t in tys {
        h.u32(t.0);
    }
    h.finish()
}

/// Files the new list `list` (hash `hash`) in `index` once its entries are appended.
fn file_list(index: &mut OwnIndex<'_>, hash: u64, list: List) -> Result<List, CheckError> {
    index.list_index.push(hash)?;
    with alloc = index.list_index.alloc() { index.list_rows.try_push(list) }.map_err(|r| table_alloc(r.why))?;
    Ok(list)
}

impl<'a> Own<'a> {
    fn schema(&self, schema: RecordSchema) -> Option<List> {
        match self {
            Own::Owned { index, .. } => index.schema(schema),
            Own::Stable(s) => s.schema(schema),
        }
    }

    fn nodes(&self) -> &[PNode] {
        match self {
            Own::Owned { nodes, .. } => nodes,
            Own::Stable(s) => s.nodes(),
        }
    }

    fn lists(&self) -> &[PTy] {
        match self {
            Own::Owned { lists, .. } => lists,
            Own::Stable(s) => s.lists(),
        }
    }

    fn record_schemas(&self) -> &[(RecordSchema, List)] {
        match self {
            Own::Owned { record_schemas, .. } => record_schemas,
            Own::Stable(s) => s.record_schemas(),
        }
    }

    fn record_names(&self) -> &[Name] {
        match self {
            Own::Owned { record_names, .. } => record_names,
            Own::Stable(s) => s.record_names(),
        }
    }

    fn record_defaults(&self) -> &[(PTy, u64)] {
        match self {
            Own::Owned { record_defaults, .. } => record_defaults,
            Own::Stable(s) => s.record_defaults(),
        }
    }
}

/// `&PortableTys<'long>` is a `&PortableTys<'short>`: an overlay borrows a longer-lived shared
/// table at the overlay's own lifetime. Fails to compile if the table stops being covariant.
const _: fn() = || {
    fn covariant<'s>(t: &'s PortableTys<'static>) -> &'s PortableTys<'s> {
        t
    }
    let _ = covariant;
};

// Charge repeated edges before growing any of the portable substitution or import stacks.
fn schedule_children(
    stack: &mut blaze_own::cap::Vec<(PTy, bool)>,
    remaining: &mut usize,
    at: PTy,
    children: &[PTy],
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    *remaining = remaining.checked_sub(children.len())
        .ok_or(CheckError::Limit(crate::error::Limit::Steps))?;
    stack.try_push((at, true)).map_err(|r| table_alloc(r.why))?;
    for &child in children.iter().rev() {
        if child.0 >= at.0 {
            return Err(CheckError::Malformed(Malformed::TypeOrder { node: at.0, child: child.0 }));
        }
        stack.try_push((child, false)).map_err(|r| table_alloc(r.why))?;
    }
    Ok(())
}

impl<'a> PortableTys<'a> {
    /// Instantiates a recorded type in this table. Replacements are in the caller's scope,
    /// so even a replacement that contains a parameter is returned without descending into it.
    pub fn subst(&mut self, root: PTy, args: &[PTy]) -> Result<PTy, CheckError> {
        let alloc = self.alloc();
        let mut remaining = crate::machine::MAX_TYPE_STEPS;
        let mut mapped = HashMap::new_in(alloc);
        let mut stack = scratch_vec::<(PTy, bool)>(alloc);
        let mut children = scratch_vec::<PTy>(alloc);
        with alloc = alloc { stack.try_push((root, false)) }.map_err(|r| table_alloc(r.why))?;
        while let Some((at, expanded)) = stack.pop() {
            if mapped.contains_key(&at) {
                continue;
            }
            let view = self.view();
            let node = view.node(at)?;
            if let PNode::Param(index) | PNode::ConstParam(index) = node {
                let site = crate::error::ParamSite::PortableSubstitution { root, node: at };
                let count = table_index(args.len())?;
                let &arg = args.get(Cast::<u32, usize>::widen(index)).ok_or(CheckError::Malformed(Malformed::Param {
                    index, args: count, site,
                }))?;
                view.node(arg)?;
                mapped.insert(at, arg);
                continue;
            }
            children.clear();
            with alloc = alloc { view.collect_children(node, &mut children) }?;
            if children.is_empty() {
                mapped.insert(at, at);
                continue;
            }
            if !expanded {
                with alloc = alloc { schedule_children(&mut stack, &mut remaining, at, &children) }?;
                continue;
            }
            let mut changed = false;
            for child in children.iter_mut() {
                let replacement = *mapped.get(child).ok_or(CheckError::Malformed(Malformed::TypeOrder { node: at.0, child: child.0 }))?;
                changed |= *child != replacement;
                *child = replacement;
            }
            let value = if changed {
                let tag = self.view().record_defaults_tag(at);
                self.rebuild(node, &children, tag)?
            } else {
                at
            };
            mapped.insert(at, value);
        }
        mapped.get(&root).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }))
    }

    /// Copies `root` from `src` into this table. When `args` is `Some(repl)`, each `Param(i)`
    /// and `ConstParam(i)` is replaced by `repl[i]` (already in `self`, not descended into);
    /// when `args` is `None`, parameters are copied verbatim.
    pub fn copy_from(&mut self, src: PTys<'_>, root: PTy, args: Option<&[PTy]>) -> Result<PTy, CheckError> {
        let mut remaining = crate::machine::MAX_TYPE_STEPS;
        self.copy_from_bounded(src, root, args, &mut remaining)
    }

    /// Share one child-edge budget across imports. The caller charges each root.
    pub(crate) fn copy_from_bounded(
        &mut self, src: PTys<'_>, root: PTy, args: Option<&[PTy]>, remaining: &mut usize,
    ) -> Result<PTy, CheckError> {
        let alloc = self.alloc();
        let mut mapped = crate::zir::Guarded::new(blaze_hash::cap::Map::new(), alloc);
        let mut stack = scratch_vec::<(PTy, bool)>(alloc);
        let mut children = scratch_vec::<PTy>(alloc);
        with alloc = alloc { stack.try_push((root, false)) }.map_err(|r| table_alloc(r.why))?;
        while let Some((at, expanded)) = stack.pop() {
            if mapped.contains_key(&at) {
                continue;
            }
            let node = src.node(at)?;
            if let (Some(repl), PNode::Param(index) | PNode::ConstParam(index)) = (args, node) {
                let site = crate::error::ParamSite::PortableSubstitution { root, node: at };
                let count = table_index(repl.len())?;
                let &arg = repl.get(Cast::<u32, usize>::widen(index)).ok_or(CheckError::Malformed(Malformed::Param {
                    index,
                    args: count,
                    site,
                }))?;
                self.view().node(arg)?;
                let _previous = with alloc = alloc { mapped.value_mut().try_insert(at, arg) }
                    .map_err(|r| table_alloc(r.why))?;
                continue;
            }
            if let (false, PNode::Record(schema, _)) = (expanded, node) {
                if let Some(names) = src.record_names(schema) {
                    self.register_record_schema(schema, names)?;
                }
            }
            children.clear();
            // On the second visit these edges have already been charged.
            let room = if expanded { usize::MAX } else { *remaining };
            with alloc = alloc { src.collect_bounded(node, &mut children, room, crate::error::Limit::Steps) }?;
            if !expanded && !children.is_empty() {
                with alloc = alloc { schedule_children(&mut stack, remaining, at, &children) }?;
                continue;
            }
            for child in children.iter_mut() {
                let replacement = *mapped.get(child).ok_or(CheckError::Malformed(Malformed::TypeOrder { node: at.0, child: child.0 }))?;
                *child = replacement;
            }
            let value = self.rebuild(node, &children, src.record_defaults_tag(at))?;
            let _previous = with alloc = alloc { mapped.value_mut().try_insert(at, value) }
                .map_err(|r| table_alloc(r.why))?;
        }
        mapped.get(&root).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }))
    }

    /// Reassembles a node from the children returned by `PTys::children_of`, in that order.
    pub(crate) fn rebuild(&mut self, node: PNode, children: &[PTy], defaults_tag: u64) -> Result<PTy, CheckError> {
        if let (PNode::Record(s, _), true) = (node, defaults_tag != 0) {
            let l = self.intern_list(children)?;
            return self.intern_record_with_defaults(s, l, defaults_tag);
        }
        let bad_children = || CheckError::Malformed(Malformed::List {
            column: "types.children", start: 0, len: u32::try_from(children.len()).unwrap_or(u32::MAX),
        });
        let unary = || {
            let &[child] = children else { return Err(bad_children()) };
            Ok(child)
        };
        let binary = || {
            let &[a, b] = children else { return Err(bad_children()) };
            Ok((a, b))
        };
        let node = match node {
            PNode::ConstValue { bits, .. } => PNode::ConstValue { ty: unary()?, bits },
            PNode::Tuple(_) => PNode::Tuple(self.intern_list(children)?),
            PNode::Record(s, _) => PNode::Record(s, self.intern_list(children)?),
            PNode::Union(_) => PNode::Union(self.intern_list(children)?),
            PNode::Ref(m, _) => PNode::Ref(m, unary()?),
            PNode::OutRef(_) => PNode::OutRef(unary()?),
            PNode::Ptr(m, _) => PNode::Ptr(m, unary()?),
            PNode::Array(..) => {
                let (elem, len) = binary()?;
                PNode::Array(elem, len)
            }
            PNode::Slice(_) => PNode::Slice(unary()?),
            PNode::Pat(_, ranges) => {
                let (&base, values) = children.split_first().ok_or_else(bad_children)?;
                if values.len() != u32_to_usize(ranges.len) {
                    return Err(bad_children());
                }
                PNode::Pat(base, self.intern_list(values)?)
            }
            PNode::Adt(k, _) => PNode::Adt(k, self.intern_list(children)?),
            PNode::FnDef(k, _) => PNode::FnDef(k, self.intern_list(children)?),
            PNode::FnPtr(_, h) => PNode::FnPtr(self.intern_list(children)?, h),
            PNode::Closure { owner, ordinal, .. } => PNode::Closure { owner, ordinal, args: self.intern_list(children)? },
            PNode::Future(e, ..) => {
                let (output, interior) = binary()?;
                PNode::Future(e, output, interior)
            }
            PNode::Coroutine { owner, ordinal, .. } => PNode::Coroutine { owner, ordinal, args: self.intern_list(children)? },
            PNode::Alias { trait_, name, .. } => PNode::Alias { trait_, name, args: self.intern_list(children)? },
            PNode::Opaque(k, _) => PNode::Opaque(k, self.intern_list(children)?),
            PNode::Dynamic(_) => return self.dynamic(children),
            PNode::ExTrait(k, _) => PNode::ExTrait(k, self.intern_list(children)?),
            PNode::ExProj { trait_, name, args, .. } => {
                let (&term, values) = children.split_last().ok_or_else(bad_children)?;
                if values.len() != u32_to_usize(args.len) {
                    return Err(bad_children());
                }
                PNode::ExProj { trait_, name, args: self.intern_list(values)?, term }
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
            | PNode::Never | PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer | PNode::Error | PNode::ExAuto(_)
            | PNode::Foreign(_) => node,
        };
        self.intern(node)
    }

    /// The allocator this table's own part lives in: its maker's, handed down (D102), so a
    /// question asked over the table (the run path's `drop_impl`) allocates its scratch there
    /// and fetches no allocator of its own.
    pub fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// An empty table, interned through `&mut`.
    pub fn new_in(alloc: Alloc<'a>) -> PortableTys<'a> {
        PortableTys {
            base: None,
            lease: None,
            alloc,
            body: BodyMetadata::new_in(alloc),
            try_adjusts: blaze_own::Soa::new_in(alloc),
            own: Own::Owned {
                nodes: CapVec::new(),
                lists: CapVec::new(),
                record_schemas: CapVec::new(),
                record_names: CapVec::new(),
                record_defaults: CapVec::new(),
                index: OwnIndex::new_in(alloc),
            },
        }
    }

    /// An empty table pre-sized for decoding a verified `CheckedRecord`, avoiding repeated
    /// reallocations and rehashes when `nodes`/`lists`/`list_rows` are non-empty.
    pub(crate) fn with_capacity_in(
        nodes: usize, lists: usize, list_rows: usize, alloc: Alloc<'a>,
    ) -> Result<PortableTys<'a>, CheckError> {
        let mut index = OwnIndex {
            node_index: NodeIndex::with_capacity_in(nodes, alloc)?,
            records: None,
            list_index: ListIndex::new_in(alloc),
            list_rows: CapVec::new(),
        };
        with alloc = alloc { index.list_rows.try_reserve_exact(list_rows) }.map_err(table_alloc)?;
        let mut node_column = scratch_vec(alloc);
        let mut list_column = scratch_vec(alloc);
        with alloc = alloc {
            node_column.try_reserve_exact(nodes).map_err(table_alloc)?;
            list_column.try_reserve_exact(lists).map_err(table_alloc)?;
        }
        Ok(PortableTys {
            base: None,
            lease: None,
            alloc,
            body: BodyMetadata::new_in(alloc),
            try_adjusts: blaze_own::Soa::new_in(alloc),
            own: Own::Owned {
                nodes: LinearGuard::dismiss(node_column),
                lists: LinearGuard::dismiss(list_column),
                record_schemas: CapVec::new(),
                record_names: CapVec::new(),
                record_defaults: CapVec::new(),
                index,
            },
        })
    }

    /// An empty table over the caller's [`Stable`] columns (empty when handed in), interned
    /// through `&self` too ([`PortableTys::intern_shared`]); its index in `alloc`.
    pub fn new_stable(
        alloc: Alloc<'a>,
        nodes: Box<dyn Stable<PNode> + 'a, Alloc<'a>>,
        lists: Box<dyn Stable<PTy> + 'a, Alloc<'a>>,
        record_schemas: Box<dyn Stable<(RecordSchema, List)> + 'a, Alloc<'a>>,
        record_names: Box<dyn Stable<Name> + 'a, Alloc<'a>>,
        record_defaults: Box<dyn Stable<(PTy, u64)> + 'a, Alloc<'a>>,
    ) -> Result<PortableTys<'a>, CheckError> {
        if !nodes.as_slice().is_empty()
            || !lists.as_slice().is_empty()
            || !record_schemas.as_slice().is_empty()
            || !record_names.as_slice().is_empty()
            || !record_defaults.as_slice().is_empty()
        {
            let n = u32::try_from(nodes.as_slice().len()).unwrap_or(u32::MAX);
            return Err(CheckError::Malformed(Malformed::Overlay { base: 0, have: n }));
        }
        let nodes = Committed { column: nodes, committed: Cell::new(0) };
        // A Stable implementation may read a snapshot from inside extend.
        // Neither column may expose its pending tail to that reader.
        let record_schemas = Committed { column: record_schemas, committed: Cell::new(0) };
        let record_names = Committed { column: record_names, committed: Cell::new(0) };
        let cols = Box::try_new_in(
            StableCols {
                nodes, lists, record_schemas, record_names, record_defaults,
                overlays: Cell::new(0), index: RefCell::new(OwnIndex::new_in(alloc)),
            },
            alloc,
        ).map_err(|refused| table_alloc(refused.why))?;
        Ok(PortableTys {
            base: None, lease: None, alloc, own: Own::Stable(cols),
            body: BodyMetadata::new_in(alloc),
            try_adjusts: blaze_own::Soa::new_in(alloc),
        })
    }

    /// Resets this table's own columns and interning index to empty (`&mut self`: no live views),
    /// retaining bounded backing capacity for reuse across items.
    pub fn clear(&mut self) {
        self.base = None;
        self.lease = None;
        self.body.clear();
        self.try_adjusts.clear();
        match &mut self.own {
            Own::Owned { nodes, lists, record_schemas, record_names, record_defaults, index } => {
                nodes.clear();
                if nodes.capacity() > 2048 {
                    with alloc = self.alloc { nodes.clear_and_free(); }
                }
                lists.clear();
                if lists.capacity() > 2048 {
                    with alloc = self.alloc { lists.clear_and_free(); }
                }
                record_schemas.clear();
                record_names.clear();
                record_defaults.clear();
                index.clear();
            }
            Own::Stable(s) => s.clear(),
        }
    }

    /// [`PortableTys::over`] with the own part in [`Stable`] columns ([`PortableTys::new_stable`]).
    pub fn over_stable(
        base: &'a PortableTys<'a>,
        alloc: Alloc<'a>,
        nodes: Box<dyn Stable<PNode> + 'a, Alloc<'a>>,
        lists: Box<dyn Stable<PTy> + 'a, Alloc<'a>>,
        record_schemas: Box<dyn Stable<(RecordSchema, List)> + 'a, Alloc<'a>>,
        record_names: Box<dyn Stable<Name> + 'a, Alloc<'a>>,
        record_defaults: Box<dyn Stable<(PTy, u64)> + 'a, Alloc<'a>>,
    ) -> Result<PortableTys<'a>, CheckError> {
        let mut t = PortableTys::new_stable(alloc, nodes, lists, record_schemas, record_names, record_defaults)?;
        t.set_base(base)?;
        Ok(t)
    }

    fn set_base(&mut self, base: &'a PortableTys<'a>) -> Result<(), CheckError> {
        if base.base.is_some() {
            let n = u32::try_from(base.len()).unwrap_or(u32::MAX);
            return Err(CheckError::Malformed(Malformed::Overlay { base: n, have: n }));
        }
        if let Own::Stable(s) = &base.own {
            self.lease = Some(s.lease()?);
        }
        self.base = Some(base);
        Ok(())
    }

    /// The own node `n`'s own index (a table of its own: its `PTy`), if interned.
    fn find_node(&self, n: &PNode) -> Result<Option<u32>, CheckError> {
        match &self.own {
            Own::Owned { index, nodes, .. } => Ok(index.node_index.probe(nodes, n).ok()),
            Own::Stable(s) => s.find_node(n),
        }
    }

    /// The own tagged record node for `(schema, list, defaults_tag)`, if interned.
    fn find_record_default(&self, key: &(RecordSchema, List, u64)) -> Result<Option<PTy>, CheckError> {
        match &self.own {
            Own::Owned { index, .. } => Ok(index.record_default(key)),
            Own::Stable(s) => s.find_record_default(key),
        }
    }

    /// Every interned list of the whole table (the base's, then the own), in the order
    /// interned: what [`PortableTys::fork_in`] re-interns, and what the checked-body record
    /// (crate::checked_record) keeps so a decode lays each list at the same index.
    pub(crate) fn list_rows_in<'b>(&self, alloc: Alloc<'b>) -> Result<crate::zir::Guarded<'b, CapVec<List>>, CheckError> {
        let mut rows = scratch_vec(alloc);
        let mut append = |l| with alloc = alloc { rows.try_push(l) }.map_err(|r| table_alloc(r.why));
        if let Some(b) = self.base {
            b.each_list_row(&mut append)?;
        }
        self.each_list_row(&mut append)?;
        Ok(crate::zir::Guarded::new(LinearGuard::dismiss(rows), alloc))
    }

    /// Each own interned list, in the order interned.
    fn each_list_row(&self, each: &mut dyn FnMut(List) -> Result<(), CheckError>) -> Result<(), CheckError> {
        match &self.own {
            Own::Owned { index, .. } => index.list_rows.iter().try_for_each(|&l| each(l)),
            Own::Stable(s) => s.list_rows(each),
        }
    }

    /// The own list equal to `tys` (hash `hash`), if interned; for a table of its own (a base).
    fn find_list(&self, hash: u64, tys: &[PTy]) -> Result<Option<List>, CheckError> {
        let offset = self.base_lens().1;
        match &self.own {
            Own::Owned { lists, index, .. } => Ok(index.find_list(lists, offset, hash, tys)),
            Own::Stable(s) => s.find_list(offset, hash, tys),
        }
    }

    /// A body's table: `base` read in place, its own types in `alloc` after it. O(1): nothing
    /// of `base` is copied or hashed. `base` must be a table of its own (one level of overlay).
    pub fn over(base: &'a PortableTys<'a>, alloc: Alloc<'a>) -> Result<PortableTys<'a>, CheckError> {
        let mut t = PortableTys::new_in(alloc);
        t.set_base(base)?;
        Ok(t)
    }

    /// The base's node and list-entry counts (0, 0 for a table of its own).
    fn base_lens(&self) -> (usize, usize) {
        match self.base {
            Some(b) => (b.own.nodes().len(), b.own.lists().len()),
            None => (0, 0),
        }
    }

    /// The table, borrowed. Over [`Stable`] columns the view is LIVE ([`PTys`]): what is
    /// interned through `&self` after it is readable through it by id.
    pub fn view(&self) -> PTys<'_> {
        let mut snap = match self.base {
            Some(b) => PTys::overlay(
                b.view(),
                self.own.nodes(),
                self.own.lists(),
                self.own.record_schemas(),
                self.own.record_names(),
                self.own.record_defaults(),
            ),
            None => PTys::flat_with_record_defaults(
                self.own.nodes(),
                self.own.lists(),
                self.own.record_schemas(),
                self.own.record_names(),
                self.own.record_defaults(),
            ),
        };
        snap = self.body.view(snap);
        snap.schema_index = Some(self);
        match &self.own {
            Own::Owned { .. } => snap,
            Own::Stable(s) => snap.with_live(
                self.base.is_some(),
                s.node_col(),
                s.list_col(),
                s.record_schema_col(),
                s.record_name_col(),
                s.record_defaults_col(),
            ),
        }
    }

    // A schema key is a digest. Reusing it for other names would silently
    // select the wrong field when copying a type into this table.
    fn registered_schema(&self, schema: RecordSchema, names: &[Name]) -> Result<bool, Full> {
        match self.view().record_names(schema) {
            None => Ok(false),
            Some(old) if old == names => Ok(true),
            Some(_) => Err(Full),
        }
    }

    /// Registers `schema -> sorted_names` in this table (idempotent across base and own).
    pub fn register_record_schema(&mut self, schema: RecordSchema, sorted_names: &[Name]) -> Result<(), CheckError> {
        if self.registered_schema(schema, sorted_names).map_err(table_full)? {
            return Ok(());
        }
        match &mut self.own {
            Own::Owned { record_schemas, record_names, index, .. } => {
                let schemas = index.reserve_schema()?;
                with alloc = self.alloc { record_schemas.try_reserve(1) }.map_err(table_alloc)?;
                let base_n = self.base.map_or(0, |b| b.own.record_names().len());
                let list = if sorted_names.is_empty() {
                    List::EMPTY
                } else {
                    let names = appended_list(base_n, record_names.len(), sorted_names.len())?;
                    with alloc = self.alloc { record_names.try_extend_from_slice(sorted_names) }.map_err(table_alloc)?;
                    names
                };
                with alloc = self.alloc { record_schemas.try_push((schema, list)) }.map_err(|r| table_alloc(r.why))?;
                schemas.insert(schema, list);
                Ok(())
            }
            Own::Stable(s) => s.register_record_schema(self.base, schema, sorted_names),
        }
    }

    /// Registers `schema -> sorted_names` through a shared borrow, for a table over [`Stable`]
    /// columns.
    pub fn register_record_schema_shared(&self, schema: RecordSchema, sorted_names: &[Name]) -> Result<(), CheckError> {
        match &self.own {
            Own::Owned { .. } => Err(CheckError::Malformed(Malformed::SharedIntern)),
            Own::Stable(s) => {
                if self.registered_schema(schema, sorted_names).map_err(table_full)? {
                    return Ok(());
                }
                s.register_record_schema(self.base, schema, sorted_names)
            }
        }
    }

    /// Copies every registered record schema from `src` into this table.
    pub fn copy_record_schemas_from(&mut self, src: PTys<'_>) -> Result<(), CheckError> {
        for (schema, names) in src.record_schemas() {
            self.register_record_schema(schema, names)?;
        }
        Ok(())
    }

    /// Copies every registered record schema from `src` through a shared borrow.
    pub fn copy_record_schemas_from_shared(&self, src: PTys<'_>) -> Result<(), CheckError> {
        for (schema, names) in src.record_schemas() {
            self.register_record_schema_shared(schema, names)?;
        }
        Ok(())
    }

    /// The own part (the whole table when it has no base) copied into `alloc`, with the base's
    /// lengths: what a body keeps once its table's borrow of the shared table ends. The index
    /// is not kept: a kept table is read, never interned into.
    pub fn keep_in<'k>(&self, alloc: Alloc<'k>) -> Result<OwnTys<'k>, CheckError> {
        let (bn, bl) = self.base_lens();
        let (brs, brn, brd) = match self.base {
            Some(b) => (b.own.record_schemas().len(), b.own.record_names().len(), b.own.record_defaults().len()),
            None => (0, 0, 0),
        };
        fn copy_column<'b, T: Copy>(source: &[T], alloc: Alloc<'b>) -> Result<Vec<T, Alloc<'b>>, CheckError> {
            let mut out = Vec::new_in(alloc);
            out.try_extend_from_slice(source).map_err(table_alloc)?;
            Ok(out)
        }
        Ok(OwnTys {
            body: self.body.try_clone_in(alloc).map_err(table_alloc)?,
            base_nodes: table_index(bn)?,
            base_lists: table_index(bl)?,
            base_record_schemas: table_index(brs)?,
            base_record_names: table_index(brn)?,
            base_record_defaults: table_index(brd)?,
            nodes: copy_column(self.own.nodes(), alloc)?,
            lists: copy_column(self.own.lists(), alloc)?,
            record_schemas: copy_column(self.own.record_schemas(), alloc)?,
            record_names: copy_column(self.own.record_names(), alloc)?,
            record_defaults: copy_column(self.own.record_defaults(), alloc)?,
            whole: false,
        })
    }

    /// The node `n`, interned. Its children must already be in the table.
    pub fn intern(&mut self, n: PNode) -> Result<PTy, CheckError> {
        match &mut self.own {
            Own::Owned { nodes, index, .. } => place_node(self.base, index, nodes, n)?.finish(|| {
                with alloc = self.alloc { nodes.try_push(n) }.map_err(|refused| table_alloc(refused.why))
            }),
            Own::Stable(s) => s.intern(self.base, n),
        }
    }

    /// Interns `PNode::Record(schema, list)` carrying an optional owner-scoped `defaults_tag`
    /// (0 = anonymous / untagged, delegating to [`PortableTys::intern`]). Non-zero tags get a
    /// distinct `PTy` deduplicated by `(schema, list, defaults_tag)` while preserving the
    /// structural `PNode::Record(schema, list)` representation.
    /// If the stable defaults column fills after a node append, previous nodes
    /// stay readable, but further node appends fail until the table is cleared.
    pub fn intern_record_with_defaults(&mut self, schema: RecordSchema, list: List, defaults_tag: u64) -> Result<PTy, CheckError> {
        if defaults_tag == 0 {
            return self.intern(PNode::Record(schema, list));
        }
        match &mut self.own {
            Own::Owned { nodes, record_defaults, index, .. } => intern_tagged_record(
                self.base,
                index,
                nodes.len(),
                schema,
                list,
                defaults_tag,
                |n, row| {
                    with alloc = self.alloc {
                        record_defaults.try_reserve(1).map_err(table_alloc)?;
                        nodes.try_push(n).map_err(|refused| table_alloc(refused.why))?;
                        record_defaults.try_push(row).map_err(|refused| table_alloc(refused.why))?;
                    }
                    Ok(())
                },
            ),
            Own::Stable(s) => s.intern_record_with_defaults(self.base, schema, list, defaults_tag),
        }
    }

    /// [`PortableTys::intern`] through a shared borrow, for a table over [`Stable`] columns:
    /// views taken before it stay valid (a shorter prefix of the same columns). A table with
    /// owned columns ([`PortableTys::new_in`]) refuses it: `Malformed::SharedIntern`.
    pub fn intern_shared(&self, n: PNode) -> Result<PTy, CheckError> {
        match &self.own {
            Own::Owned { .. } => Err(CheckError::Malformed(Malformed::SharedIntern)),
            Own::Stable(s) => s.intern(self.base, n),
        }
    }

    /// [`PortableTys::intern_record_with_defaults`] through a shared borrow, for a table over
    /// [`Stable`] columns.
    pub fn intern_record_with_defaults_shared(&self, schema: RecordSchema, list: List, defaults_tag: u64) -> Result<PTy, CheckError> {
        if defaults_tag == 0 {
            return self.intern_shared(PNode::Record(schema, list));
        }
        match &self.own {
            Own::Owned { .. } => Err(CheckError::Malformed(Malformed::SharedIntern)),
            Own::Stable(s) => s.intern_record_with_defaults(self.base, schema, list, defaults_tag),
        }
    }

    /// The `usize` value `n` (an array length), interned with its type.
    pub fn usize_value(&mut self, n: u64) -> Result<PTy, CheckError> {
        let ty = self.intern(PNode::Uint(crate::ids::UintTy::Usize))?;
        self.intern(PNode::ConstValue { ty, bits: u128::from(n) })
    }

    /// The value of the unit variant `variant` (its index, as `Def::Ctor` counts) of the enum
    /// `adt`, which has no generics: a const argument of an enum type (the pinned library,
    /// core/src/intrinsics/mod.rs: `pub unsafe fn atomic_xadd<T: Copy, U: Copy, const ORD:
    /// AtomicOrdering>(dst: *mut T, src: U) -> T;`, with `AtomicOrdering` deriving
    /// `ConstParamTy`). Two values are equal when their enum and variant are.
    pub fn variant_value(&mut self, adt: ItemKey, variant: u32) -> Result<PTy, CheckError> {
        let none = self.intern_list(&[])?;
        let ty = self.intern(PNode::Adt(adt, none))?;
        self.intern(PNode::ConstValue { ty, bits: u128::from(variant) })
    }

    /// `[elem; n]`, interned with its length.
    pub fn array_n(&mut self, elem: PTy, n: u64) -> Result<PTy, CheckError> {
        let len = self.usize_value(n)?;
        self.intern(PNode::Array(elem, len))
    }

    /// The pattern type `base is ranges` in its canonical form (typeck.md, "Pattern types").
    /// Each range is `start ..= end` over the base's bits (`width` of them, truncated two's
    /// complement for a signed base, a `usize` address for a raw pointer); `start > end` wraps,
    /// so a signed `-5 ..= 5` is passed as its bits and means what it says. The ranges are
    /// sorted, merged when they overlap or touch, and a run ending at the maximum merged with one
    /// starting at zero into one wrapping range, so one set of values has one node. The values
    /// are `ConstValue`s of `value_ty` (the base, or `usize` for a pointer).
    pub fn pattern(
        &mut self,
        base: PTy,
        value_ty: PTy,
        width: u32,
        ranges: &[(u128, u128)],
    ) -> Result<PTy, CheckError> {
        let (runs, n) = canonical_ranges(width, ranges)?;
        let limit = CheckError::Limit(crate::error::Limit::PatternRanges);
        let runs = runs.get(..n).ok_or(limit)?;
        let mut terms = [PTy(0); 2 * MAX_PATTERN_RANGES];
        let terms = terms.get_mut(..2 * runs.len()).ok_or(limit)?;
        for (&(start, end), pair) in runs.iter().zip(terms.chunks_exact_mut(2)) {
            let [lo, hi] = pair else { return Err(limit) };
            *lo = self.intern(PNode::ConstValue { ty: value_ty, bits: start })?;
            *hi = self.intern(PNode::ConstValue { ty: value_ty, bits: end })?;
        }
        let list = self.intern_list(terms)?;
        self.intern(PNode::Pat(base, list))
    }

    /// The finite const value-set pattern type `base is in CONST_SLICE` in its canonical form.
    /// Each member is identified by its 128-bit canonical structural digest (as computed by
    /// `blaze_ty::pat_ty::ConstPatMember::digest128`). Digests are sorted and deduplicated by
    /// [`canonical_const_set`], and stored in `PNode::Pat(base, list)` with a leading
    /// `PNode::Never` tag followed by `PNode::ConstValue { ty: u128, bits: digest }` nodes, so
    /// value-set patterns never collide with range patterns ([`PortableTys::pattern`]) and work
    /// for any `StructuralPartialEq` base type (structs such as `SemVer`, `&str`, tuples, generic
    /// ADTs, scalars). Refuses empty sets (`Malformed::EmptyPatternSet`) and sets past
    /// `MAX_PATTERN_SET_MEMBERS` (`Limit::PatternSetMembers`).
    pub fn pattern_const_set(
        &mut self,
        base: PTy,
        member_digests: &[u128],
    ) -> Result<PTy, CheckError> {
        let (digests, n) = canonical_const_set(member_digests)?;
        let limit = CheckError::Limit(crate::error::Limit::PatternSetMembers);
        let digests = digests.get(..n).ok_or(limit)?;
        let mut terms = [PTy(0); 1 + MAX_PATTERN_SET_MEMBERS];
        let terms = terms.get_mut(..=digests.len()).ok_or(limit)?;
        let (tag, members) = terms.split_first_mut().ok_or(limit)?;
        *tag = self.intern(PNode::Never)?;
        let u128_ty = self.intern(PNode::Uint(UintTy::U128))?;
        for (&digest, slot) in digests.iter().zip(members.iter_mut()) {
            *slot = self.intern(PNode::ConstValue { ty: u128_ty, bits: digest })?;
        }
        let list = self.intern_list(terms)?;
        self.intern(PNode::Pat(base, list))
    }

    /// The trait object over `preds` (`ExTrait`, `ExProj` and `ExAuto` nodes of this table, in
    /// any order, repeats allowed) in its one form (`PNode::Dynamic`): the Reference, "Trait
    /// object types": the order and repetition of auto traits do not make another type.
    pub fn dynamic(&mut self, preds: &[PTy]) -> Result<PTy, CheckError> {
        self.dynamic_rows(preds, true)
    }

    /// The planted bug of `suite::dyn_objects::control_object_order`: rows kept as written.
    #[cfg(test)]
    pub(crate) fn dynamic_unsorted(&mut self, preds: &[PTy]) -> Result<PTy, CheckError> {
        self.dynamic_rows(preds, false)
    }

    /// [`PortableTys::dynamic`] through a shared borrow (as [`PortableTys::intern_shared`]): a
    /// head decoded into a body's table while the body's check reads it.
    pub fn dynamic_shared(&self, preds: &[PTy]) -> Result<PTy, CheckError> {
        let (list, n) = object_rows(self.view(), preds, true)?;
        let rows = list.get(..n).ok_or(CheckError::Limit(crate::error::Limit::ObjectPreds))?;
        let list = self.intern_list_shared(rows)?;
        self.intern_shared(PNode::Dynamic(list))
    }

    /// `dynamic`, its rows sorted by `object_pred_key` (`sort`) or, the planted bug, as written.
    fn dynamic_rows(&mut self, preds: &[PTy], sort: bool) -> Result<PTy, CheckError> {
        let (list, n) = object_rows(self.view(), preds, sort)?;
        let rows = list.get(..n).ok_or(CheckError::Limit(crate::error::Limit::ObjectPreds))?;
        let list = self.intern_list(rows)?;
        self.intern(PNode::Dynamic(list))
    }
}

/// A trait object's rows in its one order (`sort`; the planted bug: as written), repeats
/// dropped: the list `PNode::Dynamic` holds, its first `n` entries.
fn object_rows(view: PTys<'_>, preds: &[PTy], sort: bool) -> Result<([PTy; MAX_OBJECT_PREDS], usize), CheckError> {
    let limit = CheckError::Limit(crate::error::Limit::ObjectPreds);
    let bad = |p: PTy| CheckError::Malformed(Malformed::ObjectPreds { node: p.0 });
    let mut rows = [((0u8, 0u128, 0u64), 0usize, PTy(0)); MAX_OBJECT_PREDS];
    let rows = rows.get_mut(..preds.len()).ok_or(limit)?;
    // Stop at the first invalid node, but check its prefix for an earlier conflict.
    let mut len = 0;
    let validation: Result<(), CheckError> = preds.iter().zip(rows.iter_mut()).try_for_each(|(&p, row)| {
        let key = object_pred_key(view.node(p)?).ok_or_else(|| bad(p))?;
        *row = (key, len, p);
        len += 1;
        Ok(())
    });

    // The input index breaks ties, so the first row of each key is the one to keep.
    let rows = rows.get_mut(..len).ok_or(limit)?;
    rows.sort_unstable();
    let mut conflict = len;
    let mut n = 0usize;
    let mut previous = None;
    for i in 0..len {
        let &(key, index, p) = rows.get(i).ok_or(limit)?;
        if let Some((_, first)) = previous.filter(|&(prior, _)| prior == key) {
            // Only auto traits may repeat a key with a different node.
            if key.0 != 2 && first != p {
                conflict = conflict.min(index);
            }
        } else {
            previous = Some((key, p));
            *rows.get_mut(n).ok_or(limit)? = (key, index, p);
            n += 1;
        }
    }
    if conflict < len {
        return Err(bad(*preds.get(conflict).ok_or(limit)?));
    }
    validation?;
    let rows = rows.get_mut(..n).ok_or(limit)?;
    if !sort {
        rows.sort_unstable_by_key(|row| row.1);
    }
    let mut list = [PTy(0); MAX_OBJECT_PREDS];
    for (slot, &(_, _, p)) in list.iter_mut().zip(rows.iter()) {
        *slot = p;
    }
    Ok((list, n))
}

impl<'a> PortableTys<'a> {
    /// The list `tys`, interned.
    pub fn intern_list(&mut self, tys: &[PTy]) -> Result<List, CheckError> {
        if tys.is_empty() {
            return Ok(List::EMPTY);
        }
        let hash = list_hash(tys);
        match &mut self.own {
            Own::Owned { lists, index, .. } => match place_list(self.base, index, lists, hash, tys)? {
                Ok(found) => Ok(found),
                Err(new) => {
                    index.reserve_list()?;
                    with alloc = self.alloc { lists.try_extend_from_slice(tys) }.map_err(table_alloc)?;
                    file_list(index, hash, new)
                }
            },
            Own::Stable(s) => s.intern_list(self.base, hash, tys),
        }
    }

    /// [`PortableTys::intern_list`] through a shared borrow (as [`PortableTys::intern_shared`]).
    pub fn intern_list_shared(&self, tys: &[PTy]) -> Result<List, CheckError> {
        if tys.is_empty() {
            return Ok(List::EMPTY);
        }
        match &self.own {
            Own::Owned { .. } => Err(CheckError::Malformed(Malformed::SharedIntern)),
            Own::Stable(s) => s.intern_list(self.base, list_hash(tys), tys),
        }
    }

    /// The number of nodes (the base's and the own).
    pub fn len(&self) -> usize {
        self.base_lens().0 + self.own.nodes().len()
    }

    /// A copy of the whole table (base and own) in `alloc`, as a table of its own: every node
    /// and list at the same index, so a type of this table is the same type of the copy. The
    /// back half's one table starts as a copy of the records' table (program.rs), once.
    pub fn fork_in<'b>(&self, alloc: Alloc<'b>) -> Result<PortableTys<'b>, CheckError> {
        let mut out = PortableTys::new_in(alloc);
        let view = self.view();
        for (i, &n) in view.nodes().enumerate() {
            if let PNode::Record(s, l) = n {
                let idx = table_index(i)?;
                out.intern_record_with_defaults(s, l, view.record_defaults_tag(PTy(idx)))?;
            } else {
                out.intern(n)?;
            }
        }
        if let Some(b) = self.base {
            b.each_list_row(&mut |l| out.intern_list(view.list(l)?).map(drop))?;
        }
        self.each_list_row(&mut |l| out.intern_list(view.list(l)?).map(drop))?;
        out.copy_record_schemas_from(view)?;
        out.body = self.body.try_clone_in(alloc).map_err(table_alloc)?;
        out.try_adjusts = self.try_adjusts.try_clone_in(alloc).map_err(table_alloc)?;
        Ok(out)
    }
}

impl<'a> PartialEq for PortableTys<'a> {
    fn eq(&self, other: &PortableTys<'a>) -> bool {
        let (a, b) = (self.view(), other.view());
        a.len() == b.len()
            && a.lists_len() == b.lists_len()
            && a.record_schemas_len() == b.record_schemas_len()
            && a.record_names_len() == b.record_names_len()
            && a.record_defaults_len() == b.record_defaults_len()
            && a.block_hazards == b.block_hazards && a.fn_hazards == b.fn_hazards && a.is_patterns == b.is_patterns
            && a.callables == b.callables && a.param_callables == b.param_callables
            && self.try_adjusts.column::<0>() == other.try_adjusts.column::<0>()
            && self.try_adjusts.column::<1>() == other.try_adjusts.column::<1>()
            && self.try_adjusts.column::<2>() == other.try_adjusts.column::<2>()
            && a.nodes().eq(b.nodes())
            && a.lists().eq(b.lists())
            && a.record_schema_rows().eq(b.record_schema_rows())
            && a.record_names_iter().eq(b.record_names_iter())
            && a.record_defaults_iter().eq(b.record_defaults_iter())
    }
}

impl<'a> Eq for PortableTys<'a> {}

impl<'a> core::fmt::Debug for PortableTys<'a> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let (bn, bl) = self.base_lens();
        f.debug_struct("PortableTys")
            .field("body", &self.body)
            .field("try_adjusts", &self.try_adjusts)
            .field("base_nodes", &bn)
            .field("base_lists", &bl)
            .field("nodes", &self.own.nodes())
            .field("lists", &self.own.lists())
            .field("record_schemas", &self.own.record_schemas())
            .field("record_names", &self.own.record_names())
            .field("record_defaults", &self.own.record_defaults())
            .finish()
    }
}

/// What a body keeps of its table once the borrow of the shared table ends: its own nodes and
/// list entries, and how long the shared table was when the body began. Read with the shared
/// table passed again ([`OwnTys::view`]); the shared table only grows, so its first
/// `base_nodes` nodes still mean what they meant, and the ids it gained since are never read
/// through this body (its own ids occupy that range).
pub struct OwnTys<'a> {
    body: BodyMetadata<'a>,
    base_nodes: u32,
    base_lists: u32,
    base_record_schemas: u32,
    base_record_names: u32,
    base_record_defaults: u32,
    nodes: Vec<PNode, Alloc<'a>>,
    lists: Vec<PTy, Alloc<'a>>,
    record_schemas: Vec<(RecordSchema, List), Alloc<'a>>,
    record_names: Vec<Name, Alloc<'a>>,
    record_defaults: Vec<(PTy, u64), Alloc<'a>>,
    /// The body's types are the base's own (lowered straight into it): read it whole.
    whole: bool,
}

impl<'a> OwnTys<'a> {
    /// No types: a body whose types went into another table (`lower_again`).
    pub fn none(alloc: Alloc<'a>) -> OwnTys<'a> {
        OwnTys {
            body: BodyMetadata::new_in(alloc),
            base_nodes: 0,
            base_lists: 0,
            base_record_schemas: 0,
            base_record_names: 0,
            base_record_defaults: 0,
            nodes: Vec::new_in(alloc),
            lists: Vec::new_in(alloc),
            record_schemas: Vec::new_in(alloc),
            record_names: Vec::new_in(alloc),
            record_defaults: Vec::new_in(alloc),
            whole: false,
        }
    }

    /// A body lowered straight into the table it is read over (the seeded path: one body's
    /// private store, its table over [`Stable`] columns, no overlay): [`OwnTys::view`] is
    /// that table's own view, LIVE ([`PTys`]), so one table numbers every type once and a
    /// head imported into it during the check is read through a view taken before.
    pub fn in_base(alloc: Alloc<'a>) -> OwnTys<'a> {
        OwnTys { whole: true, ..OwnTys::none(alloc) }
    }

    /// The number of own nodes.
    pub fn own_len(&self) -> usize {
        self.nodes.len()
    }

    /// Copies the kept own columns into `alloc`.
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> OwnTys<'b> {
        OwnTys {
            body: self.body.clone_in(alloc),
            base_nodes: self.base_nodes,
            base_lists: self.base_lists,
            base_record_schemas: self.base_record_schemas,
            base_record_names: self.base_record_names,
            base_record_defaults: self.base_record_defaults,
            nodes: Vec::from_slice_in(&self.nodes, alloc),
            lists: Vec::from_slice_in(&self.lists, alloc),
            record_schemas: Vec::from_slice_in(&self.record_schemas, alloc),
            record_names: Vec::from_slice_in(&self.record_names, alloc),
            record_defaults: Vec::from_slice_in(&self.record_defaults, alloc),
            whole: self.whole,
        }
    }

    /// Appends one node to this body's table (`base` directly when `whole`, else this overlay's
    /// own nodes). Used when patching a body's deferred anonymous constant arguments.
    pub fn push_node(&mut self, base: &mut PortableTys<'_>, node: PNode) -> Result<PTy, CheckError> {
        if self.whole {
            return base.intern(node);
        }
        let id = PTy::from_parts(u32_to_usize(self.base_nodes), self.nodes.len())?;
        self.nodes.try_push(node).map_err(|refused| table_alloc(refused.why))?;
        Ok(id)
    }

    /// The body's table: `base`'s first nodes and list entries as they were when the body
    /// began, then the body's own. Refused (`Malformed::Overlay`) when `base` is shorter than
    /// that or is itself an overlay.
    pub fn view<'s>(&'s self, base: &'s PortableTys<'_>) -> Result<PTys<'s>, CheckError> {
        self.view_over(base, true)
    }

    /// The planted bug of the overlay test: the base read at its CURRENT length, so an id the
    /// shared table gained after the body began shadows the body's own type at that id.
    #[cfg(test)]
    pub(crate) fn view_untruncated<'s>(&'s self, base: &'s PortableTys<'_>) -> Result<PTys<'s>, CheckError> {
        self.view_over(base, false)
    }

    fn view_over<'s>(&'s self, base: &'s PortableTys<'_>, truncate: bool) -> Result<PTys<'s>, CheckError> {
        let have = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
        if base.base.is_some() {
            return Err(CheckError::Malformed(Malformed::Overlay { base: self.base_nodes, have: have(base.len()) }));
        }
        if self.whole {
            return Ok(base.view());
        }
        let (bn, bl) = (Cast::<u32, usize>::widen(self.base_nodes), Cast::<u32, usize>::widen(self.base_lists));
        let (brs, brn, brd) = (
            u32_to_usize(self.base_record_schemas),
            u32_to_usize(self.base_record_names),
            u32_to_usize(self.base_record_defaults),
        );
        let (base_nodes, base_lists) = (base.own.nodes(), base.own.lists());
        let (base_record_schemas, base_record_names, base_record_defaults) = (
            base.own.record_schemas(),
            base.own.record_names(),
            base.own.record_defaults(),
        );
        let (Some(nodes), Some(lists), Some(rs), Some(rn), Some(rd)) = (
            base_nodes.get(..bn),
            base_lists.get(..bl),
            base_record_schemas.get(..brs),
            base_record_names.get(..brn),
            base_record_defaults.get(..brd),
        ) else {
            let (want, got) = if base_nodes.len() < bn {
                (self.base_nodes, base_nodes.len())
            } else if base_lists.len() < bl {
                (self.base_lists, base_lists.len())
            } else if base_record_schemas.len() < brs {
                (self.base_record_schemas, base_record_schemas.len())
            } else if base_record_names.len() < brn {
                (self.base_record_names, base_record_names.len())
            } else {
                (self.base_record_defaults, base_record_defaults.len())
            };
            return Err(CheckError::Malformed(Malformed::Overlay { base: want, have: have(got) }));
        };
        // A different base can have enough rows but put the split inside
        // a name list. Nonempty ranges are consecutive in registration order.
        let names_end = match rs.iter().rev().find(|(_, list)| list.len != 0) {
            Some((_, list)) => u32_to_usize(list.start.checked_add(list.len).ok_or(CheckError::Malformed(Malformed::List {
                column: "types.record_names", start: list.start, len: list.len,
            }))?),
            None => 0,
        };
        if names_end != rn.len() {
            return Err(CheckError::Malformed(Malformed::Overlay {
                base: self.base_record_names, have: have(names_end),
            }));
        }
        let (nodes, lists, rs, rn, rd) = if truncate {
            (nodes, lists, rs, rn, rd)
        } else {
            (base_nodes, base_lists, base_record_schemas, base_record_names, base_record_defaults)
        };
        Ok(PTys::overlay(
            self.body.view(PTys::flat_with_record_defaults(nodes, lists, rs, rn, rd)),
            &self.nodes,
            &self.lists,
            &self.record_schemas,
            &self.record_names,
            &self.record_defaults,
        ))
    }
}

/// Sentinel word used for unused slots in [`EncodedTyNode`].
pub const ENCODED_TY_NONE: u32 = u32::MAX;

/// Fixed-width encoded portable type node (ten 32-bit words with no layout padding).
/// [`PTysView`] reads these columns in place and decodes each node on demand.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EncodedTyNode {
    pub w: [u32; 9],
    pub tag: u32,
}

/// Stable tag numbers for [`EncodedTyNode`].
pub mod encoded_ty_tag {
    pub const BOOL: u32 = 1;
    pub const CHAR: u32 = 2;
    pub const INT: u32 = 3;
    pub const UINT: u32 = 4;
    pub const FLOAT: u32 = 5;
    pub const STR: u32 = 6;
    pub const NEVER: u32 = 7;
    pub const TUPLE: u32 = 8;
    pub const REF: u32 = 9;
    pub const PTR: u32 = 10;
    pub const ARRAY: u32 = 11;
    pub const SLICE: u32 = 12;
    pub const PAT: u32 = 13;
    pub const ADT: u32 = 14;
    pub const FN_DEF: u32 = 15;
    pub const FN_PTR: u32 = 16;
    pub const CLOSURE: u32 = 17;
    pub const FUTURE: u32 = 18;
    pub const COROUTINE: u32 = 19;
    pub const PARAM: u32 = 20;
    pub const ALIAS: u32 = 21;
    pub const OPAQUE: u32 = 22;
    pub const INFER: u32 = 23;
    pub const ERROR: u32 = 24;
    pub const CONST_VALUE: u32 = 25;
    pub const CONST_PARAM: u32 = 26;
    pub const DYNAMIC: u32 = 27;
    pub const EX_TRAIT: u32 = 28;
    pub const EX_PROJ: u32 = 29;
    pub const EX_AUTO: u32 = 30;
    pub const FOREIGN: u32 = 31;
    pub const RECORD: u32 = 32;
    pub const UNION: u32 = 33;
    pub const OUT_REF: u32 = 34;
}

const fn split_u128_words(v: u128) -> (u32, u32, u32, u32) {
    (
        Cast::<u128, u32>::truncate(v),
        Cast::<u128, u32>::truncate(v >> 32),
        Cast::<u128, u32>::truncate(v >> 64),
        Cast::<u128, u32>::truncate(v >> 96),
    )
}

const fn join_u128_words([w0, w1, w2, w3]: [u32; 4]) -> u128 {
    Cast::<u32, u128>::widen(w0)
        | (Cast::<u32, u128>::widen(w1) << 32)
        | (Cast::<u32, u128>::widen(w2) << 64)
        | (Cast::<u32, u128>::widen(w3) << 96)
}

const fn encode_int_ty(t: IntTy) -> u32 {
    t.code()
}

const fn decode_int_ty(code: u32) -> Option<IntTy> {
    IntTy::of_code(code)
}

const fn encode_uint_ty(t: UintTy) -> u32 {
    t.code()
}

const fn decode_uint_ty(code: u32) -> Option<UintTy> {
    UintTy::of_code(code)
}

const fn encode_float_ty(t: FloatTy) -> u32 {
    Cast::<u8, u32>::widen(float_tag(t))
}

const fn decode_float_ty(code: u32) -> Option<FloatTy> {
    match code {
        0 => Some(FloatTy::F16),
        1 => Some(FloatTy::F32),
        2 => Some(FloatTy::F64),
        3 => Some(FloatTy::F128),
        _ => None,
    }
}

const fn encode_mutbl_word(m: Mutbl) -> u32 {
    Cast::<u8, u32>::widen(mutbl_tag(m))
}

const fn decode_mutbl_word(code: u32) -> Option<Mutbl> {
    match code {
        0 => Some(Mutbl::Not),
        1 => Some(Mutbl::Mut),
        _ => None,
    }
}

/// Encodes one [`PNode`] into its canonical 40-byte [`EncodedTyNode`].
pub fn encode_pnode(n: PNode) -> EncodedTyNode {
    let [mut w0, mut w1, mut w2, mut w3, mut w4, mut w5, mut w6, mut w7, mut w8] = [ENCODED_TY_NONE; 9];
    let split_u64 = |v: u64| (Cast::<u64, u32>::truncate(v), Cast::<u64, u32>::truncate(v >> 32));
    let tag = match n {
        PNode::Bool => encoded_ty_tag::BOOL,
        PNode::Char => encoded_ty_tag::CHAR,
        PNode::Int(t) => {
            w0 = encode_int_ty(t);
            encoded_ty_tag::INT
        }
        PNode::Uint(t) => {
            w0 = encode_uint_ty(t);
            encoded_ty_tag::UINT
        }
        PNode::Float(t) => {
            w0 = encode_float_ty(t);
            encoded_ty_tag::FLOAT
        }
        PNode::Str => encoded_ty_tag::STR,
        PNode::Never => encoded_ty_tag::NEVER,
        PNode::Tuple(l) => {
            (w0, w1) = (l.start, l.len);
            encoded_ty_tag::TUPLE
        }
        PNode::Record(s, l) => {
            (w0, w1) = split_u64(s.0);
            (w2, w3) = (l.start, l.len);
            encoded_ty_tag::RECORD
        }
        PNode::Union(l) => {
            (w0, w1) = (l.start, l.len);
            encoded_ty_tag::UNION
        }
        PNode::Ref(m, t) | PNode::Ptr(m, t) => {
            (w0, w1) = (encode_mutbl_word(m), t.0);
            if matches!(n, PNode::Ref(..)) { encoded_ty_tag::REF } else { encoded_ty_tag::PTR }
        }
        PNode::OutRef(t) => {
            w0 = t.0;
            encoded_ty_tag::OUT_REF
        }
        PNode::Array(t, len) => {
            (w0, w1) = (t.0, len.0);
            encoded_ty_tag::ARRAY
        }
        PNode::Slice(t) => {
            w0 = t.0;
            encoded_ty_tag::SLICE
        }
        PNode::Pat(t, l) => {
            w0 = t.0;
            (w1, w2) = (l.start, l.len);
            encoded_ty_tag::PAT
        }
        PNode::Adt(k, l) | PNode::FnDef(k, l) | PNode::Opaque(k, l) | PNode::ExTrait(k, l) => {
            (w0, w1, w2, w3) = split_u128_words(k.0);
            (w4, w5) = (l.start, l.len);
            if matches!(n, PNode::Adt(..)) {
                encoded_ty_tag::ADT
            } else if matches!(n, PNode::FnDef(..)) {
                encoded_ty_tag::FN_DEF
            } else if matches!(n, PNode::Opaque(..)) {
                encoded_ty_tag::OPAQUE
            } else {
                encoded_ty_tag::EX_TRAIT
            }
        }
        PNode::FnPtr(l, h) => {
            (w0, w1) = (l.start, l.len);
            w2 = u32::from(h.bits());
            encoded_ty_tag::FN_PTR
        }
        PNode::Closure { owner, ordinal, args } | PNode::Coroutine { owner, ordinal, args } => {
            (w0, w1, w2, w3) = split_u128_words(owner.0);
            w4 = ordinal;
            (w5, w6) = (args.start, args.len);
            if matches!(n, PNode::Closure { .. }) { encoded_ty_tag::CLOSURE } else { encoded_ty_tag::COROUTINE }
        }
        PNode::Future(e, a, b) => {
            (w0, w1, w2) = (e.0, a.0, b.0);
            encoded_ty_tag::FUTURE
        }
        PNode::Param(i) => {
            w0 = i;
            encoded_ty_tag::PARAM
        }
        PNode::ConstParam(i) => {
            w0 = i;
            encoded_ty_tag::CONST_PARAM
        }
        PNode::Alias { trait_, name, args } => {
            (w0, w1, w2, w3) = split_u128_words(trait_.0);
            (w4, w5) = split_u64(name.0);
            (w6, w7) = (args.start, args.len);
            encoded_ty_tag::ALIAS
        }
        PNode::ExProj { trait_, name, args, term } => {
            (w0, w1, w2, w3) = split_u128_words(trait_.0);
            (w4, w5) = split_u64(name.0);
            (w6, w7) = (args.start, args.len);
            w8 = term.0;
            encoded_ty_tag::EX_PROJ
        }
        PNode::Infer => encoded_ty_tag::INFER,
        PNode::Error => encoded_ty_tag::ERROR,
        PNode::ConstValue { ty, bits } => {
            w0 = ty.0;
            (w1, w2, w3, w4) = split_u128_words(bits);
            encoded_ty_tag::CONST_VALUE
        }
        PNode::Dynamic(l) => {
            (w0, w1) = (l.start, l.len);
            encoded_ty_tag::DYNAMIC
        }
        PNode::ExAuto(k) => {
            (w0, w1, w2, w3) = split_u128_words(k.0);
            encoded_ty_tag::EX_AUTO
        }
        PNode::Foreign(k) => {
            (w0, w1, w2, w3) = split_u128_words(k.0);
            encoded_ty_tag::FOREIGN
        }
    };
    EncodedTyNode { w: [w0, w1, w2, w3, w4, w5, w6, w7, w8], tag }
}

/// Decodes an [`EncodedTyNode`] strictly, refusing any non-canonical unused word.
pub fn decode_pnode(r: EncodedTyNode) -> Option<PNode> {
    let [w0, w1, w2, w3, w4, w5, w6, w7, w8] = r.w;
    let key = || ItemKey(join_u128_words([w0, w1, w2, w3]));
    let list = |start: u32, len: u32| {
        start.checked_add(len)?;
        Some(List { start, len })
    };
    let child = |id| (id != ENCODED_TY_NONE).then_some(PTy(id));
    let join_u64 = |lo: u32, hi: u32| u64::from(lo) | (u64::from(hi) << 32);
    let n = match r.tag {
        encoded_ty_tag::BOOL => PNode::Bool,
        encoded_ty_tag::CHAR => PNode::Char,
        encoded_ty_tag::INT => PNode::Int(decode_int_ty(w0)?),
        encoded_ty_tag::UINT => PNode::Uint(decode_uint_ty(w0)?),
        encoded_ty_tag::FLOAT => PNode::Float(decode_float_ty(w0)?),
        encoded_ty_tag::STR => PNode::Str,
        encoded_ty_tag::NEVER => PNode::Never,
        encoded_ty_tag::TUPLE => PNode::Tuple(list(w0, w1)?),
        encoded_ty_tag::RECORD => PNode::Record(RecordSchema(join_u64(w0, w1)), list(w2, w3)?),
        encoded_ty_tag::UNION => PNode::Union(list(w0, w1)?),
        encoded_ty_tag::REF => PNode::Ref(decode_mutbl_word(w0)?, child(w1)?),
        encoded_ty_tag::OUT_REF => PNode::OutRef(child(w0)?),
        encoded_ty_tag::PTR => PNode::Ptr(decode_mutbl_word(w0)?, child(w1)?),
        encoded_ty_tag::ARRAY => PNode::Array(child(w0)?, child(w1)?),
        encoded_ty_tag::SLICE => PNode::Slice(child(w0)?),
        encoded_ty_tag::PAT => PNode::Pat(child(w0)?, list(w1, w2)?),
        encoded_ty_tag::ADT => PNode::Adt(key(), list(w4, w5)?),
        encoded_ty_tag::FN_DEF => PNode::FnDef(key(), list(w4, w5)?),
        encoded_ty_tag::OPAQUE => PNode::Opaque(key(), list(w4, w5)?),
        encoded_ty_tag::EX_TRAIT => PNode::ExTrait(key(), list(w4, w5)?),
        encoded_ty_tag::FN_PTR => {
            let Ok(bits) = u8::try_from(w2) else { return None };
            // The final entry is the return type, even for a nullary function.
            if w1 == 0 {
                return None;
            }
            PNode::FnPtr(list(w0, w1)?, FnPtrHeader::from_bits(bits)?)
        }
        encoded_ty_tag::CLOSURE => PNode::Closure { owner: key(), ordinal: w4, args: list(w5, w6)? },
        encoded_ty_tag::COROUTINE => PNode::Coroutine { owner: key(), ordinal: w4, args: list(w5, w6)? },
        encoded_ty_tag::FUTURE => PNode::Future(ExprId(w0), child(w1)?, child(w2)?),
        encoded_ty_tag::PARAM => PNode::Param(w0),
        encoded_ty_tag::CONST_PARAM => PNode::ConstParam(w0),
        encoded_ty_tag::ALIAS => PNode::Alias { trait_: key(), name: Name(join_u64(w4, w5)), args: list(w6, w7)? },
        encoded_ty_tag::EX_PROJ => {
            PNode::ExProj { trait_: key(), name: Name(join_u64(w4, w5)), args: list(w6, w7)?, term: child(w8)? }
        }
        encoded_ty_tag::INFER => PNode::Infer,
        encoded_ty_tag::ERROR => PNode::Error,
        encoded_ty_tag::CONST_VALUE => PNode::ConstValue { ty: child(w0)?, bits: join_u128_words([w1, w2, w3, w4]) },
        encoded_ty_tag::DYNAMIC => PNode::Dynamic(list(w0, w1)?),
        encoded_ty_tag::EX_AUTO => PNode::ExAuto(key()),
        encoded_ty_tag::FOREIGN => PNode::Foreign(key()),
        _ => return None,
    };
    (encode_pnode(n) == r).then_some(n)
}

/// Zero-copy read-only view over mapped portable type columns (`EncodedTyNode` / `u32`
/// slices). Opening and querying a [`PTysView`] performs **0 heap allocations** and **0
/// `Vec<PNode>` decodes**; individual nodes decode on demand in O(1).
#[derive(Clone, Copy, Debug)]
pub struct PTysView<'b> {
    nodes: &'b [EncodedTyNode],
    lists: &'b [u32],
    /// Each entry is `[schema.0, u64::from(list.start) | (u64::from(list.len) << 32)]`.
    record_schemas: &'b [[u64; 2]],
    record_names: &'b [u64],
    /// Nonzero defaults in strictly increasing record ID order, as in intern_tagged_record.
    record_defaults: &'b [[u64; 2]],
}

impl<'b> PTysView<'b> {
    /// The empty zero-copy table.
    pub const EMPTY: PTysView<'static> = PTysView {
        nodes: &[],
        lists: &[],
        record_schemas: &[],
        record_names: &[],
        record_defaults: &[],
    };

    /// Constructs a zero-copy view over mmap'd portable type columns.
    pub const fn new(
        nodes: &'b [EncodedTyNode],
        lists: &'b [u32],
        record_schemas: &'b [[u64; 2]],
        record_names: &'b [u64],
        record_defaults: &'b [[u64; 2]],
    ) -> PTysView<'b> {
        PTysView { nodes, lists, record_schemas, record_names, record_defaults }
    }

    /// Constructs a zero-copy view from nodes and list-entry words alone.
    pub const fn flat(nodes: &'b [EncodedTyNode], lists: &'b [u32]) -> PTysView<'b> {
        PTysView {
            nodes,
            lists,
            record_schemas: &[],
            record_names: &[],
            record_defaults: &[],
        }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub const fn lists_len(&self) -> usize {
        self.lists.len()
    }

    #[inline]
    pub const fn raw_nodes(&self) -> &'b [EncodedTyNode] {
        self.nodes
    }

    #[inline]
    pub const fn raw_lists(&self) -> &'b [u32] {
        self.lists
    }

    #[inline]
    pub const fn raw_record_schemas(&self) -> &'b [[u64; 2]] {
        self.record_schemas
    }

    #[inline]
    pub const fn raw_record_names(&self) -> &'b [u64] {
        self.record_names
    }

    /// Decodes node `t` on the fly in O(1); `None` past the table or on a non-canonical row.
    #[inline]
    pub fn get(&self, t: PTy) -> Option<PNode> {
        let idx = u32_to_usize(t.0);
        let row = *self.nodes.get(idx)?;
        decode_pnode(row)
    }

    /// Decodes node `t`, returning [`Malformed::TypeOrder`] when absent or invalid.
    #[inline]
    pub fn node(&self, t: PTy) -> Result<PNode, CheckError> {
        match self.get(t) {
            Some(n) => Ok(n),
            None => Err(CheckError::Malformed(Malformed::TypeOrder { node: t.0, child: t.0 })),
        }
    }

    /// Raw `u32` list slice for `l`, zero-copy.
    #[inline]
    pub fn list_words(&self, l: List) -> Result<&'b [u32], CheckError> {
        match l.start.checked_add(l.len).and_then(|end| self.lists.get(u32_to_usize(l.start)..u32_to_usize(end))) {
            Some(s) => Ok(s),
            None => Err(CheckError::Malformed(Malformed::List {
                column: "types.lists",
                start: l.start,
                len: l.len,
            })),
        }
    }

    /// Iterates the [`PTy`] elements of list `l` without allocating.
    #[inline]
    pub fn list_iter(&self, l: List) -> Result<impl Iterator<Item = PTy> + Clone + 'b, CheckError> {
        Ok(self.list_words(l)?.iter().copied().map(PTy))
    }

    /// The `u64` value of a `ConstValue` node, if `t` is one and fits in `u64`.
    #[inline]
    pub fn value_u64(&self, t: PTy) -> Option<u64> {
        let PNode::ConstValue { bits, .. } = self.get(t)? else { return None };
        u64::try_from(bits).ok()
    }

    // Flat tables may have no schema metadata. Distinguish that legitimate
    // case from a registered row that cannot be resolved during import.
    fn checked_record_names(&self, schema: RecordSchema) -> Result<Option<&'b [u64]>, CheckError> {
        let mut names = None;
        self.visit_schemas(|key, fields| key != schema || names.replace(fields).is_none())?;
        Ok(names)
    }

    /// Canonical sorted field-name hashes registered for structural record `schema`.
    pub fn record_names(&self, schema: RecordSchema) -> Option<&'b [u64]> {
        match self.checked_record_names(schema) {
            Ok(names) => names,
            Err(_) => None,
        }
    }

    /// Canonical field index of `name` in structural record `schema`.
    pub fn record_field_index(&self, schema: RecordSchema, name: Name) -> Option<u32> {
        let names = self.record_names(schema)?;
        names.iter().position(|&n| n == name.0).and_then(|i| u32::try_from(i).ok())
    }

    /// Owner-scoped defaults tag for record node `ty` (`0` if untagged).
    #[inline]
    pub fn record_defaults_tag(&self, ty: PTy) -> u64 {
        let want = u64::from(ty.0);
        match self.record_defaults.binary_search_by_key(&want, |&[id, _]| id) {
            Ok(i) => self.record_defaults.get(i).map_or(0, |&[_, tag]| tag),
            Err(_) => 0,
        }
    }

    pub(crate) fn collect_children(
        &self, node: PNode, out: &mut blaze_own::cap::Vec<PTy>,
    ) -> Result<(), CheckError> using alloc: Alloc<'_> {
        let mut sink = ChildSink {
            push: |p| with alloc = alloc { out.try_push(p) }.map_err(|r| table_alloc(r.why)),
            result: Ok(()),
        };
        self.children_of(node, &mut sink)?;
        sink.result
    }

    /// Appends every direct child of `node` in declaration order (matches [`PTys::children_of`]).
    pub fn children_of(&self, node: PNode, out: &mut impl Extend<PTy>) -> Result<(), CheckError> {
        let children = |list: List| {
            let words = self.list_words(list)?;
            if words.len() > crate::machine::MAX_TYPE_STEPS {
                return Err(CheckError::Limit(crate::error::Limit::Steps));
            }
            Ok(words.iter().copied().map(PTy))
        };
        match node {
            PNode::Dynamic(l) if u32_to_usize(l.len) > MAX_OBJECT_PREDS => {
                return Err(CheckError::Limit(crate::error::Limit::ObjectPreds));
            }
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Opaque(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. }
            | PNode::Alias { args: l, .. }
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => {
                out.extend(children(l)?);
            }
            PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => {
                out.extend([t]);
            }
            PNode::Future(_, a, b) | PNode::Array(a, b) => out.extend([a, b]),
            PNode::Pat(base, ranges) => {
                let values = children(ranges)?;
                out.extend([base]);
                out.extend(values);
            }
            PNode::ExProj { args, term, .. } => {
                out.extend(children(args)?);
                out.extend([term]);
            }
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::Infer
            | PNode::Error
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => {}
        }
        Ok(())
    }

    /// Validates all nodes and lists in place without allocating: every node decodes canonically,
    /// every list lies within `lists`, every child has a strictly smaller index than its parent,
    /// object predicates and record defaults are canonical, and record names are in bounds.
    pub fn validate(&self) -> Result<(), CheckError> {
        let n_nodes = table_index(self.nodes.len())?;
        table_index(self.lists.len())?;
        for &entry in self.lists {
            if entry >= n_nodes {
                return Err(CheckError::Malformed(Malformed::TypeOrder { node: n_nodes, child: entry }));
            }
        }
        for (idx, &raw) in self.nodes.iter().enumerate() {
            let i = table_index(idx)?;
            let node = decode_pnode(raw).ok_or(CheckError::Malformed(Malformed::TypeOrder { node: i, child: i }))?;
            let check_child = |c: PTy| -> Result<(), CheckError> {
                if c.0 >= i {
                    return Err(CheckError::Malformed(Malformed::TypeOrder { node: i, child: c.0 }));
                }
                Ok(())
            };
            let check_list = |l: List| -> Result<(), CheckError> {
                for &w in self.list_words(l)? {
                    if w >= i {
                        return Err(CheckError::Malformed(Malformed::TypeOrder { node: i, child: w }));
                    }
                }
                Ok(())
            };
            match node {
                PNode::Tuple(l)
                | PNode::Record(_, l)
                | PNode::Union(l)
                | PNode::Adt(_, l)
                | PNode::FnDef(_, l)
                | PNode::FnPtr(l, _)
                | PNode::Opaque(_, l)
                | PNode::Closure { args: l, .. }
                | PNode::Coroutine { args: l, .. }
                | PNode::Alias { args: l, .. }
                | PNode::ExTrait(_, l) => check_list(l)?,
                PNode::Dynamic(l) => self.validate_object(PTy(i), l)?,
                PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => {
                    check_child(t)?;
                }
                PNode::Future(_, a, b) | PNode::Array(a, b) => {
                    check_child(a)?;
                    check_child(b)?;
                }
                PNode::Pat(base, ranges) => {
                    check_child(base)?;
                    check_list(ranges)?;
                }
                PNode::ExProj { args, term, .. } => {
                    check_list(args)?;
                    check_child(term)?;
                }
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Param(_)
                | PNode::ConstParam(_)
                | PNode::Infer
                | PNode::Error
                | PNode::ExAuto(_)
                | PNode::Foreign(_) => {}
            }
        }
        self.validate_defaults()?;
        self.visit_schemas(|_, _| true)
    }

    fn validate_object(&self, owner: PTy, list: List) -> Result<(), CheckError> {
        if u32_to_usize(list.len) > MAX_OBJECT_PREDS {
            return Err(CheckError::Limit(crate::error::Limit::ObjectPreds));
        }
        let mut previous = None;
        for pred in self.list_iter(list)? {
            if pred.0 >= owner.0 {
                return Err(CheckError::Malformed(Malformed::TypeOrder { node: owner.0, child: pred.0 }));
            }
            let bad = CheckError::Malformed(Malformed::ObjectPreds { node: pred.0 });
            let key = object_pred_key(self.node(pred)?).ok_or(bad)?;
            if previous.is_some_and(|old| old >= key) {
                return Err(bad);
            }
            previous = Some(key);
        }
        Ok(())
    }

    fn validate_defaults(&self) -> Result<(), CheckError> {
        let mut previous = None;
        for &[raw, tag] in self.record_defaults {
            let id = Cast::<u64, u32>::narrow(raw).map_err(|cause| CheckError::Limit(crate::Limit::Narrowed(cause)))?;
            if tag == 0 || previous.is_some_and(|old| old >= id) || !matches!(self.get(PTy(id)), Some(PNode::Record(..))) {
                return Err(CheckError::Malformed(Malformed::List { column: "types.record_defaults", start: id, len: 1 }));
            }
            previous = Some(id);
        }
        Ok(())
    }

    // Even individually in-bounds slices can overlap, skip names, or leave
    // a tail. Apply the same layout check before lookup and mapped import.
    fn visit_schemas(&self, mut accept: impl FnMut(RecordSchema, &'b [u64]) -> bool) -> Result<(), CheckError> {
        let mut next = 0u32;
        for (i, &[key, packed]) in self.record_schemas.iter().enumerate() {
            let start = Cast::<u64, u32>::truncate(packed);
            let len = Cast::<u64, u32>::truncate(packed >> 32);
            let bad = CheckError::Malformed(Malformed::List { column: "types.record_names", start, len });
            if start != (if len == 0 { 0 } else { next }) {
                return Err(bad);
            }
            let end = start.checked_add(len).ok_or(bad)?;
            let names = self.record_names.get(u32_to_usize(start)..u32_to_usize(end)).ok_or(bad)?;
            next = next.max(end);
            if !accept(RecordSchema(key), names) {
                let start = table_index(i)?;
                return Err(CheckError::Malformed(Malformed::List {
                    column: "types.record_schemas", start, len: 1,
                }));
            }
        }
        if u32_to_usize(next) != self.record_names.len() {
            return Err(CheckError::Malformed(Malformed::List {
                column: "types.record_names", start: next, len: 0,
            }));
        }
        Ok(())
    }
}

/// Produces the exact same content hash as [`ContentHash`] for [`PTys`] (rule 25: zero-copy view
/// and decoded table agree bit-for-bit on table identity).
impl ContentHash for PTysView<'_> {
    fn hash_into(&self, h: &mut StableHasher) {
        hash_table_len(h, self.nodes.len(), self.record_schemas.len(), self.record_names.len());
        for (i, &raw) in self.nodes.iter().enumerate() {
            if let Some(n) = decode_pnode(raw) {
                hash_node(&n, h);
                if matches!(n, PNode::Record(..)) {
                    let tag = u32::try_from(i).map_or(0, |idx| self.record_defaults_tag(PTy(idx)));
                    h.u64(tag);
                }
            } else {
                // Views can be hashed before validation. Preserve corrupt rows
                // under a tag outside hash_node's valid discriminants.
                h.tag(u8::MAX);
                h.u32(raw.tag);
                for word in raw.w {
                    h.u32(word);
                }
            }
        }
        h.u64(u64::try_from(self.lists.len()).unwrap_or(u64::MAX));
        for &t in self.lists {
            h.u32(t);
        }
        hash_record_columns(
            h, self.record_schemas.len(), self.record_schemas.iter().copied(),
            self.record_names.len(), self.record_names.iter().copied(),
        );
    }
}

impl<'a> PortableTys<'a> {
    /// Copies `root` from a zero-copy [`PTysView`] into this table, optionally substituting
    /// `Param(i)` / `ConstParam(i)` with `args[i]` iteratively (zero host recursion).
    pub fn copy_from_view(&mut self, src: PTysView<'_>, root: PTy, args: Option<&[PTy]>) -> Result<PTy, CheckError> {
        let alloc = self.alloc();
        let mut mapped = HashMap::new_in(alloc);
        let mut stack = scratch_vec::<(PTy, bool)>(alloc);
        let mut children = scratch_vec::<PTy>(alloc);
        let mut name_buf = scratch_vec::<Name>(alloc);
        // Only record imports need this index. Consume each schema once,
        // even when many instantiations or defaults share its field names.
        let mut schemas = HashMap::new_in(alloc);
        let mut indexed = false;
        let mut remaining = crate::machine::MAX_TYPE_STEPS;
        with alloc = alloc { stack.try_push((root, false)) }.map_err(|r| table_alloc(r.why))?;
        while let Some((at, expanded)) = stack.pop() {
            if mapped.contains_key(&at) {
                continue;
            }
            let node = src.node(at)?;
            if let (Some(repl), PNode::Param(index) | PNode::ConstParam(index)) = (args, node) {
                let site = crate::error::ParamSite::PortableSubstitution { root, node: at };
                let count = table_index(repl.len())?;
                let &arg = repl.get(u32_to_usize(index)).ok_or(CheckError::Malformed(Malformed::Param {
                    index,
                    args: count,
                    site,
                }))?;
                self.view().node(arg)?;
                mapped.insert(at, arg);
                continue;
            }
            if let (false, PNode::Dynamic(list)) = (expanded, node) {
                src.validate_object(at, list)?;
            }
            if let (false, PNode::Record(schema, _)) = (expanded, node) {
                if !indexed {
                    src.validate_defaults()?;
                    src.visit_schemas(|key, fields| schemas.insert(key, fields).is_none())?;
                    indexed = true;
                }
                if let Some(fields) = schemas.remove(&schema) {
                    name_buf.clear();
                    with alloc = alloc { name_buf.try_extend_from_iter(fields.iter().copied().map(Name)) }
                        .map_err(table_alloc)?;
                    self.register_record_schema(schema, &name_buf)?;
                }
            }
            children.clear();
            with alloc = alloc { src.collect_children(node, &mut children) }?;
            if children.is_empty() {
                let value = self.rebuild(node, &children, src.record_defaults_tag(at))?;
                mapped.insert(at, value);
                continue;
            }
            if !expanded {
                with alloc = alloc { schedule_children(&mut stack, &mut remaining, at, &children) }?;
                continue;
            }
            for child in children.iter_mut() {
                let replacement = *mapped.get(child).ok_or(CheckError::Malformed(Malformed::TypeOrder { node: at.0, child: child.0 }))?;
                *child = replacement;
            }
            let value = self.rebuild(node, &children, src.record_defaults_tag(at))?;
            mapped.insert(at, value);
        }
        mapped.get(&root).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }))
    }
}

#[cfg(test)]
mod ptys_view_tests {
    use super::{
        Alloc, Box, Cell, Full, PNode, PTy, PTysView, PortableTys, Stable, decode_pnode, encode_pnode,
    };
    use crate::hash::{ContentHash, StableHasher};
    use crate::ids::{IntTy, ItemKey, List, Mutbl, Name, RecordSchema, UintTy};
    use crate::tests::success;
    use blaze_own::Vec;
    use blaze_own::testing::heap;

    #[test]
    fn stable_table_construction_preserves_allocation_refusal() {
        let fail = blaze_own::testing::FailAt::at(heap().alloc(), 0);
        let owner = blaze_own::Erased::new(&fail);
        let result = PortableTys::new_stable(
            owner.handle(), column(&[]), column(&[]), column(&[]), column(&[]), column(&[]),
        );
        assert!(matches!(
            result,
            Err(crate::CheckError::Limit(crate::Limit::Allocation(blaze_own::AllocFailure::Refused { .. })))
        ));
    }

    #[test]
    fn schema_allocation_refusal_keeps_the_cause_and_publishes_nothing() {
        const SCHEMA: RecordSchema = RecordSchema(7);
        const NAMES: &[Name] = &[Name(10)];
        // Both paths allocate the index box and map. Owned columns also grow twice.
        for (stable, at) in [(false, 0), (false, 1), (false, 2), (false, 3), (true, 0), (true, 1)] {
            let fail = blaze_own::testing::FailAt::never(heap().alloc());
            let owner = blaze_own::Erased::new(&fail);
            let mut table = if stable {
                success(PortableTys::new_stable(
                    owner.handle(), column(&[]), column(&[]),
                    column(&[(SCHEMA, List { start: 0, len: 1 })]), column(NAMES), column(&[]),
                ))
            } else {
                PortableTys::new_in(owner.handle())
            };
            fail.fail_at(fail.seen() + at);
            assert!(matches!(
                table.register_record_schema(SCHEMA, NAMES),
                Err(crate::CheckError::Limit(crate::Limit::Allocation(blaze_own::AllocFailure::Refused { .. })))
            ));
            assert_eq!(table.view().record_names(SCHEMA), None);
            assert_eq!(table.view().record_names_len(), 0);
            assert_eq!(table.view().record_schemas_len(), 0);
            assert_eq!(table.register_record_schema(SCHEMA, NAMES), Ok(()));
            assert_eq!(table.view().record_names(SCHEMA), Some(NAMES));
            assert_eq!(table.view().record_schemas_len(), 1);
        }
    }

    #[test]
    fn overlay_ids_reserve_the_vacant_ordinal() {
        let base = crate::u32_to_usize(u32::MAX) - 2;
        assert_eq!(PTy::from_parts(base, 1), Ok(PTy(u32::MAX - 1)));
        assert_eq!(PTy::from_parts(base, 2), Err(super::table_full(super::Full)));
        assert_eq!(PTy::from_parts(usize::MAX, 1), Err(super::table_full(super::Full)));
    }

    #[test]
    fn overflowing_list_end_is_rejected_before_copy() {
        assert_eq!(super::appended_list(crate::u32_to_usize(u32::MAX) - 1, 1, 1), Err(super::table_full(Full)));
        let list = List { start: u32::MAX, len: 1 };
        let nodes = [encode_pnode(PNode::Tuple(list))];
        let view = PTysView::flat(&nodes, &[]);
        assert!(view.validate().is_err());
        let mut dst = PortableTys::new_in(heap().alloc());
        assert!(dst.copy_from_view(view, PTy(0), None).is_err());
        assert_eq!(dst.len(), 0);
    }

    #[test]
    fn node_slots_compare_content_on_a_probe_collision() {
        use core::hash::BuildHasher;

        let mut table = success(PortableTys::with_capacity_in(2, 0, 0, heap().alloc()));
        // Nine keys guarantee a shared initial slot in the eight-slot table.
        let mut first = [None; 8];
        for i in 0..9 {
            let node = PNode::Param(i);
            let slot = usize::from(blaze_hash::FixedState.hash_one(node).to_le_bytes()[0] & 7);
            if let Some(other) = first[slot] {
                assert_eq!(table.intern(other), Ok(PTy(0)));
                assert_eq!(table.intern(node), Ok(PTy(1)));
                assert_eq!(table.intern(other), Ok(PTy(0)));
                assert_eq!(table.intern(node), Ok(PTy(1)));
                return;
            }
            first[slot] = Some(node);
        }
        panic!("nine nodes cannot occupy distinct slots in an eight-slot table");
    }

    #[test]
    fn node_slots_preserve_identity_across_growth_overlay_and_reset() {
        let alloc = heap().alloc();
        let mut base = PortableTys::new_in(alloc);
        let schema = RecordSchema(7);
        let plain = PNode::Record(schema, List::EMPTY);
        let tagged = success(base.intern_record_with_defaults(schema, List::EMPTY, 9));
        for i in 0..2048 {
            assert_eq!(base.intern(PNode::Param(i)), Ok(PTy(i + 1)));
        }
        let ordinary = success(base.intern(plain));
        assert_ne!(ordinary, tagged);
        {
            let mut overlay = success(PortableTys::over(&base, alloc));
            assert_eq!(overlay.intern(plain), Ok(ordinary));
            assert_eq!(overlay.intern_record_with_defaults(schema, List::EMPTY, 9), Ok(tagged));
            for i in 0..2048 {
                assert_eq!(overlay.intern(PNode::Param(i)), Ok(PTy(i + 1)));
                assert_eq!(overlay.intern(PNode::ConstParam(i)), Ok(PTy(i + 2050)));
            }
            for i in (0..2048).rev() {
                assert_eq!(overlay.intern(PNode::ConstParam(i)), Ok(PTy(i + 2050)));
            }
        }
        base.clear();
        assert_eq!(base.intern(plain), Ok(PTy(0)));
        assert_eq!(base.intern(PNode::Param(17)), Ok(PTy(1)));
    }

    fn column<E: PartialEq + 'static>(rows: &'static [E]) -> Box<dyn Stable<E>, Alloc<'static>> {
        // Fixed storage accepts exactly the prescribed sequence, then fills.
        struct Column<T: 'static> {
            rows: &'static [T],
            len: Cell<u32>,
        }
        impl<T: PartialEq + 'static> Stable<T> for Column<T> {
            fn extend(&self, values: &[T]) -> Result<u32, Full> {
                let start = self.len.get();
                if !self.rows[crate::u32_to_usize(start)..].starts_with(values) {
                    return Err(Full);
                }
                self.len.set(super::stable_end(start, values.len())?);
                Ok(start)
            }

            fn as_slice(&self) -> &[T] {
                &self.rows[..crate::u32_to_usize(self.len.get())]
            }

            fn clear(&mut self) {
                self.len.set(0);
            }
        }
        Box::new_in(Column { rows, len: Cell::new(0) }, heap().alloc())
    }

    #[test]
    fn stable_base_cannot_renumber_live_overlay_entries() {
        const SCHEMA: RecordSchema = RecordSchema(7);
        const RECORD: PNode = PNode::Record(SCHEMA, List::EMPTY);
        let alloc = heap().alloc();
        let base = success(PortableTys::new_stable(
            alloc, column(&[RECORD, PNode::Char]), column(&[PTy(0)]),
            column(&[(SCHEMA, List::EMPTY)]), column(&[]), column(&[(PTy(0), 1)]),
        ));
        assert_eq!(base.intern_record_with_defaults_shared(SCHEMA, List::EMPTY, 1), Ok(PTy(0)));
        let mut overlay = success(PortableTys::over(&base, alloc));
        let sibling = success(PortableTys::over(&base, alloc));
        let ty = success(overlay.intern_record_with_defaults(SCHEMA, List::EMPTY, 2));
        let list = success(overlay.intern_list(&[ty]));
        drop(sibling);
        assert!(base.intern_shared(PNode::Char).is_err());
        assert!(base.intern_list_shared(&[PTy(0)]).is_err());
        assert!(base.register_record_schema_shared(SCHEMA, &[]).is_err());
        assert_eq!(overlay.view().record_defaults_tag(PTy(0)), 1);
        assert_eq!(overlay.view().record_defaults_tag(ty), 2);
        assert_eq!(success(overlay.view().list(list)), &[ty]);
        overlay.clear();
        assert_eq!(base.intern_shared(PNode::Char), Ok(PTy(1)));
        assert!(base.intern_list_shared(&[PTy(0)]).is_ok());
        assert!(base.register_record_schema_shared(SCHEMA, &[]).is_ok());
        assert!(base.register_record_schema_shared(SCHEMA, &[Name(1)]).is_err());
    }

    #[test]
    fn conflicting_schema_registration_cannot_rebind_a_field() {
        let alloc = heap().alloc();
        let mut base = PortableTys::new_in(alloc);
        let schema = RecordSchema(7);
        success(base.register_record_schema(schema, &[Name(1)]));
        let mut overlay = success(PortableTys::over(&base, alloc));
        assert_eq!(overlay.register_record_schema(schema, &[Name(1)]), Ok(()));
        assert_eq!(overlay.register_record_schema(schema, &[Name(2)]), Err(super::table_full(Full)));
        assert_eq!(overlay.view().record_field_index(schema, Name(1)), Some(0));
        assert_eq!(overlay.view().record_field_index(schema, Name(2)), None);
    }

    #[test]
    fn schema_delta_keeps_snapshot_ordinals_and_live_name_offsets() {
        const ADDED: RecordSchema = RecordSchema(8);
        const NAMES: &[Name] = &[Name(22), Name(11)];
        let alloc = heap().alloc();
        let mut base = PortableTys::new_in(alloc);
        success(base.register_record_schema(RecordSchema(7), &[Name(10)]));
        success(base.register_record_schema(RecordSchema::EMPTY, &[]));
        let kept = {
            let overlay = success(PortableTys::over_stable(
                &base, alloc, column(&[]), column(&[]),
                column(&[(ADDED, List { start: 1, len: 2 })]), column(NAMES), column(&[]),
            ));
            let before = overlay.view();
            success(overlay.register_record_schema_shared(ADDED, NAMES));
            success(overlay.register_record_schema_shared(ADDED, NAMES));
            assert_eq!(before.record_field_index(ADDED, Name(11)), Some(1));
            assert_eq!(before.record_schemas().count(), 2);
            let after = overlay.view();
            assert_eq!(after.record_schemas().size_hint(), (3, Some(3)));
            assert!(after.record_schemas().skip(before.record_schemas_len()).eq([(ADDED, NAMES)]));
            assert_eq!(after.record_schemas().nth(1), Some((RecordSchema::EMPTY, &[][..])));
            assert_eq!(after.record_schemas().nth(usize::MAX), None);
            let fork = success(overlay.fork_in(alloc));
            assert!(fork.view().record_schemas().eq(after.record_schemas()));
            success(overlay.keep_in(alloc)).clone_in(alloc)
        };
        success(base.register_record_schema(RecordSchema(9), &[Name(12)]));
        let snapshot = success(kept.view(&base));
        assert_eq!(snapshot.record_names(RecordSchema(9)), None);
        assert_eq!(snapshot.record_names(ADDED), Some(NAMES));
        let mut wrong = PortableTys::new_in(alloc);
        success(wrong.register_record_schema(RecordSchema(7), NAMES));
        success(wrong.register_record_schema(RecordSchema::EMPTY, &[]));
        assert!(kept.view(&wrong).is_err());
    }

    #[test]
    fn failed_schema_append_hides_uncommitted_names_and_leaves_no_index_entry() {
        let mut table = success(PortableTys::new_stable(
            heap().alloc(), column(&[]), column(&[]), column(&[]), column(&[Name(3)]), column(&[]),
        ));
        let live = table.view();
        assert!(table.register_record_schema_shared(RecordSchema(4), &[Name(3)]).is_err());
        assert_eq!(live.record_names(RecordSchema(4)), None);
        assert_eq!(table.view().record_names_len(), 0);
        assert_eq!(table.view().record_schemas_len(), 0);
        table.clear();
        assert_eq!(table.view().record_names_len(), 0);
    }

    #[test]
    fn mapped_record_import_shares_names_across_defaults() {
        let schema = RecordSchema(7);
        let record = encode_pnode(PNode::Record(schema, List { start: 0, len: 1 }));
        let nodes = [
            encode_pnode(PNode::Bool), record, record,
            encode_pnode(PNode::Tuple(List { start: 1, len: 2 })),
        ];
        let view = PTysView::new(&nodes, &[0, 1, 2], &[[7, 1 << 32]], &[9], &[[1, 1], [2, 2]]);
        success(view.validate());
        let mut dst = PortableTys::new_in(heap().alloc());
        let root = success(dst.copy_from_view(view, PTy(3), None));
        let copied = dst.view();
        assert_eq!(copied.record_schemas_len(), 1);
        assert_eq!(copied.record_names(schema), Some(&[Name(9)][..]));
        let PNode::Tuple(fields) = success(copied.node(root)) else { panic!("missing tuple") };
        let values = success(copied.list(fields));
        assert_eq!(copied.record_defaults_tag(values[0]), 1);
        assert_eq!(copied.record_defaults_tag(values[1]), 2);
    }

    #[test]
    fn mapped_schema_import_rejects_invalid_or_ambiguous_registered_names() {
        let nodes = [encode_pnode(PNode::Record(RecordSchema(7), List::EMPTY))];
        let mut dst = PortableTys::new_in(heap().alloc());
        for packed in [1, 2 << 32, (1 << 32) | u64::from(u32::MAX)] {
            let rows = [[7, packed]];
            let view = PTysView::new(&nodes, &[], &rows, &[], &[]);
            assert!(view.validate().is_err());
            assert_eq!(view.record_names(RecordSchema(7)), None);
            assert!(dst.copy_from_view(view, PTy(0), None).is_err());
        }
        let duplicate = PTysView::new(&nodes, &[], &[[7, 0], [7, 1 << 32]], &[3], &[]);
        assert_eq!(duplicate.record_names(RecordSchema(7)), None);
        assert!(dst.copy_from_view(duplicate, PTy(0), None).is_err());
        assert_eq!(dst.len(), 0);
        let overlap = PTysView::new(&nodes, &[], &[[7, 1 << 32], [8, 1 << 32]], &[3], &[]);
        assert!(overlap.validate().is_err());
        assert_eq!(overlap.record_names(RecordSchema(7)), None);
        assert!(dst.copy_from_view(overlap, PTy(0), None).is_err());
        assert_eq!(dst.view().record_schemas_len(), 0);
        assert!(PTysView::new(&[], &[], &[], &[3], &[]).validate().is_err());
    }

    #[test]
    fn failed_defaults_append_hides_the_node_from_live_and_fresh_views() {
        const SCHEMA: RecordSchema = RecordSchema(7);
        const RECORD: PNode = PNode::Record(SCHEMA, List::EMPTY);
        let mut table = success(PortableTys::new_stable(
            heap().alloc(), column(&[RECORD, RECORD, PNode::Bool]), column(&[]),
            column(&[]), column(&[]), column(&[(PTy(0), 1)]),
        ));
        let live = table.view();
        assert_eq!(table.intern_record_with_defaults_shared(SCHEMA, List::EMPTY, 1), Ok(PTy(0)));
        assert_eq!(live.get(PTy(0)), Some(&RECORD));
        assert_eq!(live.record_defaults_tag(PTy(0)), 1);
        assert_eq!(table.intern_record_with_defaults_shared(SCHEMA, List::EMPTY, 2), Err(super::table_full(Full)));
        assert_eq!(live.len_now(), 1);
        assert_eq!(live.get(PTy(1)), None);
        assert_eq!(table.view().len(), 1);
        assert_eq!(table.intern_shared(PNode::Bool), Err(super::table_full(Full)));
        assert_eq!(table.intern_record_with_defaults_shared(SCHEMA, List::EMPTY, 1), Ok(PTy(0)));
        table.clear();
        assert_eq!(table.intern_shared(RECORD), Ok(PTy(0)));
        assert_eq!(table.view().record_defaults_tag(PTy(0)), 0);
    }

    #[test]
    fn failed_append_does_not_publish_a_node_slot() {
        let mut index = super::OwnIndex::new_in(heap().alloc());
        let place = success(super::place_node(None, &mut index, &[], PNode::Bool));
        assert!(place.finish(|| Err(super::table_full(super::Full))).is_err());
        assert!(index.node_index.probe(&[], &PNode::Bool).is_err());
    }

    #[test]
    fn mapped_defaults_are_unique_ordered_nonzero_record_tags() {
        let rec = encode_pnode(PNode::Record(RecordSchema(7), List::EMPTY));
        let nodes = [rec, encode_pnode(PNode::Bool), rec];
        let defaults = [[0, 1], [2, 4]];
        let view = PTysView::new(&nodes, &[], &[], &[], &defaults);
        success(view.validate());
        assert_eq!(view.record_defaults_tag(PTy(0)), 1);
        assert_eq!(view.record_defaults_tag(PTy(1)), 0);
        assert_eq!(view.record_defaults_tag(PTy(2)), 4);
        for bad in [[[0, 1], [0, 4]], [[2, 4], [0, 1]], [[0, 0], [2, 4]], [[0, 1], [1, 4]], [[0, 1], [3, 4]]] {
            let invalid = PTysView::new(&nodes, &[], &[], &[], &bad);
            assert!(invalid.validate().is_err());
            let mut dst = PortableTys::new_in(heap().alloc());
            assert!(dst.copy_from_view(invalid, PTy(0), None).is_err());
            assert_eq!(dst.len(), 0);
        }
    }

    #[test]
    fn mapped_objects_reject_conflicting_principals_and_predicate_overflow() {
        let nodes = [
            encode_pnode(PNode::ExTrait(ItemKey(1), List::EMPTY)),
            encode_pnode(PNode::ExTrait(ItemKey(2), List::EMPTY)),
            encode_pnode(PNode::Dynamic(List { start: 0, len: 2 })),
        ];
        let src = PTysView::flat(&nodes, &[0, 1]);
        assert!(src.validate().is_err());
        let mut dst = PortableTys::new_in(heap().alloc());
        assert!(dst.copy_from_view(src, PTy(2), None).is_err());
        let preds = [0; super::MAX_OBJECT_PREDS + 1];
        let list = List { start: 0, len: success(u32::try_from(preds.len())) };
        let oversized = [nodes[0], encode_pnode(PNode::Dynamic(list))];
        let src = PTysView::flat(&oversized, &preds);
        let limit = super::CheckError::Limit(crate::error::Limit::ObjectPreds);
        assert_eq!(src.validate(), Err(limit));
        let mut children = Vec::<PTy, _>::new_in(heap().alloc());
        assert_eq!(src.children_of(PNode::Dynamic(list), &mut children), Err(limit));
        assert!(children.is_empty());
        assert_eq!(dst.copy_from_view(src, PTy(1), None), Err(limit));
    }

    #[test]
    fn zero_copy_ptys_view_round_trips_and_matches_ptys_hash() {
        let mut t = PortableTys::new_in(heap().alloc());
        let u32_t = success(t.intern(PNode::Uint(UintTy::U32)));
        let i64_t = success(t.intern(PNode::Int(IntTy::I64)));
        let ref_u32 = success(t.intern(PNode::Ref(Mutbl::Mut, u32_t)));
        let list = success(t.intern_list(&[u32_t, i64_t, ref_u32]));
        let adt = success(t.intern(PNode::Adt(ItemKey(0xDEAD_BEEF_CAFE_BABE), list)));
        let schema = RecordSchema(42);
        let f_names = [Name(10), Name(20)];
        success(t.register_record_schema(schema, &f_names));
        let r_list = success(t.intern_list(&[u32_t, i64_t]));
        let rec = success(t.intern(PNode::Record(schema, r_list)));

        let ptys = t.view();
        let alloc = heap().alloc();
        let encoded_nodes = Vec::from_iter_in(ptys.nodes().map(|n| encode_pnode(*n)), alloc);
        let encoded_lists = Vec::from_iter_in(ptys.lists().map(|p| p.0), alloc);
        let encoded_schemas = Vec::from_iter_in(ptys
            .record_schema_rows()
            .map(|&(s, l)| [s.0, u64::from(l.start) | (u64::from(l.len) << 32)]), alloc);
        let encoded_names = Vec::from_iter_in(ptys.record_names_iter().map(|n| n.0), alloc);

        let view = PTysView::new(&encoded_nodes, &encoded_lists, &encoded_schemas, &encoded_names, &[]);
        success(view.validate());
        assert_eq!(view.len(), ptys.len());
        assert_eq!(view.lists_len(), ptys.lists_len());
        assert_eq!(view.get(adt), ptys.get(adt).copied());
        assert_eq!(view.get(rec), ptys.get(rec).copied());
        assert_eq!(view.record_field_index(schema, Name(20)), Some(1));

        // ContentHash must match PTys bit-for-bit.
        let mut h1 = StableHasher::new("ptys.view.test");
        ptys.hash_into(&mut h1);
        let mut h2 = StableHasher::new("ptys.view.test");
        view.hash_into(&mut h2);
        assert_eq!(h1.finish(), h2.finish());
        let mut changed = StableHasher::new("ptys.view.test");
        PTysView::new(&encoded_nodes, &encoded_lists, &encoded_schemas, &[10, 21], &[]).hash_into(&mut changed);
        assert_ne!(h1.finish(), changed.finish());

        // copy_from_view copies cleanly into another PortableTys.
        let mut dst = PortableTys::new_in(heap().alloc());
        let copied = success(dst.copy_from_view(view, adt, None));
        assert_eq!(dst.view().get(copied), Some(&PNode::Adt(ItemKey(0xDEAD_BEEF_CAFE_BABE), list)));
        success(dst.copy_from_view(view, rec, None));
        assert_eq!(dst.view().record_names(schema), Some(&f_names[..]));
        dst.clear();
        assert_eq!(dst.view().record_names(schema), None);
        success(dst.copy_from(ptys, rec, None));
        assert_eq!(dst.view().record_field_index(schema, Name(20)), Some(1));

        // Non-canonical unused word is rejected by decode_pnode / validate.
        let mut bad = encode_pnode(PNode::Bool);
        bad.w[0] = 0;
        assert_eq!(decode_pnode(bad), None);
    }
}
