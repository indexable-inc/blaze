//! Independent of solver markers. A semantic fact can go from unknown to one answer
//! exactly once. Only unresolved inputs need reverse edges to their consumers.

use blaze_own::{Alloc, DropWith, cap::{BitCol, Vec}};

use crate::guarded::{Guard, guard};
use crate::ids::{ix, ix8, row};
use crate::{ConstKind, Flags, List, Mutability, Node, TyId, TyKind, Tys};

pub(crate) fn primitive(kind: u8, a: u32) -> bool {
    use crate::kind::ty;
    matches!(kind, ty::BOOL | ty::CHAR | ty::INT | ty::UINT | ty::FLOAT | ty::STR
        | ty::NEVER | ty::SUB_BYTE_INT | ty::SMALL_FLOAT)
        || (kind == ty::TUPLE && a == List::EMPTY.node().bits())
}

pub(crate) const PLANES: usize = 11;
const HAS_PARAMS: usize = 0;
const HAS_INFER: usize = 1;
const IS_PRIMITIVE: usize = 2;

/// Semantic properties in snapshot order. Each owns adjacent yes and no planes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prop(u8);

impl Prop {
    pub const IS_COPY: Self = Self(0);
    pub const IS_SIZED: Self = Self(1);
    pub const IS_UNINHABITED: Self = Self(2);
    pub const NEEDS_DROP: Self = Self(3);
    pub const ALL: [Self; 4] = [Self::IS_COPY, Self::IS_SIZED, Self::IS_UNINHABITED, Self::NEEDS_DROP];

    pub const fn plane(self) -> usize {
        3 + ix8(self.0) * 2
    }
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropState {
    Unknown,
    True,
    False,
}

use PropState::{False, True, Unknown};

impl PropState {
    pub const fn from_bits(yes: bool, no: bool) -> Option<Self> {
        match (yes, no) {
            (false, false) => Some(Unknown),
            (true, false) => Some(True),
            (false, true) => Some(False),
            (true, true) => None,
        }
    }

    /// Three-valued conjunction (decisive false) or disjunction (decisive true).
    fn fold(self, other: Self, decisive: Self) -> Self {
        if self == decisive || other == decisive {
            decisive
        } else if self == Unknown {
            Unknown
        } else {
            other
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PropConflict {
    pub ty: TyId,
    pub prop: Prop,
    pub existing: PropState,
    pub incoming: PropState,
}

pub(crate) type Facts = [PropState; 4];
const SCALAR: Facts = [True, True, False, False];
const UNKNOWN: Facts = [Unknown; 4];

// Aggregate once per argument list, so interning a tuple costs the same at any arity.
// In a union *every* variant must be impossible to make the union uninhabited.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Summary {
    product: Facts,
    union_empty: PropState,
}

impl Summary {
    // Five ternary answers fit in the otherwise unused kind byte of a list.
    pub(crate) fn encode(self) -> u8 {
        let mut code = 0;
        for state in [self.union_empty, self.product[3], self.product[2], self.product[1], self.product[0]] {
            code = code * 3 + match state { Unknown => 0, True => 1, False => 2 };
        }
        code
    }

    pub(crate) fn decode(mut code: u8) -> Self {
        let mut summary = Self::EMPTY;
        for state in &mut summary.product {
            *state = [Unknown, True, False][ix8(code % 3)];
            code /= 3;
        }
        summary.union_empty = [Unknown, True, False][ix8(code % 3)];
        summary
    }

    pub(crate) const EMPTY: Self = Self { product: SCALAR, union_empty: True };

    pub(crate) fn add(&mut self, field: Facts) {
        for p in Prop::ALL {
            let decisive = if p == Prop::IS_COPY || p == Prop::IS_SIZED { False } else { True };
            self.product[ix8(p.0)] = self.product[ix8(p.0)].fold(field[ix8(p.0)], decisive);
        }
        self.union_empty = self.union_empty.fold(field[2], False);
    }
}

struct Planes {
    bits: [BitCol; PLANES],
}

impl<'a> DropWith<Alloc<'a>> for Planes {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        // Arm in reverse snapshot order so teardown follows snapshot order.
        let [params, infer, primitive, copy, noncopy, sized, unsized_ty,
            empty, inhabited, needs_drop, no_drop] = self.bits;
        let _no_drop = guard(no_drop, alloc);
        let _needs_drop = guard(needs_drop, alloc);
        let _inhabited = guard(inhabited, alloc);
        let _empty = guard(empty, alloc);
        let _unsized_ty = guard(unsized_ty, alloc);
        let _sized = guard(sized, alloc);
        let _noncopy = guard(noncopy, alloc);
        let _copy = guard(copy, alloc);
        let _primitive = guard(primitive, alloc);
        let _infer = guard(infer, alloc);
        let _params = guard(params, alloc);
    }
}

const END: u32 = u32::MAX;
type Pending = [u32; 4];
type ListUndo = (List, Summary, Pending);

struct Propagation {
    changes: Vec<(TyId, usize)>,
    summaries: Vec<ListUndo>,
    queue: Vec<(Node, Facts)>,
}

impl DropWith<Alloc<'_>> for Propagation {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let _changes = guard(self.changes, alloc);
        let _summaries = guard(self.summaries, alloc);
        let _queue = guard(self.queue, alloc);
    }
}

pub(crate) struct TyProperties<'a> {
    planes: Guard<'a, Planes>,
    pub(crate) summaries: Vec<Summary>,
    pending: Vec<Pending>,
    type_heads: Vec<u32>,
    list_heads: Vec<u32>,
    edges: Vec<(Node, u32)>,
}

impl Drop for TyProperties<'_> {
    fn drop(&mut self) {
        let alloc = self.planes.1;
        let _edges = crate::GuardedVec::take_from(&mut self.edges, alloc);
        let _list_heads = crate::GuardedVec::take_from(&mut self.list_heads, alloc);
        let _type_heads = crate::GuardedVec::take_from(&mut self.type_heads, alloc);
        let _pending = crate::GuardedVec::take_from(&mut self.pending, alloc);
        let _summaries = crate::GuardedVec::take_from(&mut self.summaries, alloc);
    }
}

impl<'a> TyProperties<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        let mut props = Self {
            planes: guard(Planes { bits: core::array::from_fn(|_| BitCol::new()) }, alloc),
            summaries: Vec::new(),
            pending: Vec::new(),
            list_heads: Vec::new(),
            type_heads: Vec::new(),
            edges: Vec::new(),
        };
        with alloc = alloc {
            props.summaries.push(Summary::EMPTY);
            props.pending.push([0; 4]);
            props.list_heads.push(END);
        }
        props
    }

    pub(crate) fn bytes(&self) -> usize {
        let mut bytes = self.summaries.capacity() * core::mem::size_of::<Summary>()
            + self.pending.capacity() * core::mem::size_of::<Pending>()
            + (self.type_heads.capacity() + self.list_heads.capacity()) * 4
            + self.edges.capacity() * 8;
        for plane in &self.planes.0.bits {
            bytes += plane.capacity() / 8;
        }
        bytes
    }

    fn depend(&mut self, child: Node, parent: Node) -> bool {
        let heads = if child.as_list().is_some() { &mut self.list_heads } else { &mut self.type_heads };
        let head = &mut heads[ix(child.index())];
        if *head != END && self.edges[ix(*head)].0 == parent {
            return false;
        }
        let Some(id) = row(self.edges.len()) else { panic!("blaze-ty: property edge overflow") };
        with alloc = self.planes.1 { self.edges.push((parent, *head)); }
        *head = id;
        true
    }
}

/// Borrowed immutable planes. Boolean queries report only proven positives.
/// Use `prop_state` to distinguish a negative from an unresolved fact.
#[derive(Clone, Copy)]
pub struct TyPropsView<'a> {
    bits: &'a [BitCol; PLANES],
}

impl TyPropsView<'_> {
    pub(crate) fn words(&self, plane: usize) -> &[u64] {
        self.bits[plane].words()
    }

    pub(crate) fn bit(&self, plane: usize, ty: TyId) -> bool {
        let Some(bit) = self.bits[plane].get(ix(ty.index())) else { panic!("blaze-ty: invalid property row") };
        bit
    }

    pub fn prop_state(&self, ty: TyId, prop: Prop) -> PropState {
        let p = prop.plane();
        let Some(state) = PropState::from_bits(self.bit(p, ty), self.bit(p + 1, ty)) else {
            panic!("blaze-ty: conflicting property bits")
        };
        state
    }

    pub(crate) fn facts(&self, ty: TyId) -> Facts {
        let mut facts = UNKNOWN;
        for p in Prop::ALL {
            facts[ix8(p.0)] = self.prop_state(ty, p);
        }
        facts
    }

    pub fn has_params(&self, ty: TyId) -> bool { self.bit(HAS_PARAMS, ty) }
    pub fn has_infer(&self, ty: TyId) -> bool { self.bit(HAS_INFER, ty) }
    pub fn is_primitive(&self, ty: TyId) -> bool { self.bit(IS_PRIMITIVE, ty) }
    pub fn is_copy(&self, ty: TyId) -> bool { self.bit(Prop::IS_COPY.plane(), ty) }
    pub fn is_sized(&self, ty: TyId) -> bool { self.bit(Prop::IS_SIZED.plane(), ty) }
    pub fn is_uninhabited(&self, ty: TyId) -> bool { self.bit(Prop::IS_UNINHABITED.plane(), ty) }
    pub fn needs_drop(&self, ty: TyId) -> bool { self.bit(Prop::NEEDS_DROP.plane(), ty) }
}

/// The only child whose facts can refine this row (a list for variable arity).
pub(crate) fn derive(
    kind: TyKind,
    summary_of: impl FnOnce(List) -> Summary,
    facts_of: impl FnOnce(TyId) -> Facts,
    const_of: impl FnOnce(crate::Const) -> ConstKind,
) -> (Facts, Option<Node>) {
    use TyKind::{
        Adt, Alias, Array, Bool, Bound, Canonical, Char, Closure, Coroutine, CoroutineClosure, CoroutineWitness,
        Dynamic, Error, Float, FloatVar, FnDef, FnPtr, Foreign, Int, IntVar, Never, NotAType, OutRef, Param,
        Pat, Placeholder, RawPtr, Record, Ref, Slice, SmallFloat, Str, SubByteInt, Tuple, TyVar, Uint, Union,
    };
    match kind {
        Bool | Char | Int(_) | Uint(_) | Float(_) | SubByteInt(_) | SmallFloat(_) => (SCALAR, None),
        Str => ([False, False, False, False], None),
        Never => ([True, True, True, False], None),
        RawPtr(..) | FnDef(..) | FnPtr(..) => (SCALAR, None),
        // Match exhaustiveness peels readable references. An output slot
        // can still be uninitialized, so it needs no value of its pointee.
        Ref(_, pointee, mutability) => {
            let copy = match mutability { Mutability::Not => True, Mutability::Mut => False };
            ([copy, True, facts_of(pointee)[2], False], Some(pointee.node()))
        }
        OutRef(..) => ([False, True, False, False], None),
        Tuple(list) | Record(_, list) | Union(list) => {
            let summary = summary_of(list);
            let mut facts = summary.product;
            if matches!(kind, Union(_)) {
                facts[2] = summary.union_empty;
            }
            (facts, Some(list.node()))
        }
        Array(elem, len) => {
            let [copy, _, empty, drop] = facts_of(elem);
            let facts = match const_of(len) {
                ConstKind::Value(_, 0) => [copy, True, False, False],
                ConstKind::Value(..) => [copy, True, empty, drop],
                ConstKind::Param(_) | ConstKind::Var(_) | ConstKind::Bound(..)
                | ConstKind::Placeholder(..) | ConstKind::Unevaluated(..)
                | ConstKind::Error | ConstKind::Canonical(_) => [
                    copy, True, if empty == False { False } else { Unknown },
                    if drop == False { False } else { Unknown },
                ],
            };
            (facts, Some(elem.node()))
        }
        Slice(elem) => ([False, False, False, facts_of(elem)[3]], Some(elem.node())),
        Pat(base, _) => {
            let [copy, sized, empty, drop] = facts_of(base);
            ([copy, sized, if empty == True { True } else { Unknown }, drop], Some(base.node()))
        }
        Dynamic(..) | Foreign(_) => ([False, False, Unknown, Unknown], None),
        IntVar(_) | FloatVar(_) => (SCALAR, None),
        // Generic arguments describe substitutions, not the fields or destructor.
        Adt(..) | Closure(..) | CoroutineClosure(..) | Coroutine(..) | CoroutineWitness(..)
        | Alias { .. } | Param(_) | Bound(..) | Canonical(_) | Placeholder(..) | TyVar(_)
        | Error | NotAType => (UNKNOWN, None),
    }
}

impl Tys<'_> {
    pub fn props(&self) -> TyPropsView<'_> {
        TyPropsView { bits: &self.props.planes.0.bits }
    }

    pub fn prop_state(&self, ty: TyId, prop: Prop) -> PropState { self.props().prop_state(ty, prop) }
    pub fn has_params(&self, ty: TyId) -> bool { self.props().has_params(ty) }
    pub fn has_infer(&self, ty: TyId) -> bool { self.props().has_infer(ty) }
    pub fn is_primitive(&self, ty: TyId) -> bool { self.props().is_primitive(ty) }
    pub fn is_copy(&self, ty: TyId) -> bool { self.props().is_copy(ty) }
    pub fn is_sized(&self, ty: TyId) -> bool { self.props().is_sized(ty) }
    pub fn is_uninhabited(&self, ty: TyId) -> bool { self.props().is_uninhabited(ty) }
    pub fn needs_drop(&self, ty: TyId) -> bool { self.props().needs_drop(ty) }

    pub(crate) fn init_list_props(&mut self, list: List) {
        debug_assert_eq!(ix(list.index()), self.props.summaries.len());
        let mut summary = Summary::EMPTY;
        let mut pending = [0; 4];
        for i in 0..self.list_len(list) {
            let child = self.list(list)[ix(i)].ty();
            let facts = match child {
                Some(ty) => self.props().facts(ty),
                None => UNKNOWN,
            };
            summary.add(facts);
            // Repeated fields share one edge and thus one future notification.
            // Non-type arguments stay unknown permanently.
            if facts.contains(&Unknown) && child.map_or(true, |ty| self.props.depend(ty.node(), list.node())) {
                for j in 0..4 {
                    pending[j] += u32::from(facts[j] == Unknown);
                }
            }
        }
        with alloc = self.allocator() {
            self.props.pending.push(pending);
            self.props.summaries.push(summary);
            self.props.list_heads.push(END);
        }
    }

    fn derive_props(&self, ty: TyId) -> (Facts, Option<Node>) {
        derive(
            self.ty_kind(ty),
            |list| self.props.summaries[ix(list.index())],
            |t| self.props().facts(t),
            |c| self.const_kind(c),
        )
    }

    pub(crate) fn init_props(&mut self, ty: TyId) {
        let flags = self.flags(ty);
        let (facts, child) = self.derive_props(ty);
        let (kind, a, _) = self.raw(ty.node());
        if facts.contains(&Unknown) {
            if let Some(node) = child {
                self.props.depend(node, ty.node());
            }
        }
        let alloc = self.allocator();
        with alloc = alloc { self.props.type_heads.push(END); }
        let bits = &mut self.props.planes.0.bits;
        debug_assert_eq!(bits[0].len(), ix(ty.index()));
        with alloc = alloc {
            bits[HAS_PARAMS].push(flags.has(Flags::PARAM));
            bits[HAS_INFER].push(flags.has(Flags::INFER));
            bits[IS_PRIMITIVE].push(primitive(kind, a));
            for p in Prop::ALL {
                bits[p.plane()].push(facts[ix8(p.0)] == True);
                bits[p.plane() + 1].push(facts[ix8(p.0)] == False);
            }
        }
    }

    /// Returns whether the fact was new. A conflicting downstream answer rolls
    /// back the entire update, including the cached list summaries.
    pub fn set_prop(&mut self, ty: TyId, prop: Prop, value: bool) -> Result<bool, PropConflict> {
        let mut facts = UNKNOWN;
        facts[ix8(prop.0)] = if value { True } else { False };
        self.publish(ty, facts)
    }

    /// Install facts for one concrete ADT instantiation. Unknown entries are
    /// omitted. The argument order is copy, sized, uninhabited, needs-drop.
    pub fn update_adt_props(
        &mut self, ty: TyId, copy: PropState, sized: PropState, uninhabited: PropState, needs_drop: PropState,
    ) -> Result<bool, PropConflict> {
        assert!(matches!(self.ty_kind(ty), TyKind::Adt(..)), "expected ADT property row");
        self.publish(ty, [copy, sized, uninhabited, needs_drop])
    }

    pub(crate) fn merge_props(&mut self, ty: TyId, src: &Tys<'_>, old: TyId) -> Result<(), PropConflict> {
        let facts = src.props().facts(old);
        if facts != UNKNOWN && facts != self.props().facts(ty) {
            self.publish(ty, facts)?;
        }
        Ok(())
    }

    fn publish(&mut self, ty: TyId, facts: Facts) -> Result<bool, PropConflict> {
        let mut work = guard(Propagation {
            changes: Vec::new(),
            summaries: Vec::new(),
            queue: Vec::new(),
        }, self.allocator());
        let result = self.propagate_dependents(ty, facts, &mut work.0);
        if result.is_err() {
            while let Some((t, plane)) = work.0.changes.pop() {
                self.props.planes.0.bits[plane].set(ix(t.index()), false);
            }
            while let Some((list, old, pending)) = work.0.summaries.pop() {
                self.props.summaries[ix(list.index())] = old;
                self.props.pending[ix(list.index())] = pending;
            }
        }
        result
    }

    // Work only follows changed answers. Nodes have at most four transitions
    // over their lifetime, even in a diamond. No recursive descent.
    fn propagate_dependents(
        &mut self, ty: TyId, facts: Facts,
        work: &mut Propagation,
    ) -> Result<bool, PropConflict> {
        let Propagation { changes, summaries, queue } = work;
        let alloc = self.allocator();
        let mut next = Some((ty.node(), facts));
        let mut cursor = 0;
        while let Some((node, delta)) = next {
            let mut added = UNKNOWN;
            let mut edge = if let Some(list) = node.as_list() {
                let i = ix(list.index());
                let old = self.props.summaries[i];
                let pending = &mut self.props.pending[i];
                with alloc = alloc { summaries.push((list, old, *pending)); }
                let mut new = old;
                // A decisive child settles the aggregate immediately. Otherwise
                // the last unknown settles it, without rereading the other fields.
                for j in 0..4 {
                    let answer = delta[j];
                    if answer == Unknown { continue; }
                    pending[j] -= 1;
                    let decisive = if j < 2 { False } else { True };
                    if new.product[j] == Unknown && (answer == decisive || pending[j] == 0) {
                        new.product[j] = answer;
                    }
                    if j == 2 && new.union_empty == Unknown && (answer == False || pending[j] == 0) {
                        new.union_empty = answer;
                    }
                }
                if old == new {
                    END
                } else {
                    self.props.summaries[i] = new;
                    self.props.list_heads[i]
                }
            } else {
                let t = node.ty();
                let i = ix(t.index());
                let incoming = if t == ty { facts } else { self.derive_props(t).0 };
                let before = changes.len();
                for prop in Prop::ALL {
                    let incoming = incoming[ix8(prop.0)];
                    if incoming == Unknown {
                        continue;
                    }
                    let existing = self.prop_state(t, prop);
                    if existing == incoming {
                        continue;
                    }
                    if existing != Unknown {
                        return Err(PropConflict { ty: t, prop, existing, incoming });
                    }
                    let plane = prop.plane() + usize::from(incoming == False);
                    with alloc = alloc { changes.push((t, plane)); }
                    added[ix8(prop.0)] = incoming;
                    self.props.planes.0.bits[plane].set(i, true);
                }
                if before == changes.len() { END } else { self.props.type_heads[i] }
            };
            while edge != END {
                let (parent, rest) = self.props.edges[ix(edge)];
                with alloc = alloc { queue.push((parent, added)); }
                edge = rest;
            }
            next = queue.get(cursor).copied();
            cursor += 1;
        }
        Ok(!changes.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::{False, Flags, List, Mutability, Prop, True, Tys, UNKNOWN, Unknown, ix};
    use crate::{Region, Ty};
    use blaze_id::{ContentId, ItemKey};

    #[test]
    fn structural_planes_follow_flags_and_aggregate_semantics() {
        let mut t = Tys::new_in(blaze_own::testing::heap().alloc());
        for i in 0..Ty::PRESET {
            let ty = Ty(i);
            assert_eq!(t.is_primitive(ty), ty != Ty::ERROR);
            assert_eq!(t.is_copy(ty), ty != Ty::ERROR && ty != Ty::STR);
            assert_eq!(t.is_sized(ty), ty != Ty::ERROR && ty != Ty::STR);
            assert_eq!(t.is_uninhabited(ty), ty == Ty::NEVER);
        }
        let p = t.param(0);
        assert_eq!(p.index(), Ty::PRESET);
        let pred = t.pred_well_formed(p.arg());
        let row = pred.node().ty();
        assert!(t.has_params(row) && !t.is_primitive(row));
        assert_eq!(t.props().facts(row), UNKNOWN);
        let v = t.ty_var(0);
        assert_eq!(v.index(), pred.index() + 1);
        assert!(t.has_infer(v) && !t.has_params(v));
        let tuple = t.tuple_of(&[Ty::NEVER, p, v]);
        let mut a = t.array_n(tuple, 0);
        assert!(!t.is_uninhabited(a));
        a = t.array_n(tuple, 2);
        assert!(t.is_uninhabited(a));
        let shared = t.reference(Region::ERASED, a, Mutability::Not);
        let unique = t.reference(Region::ERASED, a, Mutability::Mut);
        assert!(t.is_copy(shared) && !t.is_copy(unique));
        assert!(t.has_infer(shared) && t.has_params(shared));
        for i in 0..130 {
            let p = t.param(i);
            let ty = t.tuple_of(&[p, v, shared]);
            assert_eq!(t.props().has_params(ty), t.flags(ty).has(Flags::PARAM));
            assert_eq!(t.props().has_infer(ty), t.flags(ty).has(Flags::INFER));
        }
    }

    #[test]
    fn readable_refs_follow_late_inhabitation_only() {
        let mut t = Tys::new_in(blaze_own::testing::heap().alloc());
        let def = t.def(ItemKey(ContentId([8; 32])));
        let x = t.adt(def, List::EMPTY);
        let shared = t.reference(Region::ERASED, x, Mutability::Not);
        let unique = t.reference(Region::ERASED, x, Mutability::Mut);
        let out = t.out_ref(Region::ERASED, x);
        let ptr = t.ptr(x, Mutability::Not);
        let pair = t.tuple_of(&[shared, unique]);
        assert_eq!(t.prop_state(pair, Prop::IS_UNINHABITED), Unknown);
        assert_eq!(t.update_adt_props(x, False, True, True, True), Ok(true));
        assert_eq!(t.props().facts(shared), [True, True, True, False]);
        assert_eq!(t.props().facts(unique), [False, True, True, False]);
        assert!(t.is_uninhabited(pair));
        assert_eq!(t.prop_state(out, Prop::IS_UNINHABITED), False);
        assert_eq!(t.prop_state(ptr, Prop::IS_UNINHABITED), False);
    }

    #[test]
    fn late_adt_answers_converge_and_conflicts_are_atomic() {
        let mut t = Tys::new_in(blaze_own::testing::heap().alloc());
        let def = t.def(ItemKey(ContentId([7; 32])));
        let x = t.adt(def, List::EMPTY);
        let pair = t.tuple_of(&[x, x]);
        let array = t.array_n(pair, 3);
        let slice = t.slice(array);
        assert_eq!(t.prop_state(array, Prop::IS_COPY), Unknown);
        assert_eq!(t.set_prop(array, Prop::IS_COPY, false), Ok(true));
        let Err(err) = t.update_adt_props(x, True, True, False, False) else { panic!("missing conflict") };
        assert_eq!(err.ty, array);
        assert_eq!(t.prop_state(pair, Prop::IS_COPY), Unknown);
        assert_eq!(t.prop_state(x, Prop::IS_SIZED), Unknown);
        assert_eq!(t.update_adt_props(x, False, True, False, True), Ok(true));
        assert_eq!(t.update_adt_props(x, False, True, False, True), Ok(false));
        assert!(t.is_sized(array) && t.needs_drop(array) && t.needs_drop(slice));
        assert_eq!(t.prop_state(pair, Prop::IS_COPY), False);
        assert!(t.set_prop(x, Prop::NEEDS_DROP, false).is_err());
        assert!(t.needs_drop(x));
    }

    #[test]
    fn wide_list_tracks_distinct_unresolved_children_and_undo() {
        let mut t = Tys::new_in(blaze_own::testing::heap().alloc());
        let mut fields = [Ty::BOOL; 256];
        for i in 0..128u32 {
            fields[ix(i)] = t.param(i);
            fields[ix(i) + 128] = fields[ix(i)];
        }
        let list = t.mk_ty_list(&fields);
        let tuple = t.tuple_of(&fields);
        let row = ix(list.index());
        assert_eq!(t.props.pending[row], [128; 4]);
        assert_eq!(t.set_prop(tuple, Prop::IS_COPY, true), Ok(true));
        for i in 0..127u32 {
            assert_eq!(t.set_prop(fields[ix(i)], Prop::IS_COPY, true), Ok(true));
            assert_eq!(t.props.pending[row][0], 127 - i);
            assert_eq!(t.props.summaries[row].product[0], Unknown);
        }
        assert!(t.set_prop(fields[127], Prop::IS_COPY, false).is_err());
        assert_eq!(t.props.pending[row][0], 1);
        assert_eq!(t.set_prop(fields[127], Prop::IS_COPY, true), Ok(true));
        assert_eq!(t.props.summaries[row].product[0], True);
    }

    #[test]
    fn late_facts_match_eager_products_in_both_orders() {
        for mask in 0u8..16 {
            for reverse in [false, true] {
                let mut t = Tys::new_in(blaze_own::testing::heap().alloc());
                let x = t.param(0);
                let y = t.param(1);
                let product = t.tuple_of(&[x, y, x]);
                let variants = t.mk_ty_list(&[x, y]);
                let union = t.union(variants);
                let order = if reverse { [y, x] } else { [x, y] };
                for ty in order {
                    let bits = if ty == x { mask } else { mask >> 2 };
                    assert_eq!(t.set_prop(ty, Prop::IS_COPY, bits & 1 != 0), Ok(true));
                    assert_eq!(t.set_prop(ty, Prop::IS_UNINHABITED, bits & 2 != 0), Ok(true));
                }
                assert_eq!(t.is_copy(product), mask & 5 == 5);
                assert_eq!(t.is_uninhabited(product), mask & 10 != 0);
                assert_eq!(t.is_uninhabited(union), mask & 10 == 10);
                let late = t.tuple_of(&[y, x]);
                assert_eq!(t.props().facts(product), t.props().facts(late));
            }
        }
    }
}
