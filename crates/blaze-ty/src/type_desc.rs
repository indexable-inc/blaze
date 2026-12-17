//! Ergonomic Compile-Time Type Descriptions (`blaze-ty::type_desc`).
//!
//! Replaces positional `Arg(0)` / numeric `FieldOf(&FieldOf(&Arg(0), t), c)` indirection in
//! `type_of!` (`docs/plan/design/type-of.md`) with direct opaque compiler-interned type
//! handles (`TypeDescNode::Of(Ty)` / `TypeDesc::of::<T>()`), named field projections
//! (`FieldByName`), and first-class construction of records, unions, and pattern types.
//!
//! Evaluation is strictly iterative (zero recursion) and bounded by [`MAX_DESC_NODES`], with
//! structured [`TypeDescError`] diagnostics naming the exact failing field or node.

use core::fmt;

use blaze_own::{Alloc, cap::Vec};

use crate::guarded::GuardedVec;

use crate::cx::TyCx;
use crate::ids::{Arg, Mutability, Region, Ty};
use crate::tys::TyKind;
use crate::pat_ty::{ConstPatMember, ConstSetPatTy, IntInterval, IntPatTy, PatTyError};
use crate::record_ty::{RecordError, RecordTy};
use crate::union_ty::{UnionError, UnionTy};

/// Hard node-visit bound matching `VALTREE_MAX_NODES` so malformed/cyclic descriptions terminate.
pub const MAX_DESC_NODES: usize = 4096;

/// Index into a [`TypeDescArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DescId(pub u32);

impl DescId {
    fn index<'s>(self) -> Result<usize, TypeDescError<'s>> {
        match usize::try_from(self.0) {
            Ok(index) => Ok(index),
            Err(_) => Err(TypeDescError::InvalidNode(self)),
        }
    }

    fn resolved<'s>(self, results: &[Option<Ty>]) -> Result<Ty, TypeDescError<'s>> {
        results.get(self.index()?).copied().flatten().ok_or(TypeDescError::InvalidNode(self))
    }

    fn range<'s>(self, start: u32, len: u32) -> Result<core::ops::Range<usize>, TypeDescError<'s>> {
        let (Ok(start), Ok(len)) = (usize::try_from(start), usize::try_from(len)) else {
            return Err(TypeDescError::InvalidNode(self));
        };
        let end = start.checked_add(len).ok_or(TypeDescError::InvalidNode(self))?;
        Ok(start..end)
    }
}

/// One named field inside a [`TypeDescNode::Record`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldDesc<'s> {
    pub name: &'s str,
    pub ty: DescId,
}

/// One reflected field yielded by [`TypeDescArena::eval_fields_of`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReflectedFieldMeta<'s> {
    /// Declared identifier of the field (`"0"`, `"1"`, ... for tuples / tuple structs).
    pub name: &'s str,
    /// Zero-based declaration index of the field.
    pub index: u32,
    /// Resolved interned type of the field.
    pub ty: Ty,
}

/// Layout and hot-reload semantic flags resolved for one reflected field of a `#[blaze::hot_state]`
/// struct (consumed by [`TypeDescArena::eval_hot_fields`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct HotFieldLayout {
    pub offset: u32,
    pub size: u32,
    pub align: u32,
    pub is_pod: bool,
    pub has_default: bool,
    pub needs_drop: bool,
    pub is_immovable: bool,
}

/// Complete reflected field metadata emitted by [`TypeDescArena::eval_hot_fields`], pairing
/// [`ReflectedFieldMeta`] with deterministic layout and hot-reload flags.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HotReflectedField<'s> {
    pub name: &'s str,
    pub index: u32,
    pub ty: Ty,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
    pub is_pod: bool,
    pub has_default: bool,
    pub needs_drop: bool,
    pub is_immovable: bool,
}

const TUPLE_FIELD_NAMES: [&str; 32] = [
    "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15", "16", "17", "18", "19",
    "20", "21", "22", "23", "24", "25", "26", "27", "28", "29", "30", "31",
];

fn tuple_field_name(index: u32) -> Option<&'static str> {
    usize::try_from(index).ok().and_then(|i| TUPLE_FIELD_NAMES.get(i).copied())
}

/// One node in an arena-allocated compile-time type description graph.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeDescNode<'s> {
    /// Direct opaque type handle (`TypeDesc::of::<T>()`): eliminates positional `Arg(0)` tuples!
    Of(Ty),
    /// Named field lookup on a struct or record (`FieldByName(&desc, "age")`), replacing brittle
    /// declaration-order indices.
    FieldByName { base: DescId, name: &'s str },
    /// Positional field lookup on a tuple, tuple struct, or canonical record (`FieldByIndex(&desc, 0)`).
    FieldByIndex { base: DescId, index: u32 },
    /// Reference `&'r T` or `&'r uniq T`.
    Ref { mutbl: Mutability, inner: DescId },
    /// Slice `[T]` (valid directly under `Ref`).
    Slice(DescId),
    /// Tuple `(T0, T1, ...)`.
    Tuple { start: u32, len: u32 },
    /// Structural record `{ name: T, ... }` (arbitrary arity, canonicalized by field name).
    Record { start: u32, len: u32 },
    /// Structural union `A | B | ...` (arbitrary arity, canonicalized and deduplicated).
    Union { start: u32, len: u32 },
    /// Integer pattern type `base is LO..=HI`.
    IntPat { base: DescId, bit_width: u8, signed: bool, lo: i128, hi: i128 },
    /// Finite const value-set pattern type `base is in CONST_SLICE`.
    ConstSetPat { base: DescId, structural_eq: bool, start: u32, len: u32 },
}

/// Resolved output of evaluating a [`TypeDescArena`] root node.
#[derive(Debug)]
pub enum EvaluatedDesc<'a, 's> {
    /// Plain interned type (including tuples, refs, slices, and `ty::PAT`).
    Ty(Ty),
    /// Canonical structural record type (sorted by field name, arbitrary arity).
    Record(RecordTy<'a, 's>),
    /// Canonical structural union type (sorted, deduplicated, arbitrary arity).
    Union(UnionTy<'a>),
    /// Canonical integer pattern type (also interned into `cx.tys` as `ty::PAT`).
    IntPat { ty: Ty, pat: IntPatTy<'a> },
    /// Canonical finite const value-set pattern type (also interned into `cx.tys` as `ty::PAT`).
    ConstSetPat { ty: Ty, pat: ConstSetPatTy<'a, 's> },
}

/// Typed diagnostic returned when a [`TypeDescArena`] description is invalid.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeDescError<'s> {
    /// Referenced [`DescId`] does not exist in the arena.
    InvalidNode(DescId),
    /// Evaluation exceeded [`MAX_DESC_NODES`] (cycle or oversized tree).
    NodeLimitExceeded,
    /// `FieldByName` target did not resolve to a struct or record containing `name`.
    FieldNotFound { field: &'s str },
    /// `FieldByIndex` target did not have a field at `index`.
    FieldIndexOutOfBounds { index: u32 },
    /// A known unsized type appeared in a position requiring a sized value.
    BareUnsized(DescId),
    /// Record construction failed (duplicate/invalid field name).
    Record(RecordError<'s>),
    /// Union construction failed (overlapping generic params).
    Union(UnionError),
    /// Pattern-type construction failed (inverted or out-of-domain bounds).
    Pat(PatTyError),
}

impl TypeDescError<'_> {
    fn node_limit(_: core::num::TryFromIntError) -> Self {
        Self::NodeLimitExceeded
    }
}

impl fmt::Display for TypeDescError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TypeDescError::InvalidNode(id) => write!(f, "invalid TypeDesc node id {}", id.0),
            TypeDescError::NodeLimitExceeded => write!(f, "TypeDesc evaluation exceeded node limit"),
            TypeDescError::FieldNotFound { field } => {
                write!(f, "TypeDesc `FieldByName`: field '{field}' not found on base type")
            }
            TypeDescError::FieldIndexOutOfBounds { index } => {
                write!(f, "TypeDesc `FieldByIndex`: field index {index} out of bounds on base type")
            }
            TypeDescError::BareUnsized(id) => {
                write!(f, "unsized type at TypeDesc node {} must appear under `&` or `&uniq`", id.0)
            }
            TypeDescError::Record(e) => write!(f, "TypeDesc record error: {e}"),
            TypeDescError::Union(e) => write!(f, "TypeDesc union error: {e:?}"),
            TypeDescError::Pat(e) => write!(f, "TypeDesc pattern-type error: {e}"),
        }
    }
}

/// Arena storing a compile-time `TypeDesc` tree cleanly without heap-allocated recursive enums.
#[derive(Debug)]
pub struct TypeDescArena<'a, 's> {
    alloc: Alloc<'a>,
    nodes: Vec<TypeDescNode<'s>>,
    children: Vec<DescId>,
    fields: Vec<FieldDesc<'s>>,
    const_members: Vec<ConstPatMember<'s>>,
}

impl Drop for TypeDescArena<'_, '_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _const_members = crate::GuardedVec::take_from(&mut self.const_members, alloc);
        let _fields = crate::GuardedVec::take_from(&mut self.fields, alloc);
        let _children = crate::GuardedVec::take_from(&mut self.children, alloc);
        let _nodes = crate::GuardedVec::take_from(&mut self.nodes, alloc);
    }
}

// Post-order evaluation can reuse each child buffer once the parent is interned.
// Keep a single owner across fallible steps and user-supplied field lookups.
struct EvalScratch<'a, 's> {
    alloc: Alloc<'a>,
    results: Vec<Option<Ty>>,
    stack: Vec<(DescId, bool)>,
    args: Vec<Arg>,
    pairs: Vec<(&'s str, Ty)>,
    members: Vec<Ty>,
}

impl Drop for EvalScratch<'_, '_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _members = crate::GuardedVec::take_from(&mut self.members, alloc);
        let _pairs = crate::GuardedVec::take_from(&mut self.pairs, alloc);
        let _args = crate::GuardedVec::take_from(&mut self.args, alloc);
        let _stack = crate::GuardedVec::take_from(&mut self.stack, alloc);
        let _results = crate::GuardedVec::take_from(&mut self.results, alloc);
    }
}

impl<'a, 's> TypeDescArena<'a, 's> {
    /// Creates an empty [`TypeDescArena`] backed by `alloc`.
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            nodes: Vec::new(),
            children: Vec::new(),
            fields: Vec::new(),
            const_members: Vec::new(),
        }
    }

    fn push_node(&mut self, node: TypeDescNode<'s>) -> DescId {
        // Reserve the sentinel for unrepresentable arena indices. It must never alias a node.
        let Ok(id) = u32::try_from(self.nodes.len()) else { return DescId(u32::MAX) };
        if id == u32::MAX {
            return DescId(u32::MAX);
        }
        with alloc = self.alloc { self.nodes.push(node); }
        DescId(id)
    }

    /// Direct opaque type handle (`TypeDesc::of::<T>()`): no `Arg(i)` index needed.
    pub fn of_ty(&mut self, ty: Ty) -> DescId {
        self.push_node(TypeDescNode::Of(ty))
    }

    /// Named field lookup on a struct or record (`FieldByName(base, "age")`).
    pub fn field_by_name(&mut self, base: DescId, name: &'s str) -> DescId {
        self.push_node(TypeDescNode::FieldByName { base, name })
    }

    /// Positional field lookup on a tuple, tuple struct, or canonical record (`FieldByIndex(base, 0)`).
    pub fn field_by_index(&mut self, base: DescId, index: u32) -> DescId {
        self.push_node(TypeDescNode::FieldByIndex { base, index })
    }

    /// Reference `&T` or `&uniq T`.
    pub fn reference(&mut self, mutbl: Mutability, inner: DescId) -> DescId {
        self.push_node(TypeDescNode::Ref { mutbl, inner })
    }

    /// Slice `[T]`.
    pub fn slice(&mut self, inner: DescId) -> DescId {
        self.push_node(TypeDescNode::Slice(inner))
    }

    /// Tuple `(T0, T1, ...)`.
    pub fn tuple(&mut self, elems: &[DescId]) -> DescId {
        let (Ok(start), Ok(len)) = (u32::try_from(self.children.len()), u32::try_from(elems.len())) else {
            return DescId(u32::MAX);
        };
        with alloc = self.alloc { self.children.extend_from_slice(elems); }
        self.push_node(TypeDescNode::Tuple { start, len })
    }

    /// Structural record `{ name: T, ... }`.
    pub fn record(&mut self, fields: &[FieldDesc<'s>]) -> DescId {
        let (Ok(start), Ok(len)) = (u32::try_from(self.fields.len()), u32::try_from(fields.len())) else {
            return DescId(u32::MAX);
        };
        with alloc = self.alloc { self.fields.extend_from_slice(fields); }
        self.push_node(TypeDescNode::Record { start, len })
    }

    /// Structural union `A | B | ...`.
    pub fn union(&mut self, members: &[DescId]) -> DescId {
        let (Ok(start), Ok(len)) = (u32::try_from(self.children.len()), u32::try_from(members.len())) else {
            return DescId(u32::MAX);
        };
        with alloc = self.alloc { self.children.extend_from_slice(members); }
        self.push_node(TypeDescNode::Union { start, len })
    }

    /// Integer pattern type `base is lo..=hi`.
    pub fn int_pat(&mut self, base: DescId, bit_width: u8, signed: bool, lo: i128, hi: i128) -> DescId {
        self.push_node(TypeDescNode::IntPat { base, bit_width, signed, lo, hi })
    }

    /// Finite const value-set pattern type `base is in CONST_SLICE`.
    pub fn const_set_pat(
        &mut self,
        base: DescId,
        structural_eq: bool,
        members: &[ConstPatMember<'s>],
    ) -> DescId {
        let (Ok(start), Ok(len)) = (u32::try_from(self.const_members.len()), u32::try_from(members.len())) else {
            return DescId(u32::MAX);
        };
        with alloc = self.alloc { self.const_members.extend_from_slice(members); }
        self.push_node(TypeDescNode::ConstSetPat { base, structural_eq, start, len })
    }

    fn node(&self, id: DescId) -> Result<TypeDescNode<'s>, TypeDescError<'s>> {
        let idx = id.index()?;
        self.nodes.get(idx).copied().ok_or(TypeDescError::InvalidNode(id))
    }

    fn child_slice(&self, start: u32, len: u32, owner: DescId) -> Result<&[DescId], TypeDescError<'s>> {
        self.children.get(owner.range(start, len)?).ok_or(TypeDescError::InvalidNode(owner))
    }

    fn field_slice(&self, start: u32, len: u32, owner: DescId) -> Result<&[FieldDesc<'s>], TypeDescError<'s>> {
        self.fields.get(owner.range(start, len)?).ok_or(TypeDescError::InvalidNode(owner))
    }

    fn const_member_slice(
        &self,
        start: u32,
        len: u32,
        owner: DescId,
    ) -> Result<&[ConstPatMember<'s>], TypeDescError<'s>> {
        self.const_members.get(owner.range(start, len)?).ok_or(TypeDescError::InvalidNode(owner))
    }

    /// Evaluates `root` into a rich [`EvaluatedDesc`] (preserving full [`RecordTy`], [`UnionTy`],
    /// or [`IntPatTy`] structure at top level).
    pub fn eval<'b>(
        &self,
        cx: &mut TyCx<'_>,
        root: DescId,
        ref_region: Region,
        lookup_struct_field: impl Fn(Ty, &str) -> Option<Ty>,
        alloc: Alloc<'b>,
    ) -> Result<EvaluatedDesc<'b, 's>, TypeDescError<'s>> {
        let scratch = alloc;
        let is_unsized = |kind: TyKind| {
            matches!(kind, TyKind::Str | TyKind::Slice(_) | TyKind::Dynamic(..) | TyKind::Foreign(_))
        };
        // Post-order iterative evaluation with memoized `Option<Ty>` per node.
        let mut work = EvalScratch {
            alloc,
            results: Vec::new(),
            stack: Vec::new(),
            args: Vec::new(),
            pairs: Vec::new(),
            members: Vec::new(),
        };
        let results = &mut work.results;
        let stack = &mut work.stack;
        with alloc = scratch {
            results.resize(self.nodes.len(), None);
            stack.push((root, false));
        }
        let mut visits = 0usize;

        while let Some((id, ready)) = stack.pop() {
            visits += 1;
            if visits > MAX_DESC_NODES {
                return Err(TypeDescError::NodeLimitExceeded);
            }
            let idx = id.index()?;
            if results.get(idx).copied().flatten().is_some() {
                continue;
            }
            let node = self.node(id)?;
            if !ready {
                // Charge all queued visits before expanding fan-out, including cyclic edges.
                let children = match node {
                    TypeDescNode::Of(_) => 0,
                    TypeDescNode::Record { len, .. } | TypeDescNode::Tuple { len, .. }
                    | TypeDescNode::Union { len, .. } => usize::try_from(len)
                        .map_err(TypeDescError::node_limit)?,
                    TypeDescNode::FieldByName { .. } | TypeDescNode::FieldByIndex { .. }
                    | TypeDescNode::Slice(_) | TypeDescNode::Ref { .. }
                    | TypeDescNode::ConstSetPat { .. } | TypeDescNode::IntPat { .. } => 1,
                };
                if children >= MAX_DESC_NODES - visits - stack.len() {
                    return Err(TypeDescError::NodeLimitExceeded);
                }
                with alloc = scratch { stack.push((id, true)); }
                match node {
                    TypeDescNode::Of(_) => {}
                    TypeDescNode::FieldByName { base, .. }
                    | TypeDescNode::FieldByIndex { base, .. }
                    | TypeDescNode::Ref { inner: base, .. }
                    | TypeDescNode::Slice(base)
                    | TypeDescNode::IntPat { base, .. }
                    | TypeDescNode::ConstSetPat { base, .. } => {
                        with alloc = scratch { stack.push((base, false)); }
                    }
                    TypeDescNode::Tuple { start, len } | TypeDescNode::Union { start, len } => {
                        for &c in self.child_slice(start, len, id)? {
                            with alloc = scratch { stack.push((c, false)); }
                        }
                    }
                    TypeDescNode::Record { start, len } => {
                        for f in self.field_slice(start, len, id)? {
                            with alloc = scratch { stack.push((f.ty, false)); }
                        }
                    }
                }
                continue;
            }

            let resolved = match node {
                TypeDescNode::Of(ty) => ty,
                TypeDescNode::FieldByName { base, name } => {
                    // Support querying a field directly from a nested `Record` description or an ADT!
                    if let TypeDescNode::Record { start, len } = self.node(base)? {
                        let fields = self.field_slice(start, len, base)?;
                        let Some(found) = fields.iter().find(|f| f.name == name) else {
                            return Err(TypeDescError::FieldNotFound { field: name });
                        };
                        found.ty.resolved(results.as_slice())?
                    } else {
                        let base_ty = base.resolved(results.as_slice())?;
                        lookup_struct_field(base_ty, name).ok_or(TypeDescError::FieldNotFound { field: name })?
                    }
                }
                TypeDescNode::FieldByIndex { base, index } => {
                    let base_ty = base.resolved(results.as_slice())?;
                    if let crate::tys::TyKind::Tuple(list) | crate::tys::TyKind::Record(_, list) =
                        cx.tys.ty_kind(base_ty) {
                        let args = cx.tys.list(list);
                        let Ok(ix) = usize::try_from(index) else {
                            return Err(TypeDescError::FieldIndexOutOfBounds { index });
                        };
                        let arg = args.get(ix).copied().ok_or(TypeDescError::FieldIndexOutOfBounds { index })?;
                        arg.ty().ok_or(TypeDescError::FieldIndexOutOfBounds { index })?
                    } else {
                        let key = tuple_field_name(index)
                            .ok_or(TypeDescError::FieldIndexOutOfBounds { index })?;
                        lookup_struct_field(base_ty, key)
                            .ok_or(TypeDescError::FieldIndexOutOfBounds { index })?
                    }
                }
                TypeDescNode::Ref { mutbl, inner } => {
                    if ref_region.index() > crate::ids::MOST_ROWS
                        || cx.tys.node_at(ref_region.node().bits()).is_none()
                    {
                        return Err(TypeDescError::InvalidNode(id));
                    }
                    let inner_ty = inner.resolved(results.as_slice())?;
                    cx.tys.reference(ref_region, inner_ty, mutbl)
                }
                TypeDescNode::Slice(inner) => {
                    let inner_ty = inner.resolved(results.as_slice())?;
                    if is_unsized(cx.tys.ty_kind(inner_ty)) {
                        return Err(TypeDescError::BareUnsized(inner));
                    }
                    cx.tys.slice(inner_ty)
                }
                TypeDescNode::Tuple { start, len } => {
                    let cs = self.child_slice(start, len, id)?;
                    let args = &mut work.args;
                    args.clear();
                    with alloc = scratch { args.reserve(cs.len()); }
                    for &c in cs {
                        let ty = c.resolved(results.as_slice())?;
                        if is_unsized(cx.tys.ty_kind(ty)) {
                            return Err(TypeDescError::BareUnsized(c));
                        }
                        with alloc = scratch { args.push(ty.arg()); }
                    }
                    let list = cx.tys.mk_list(args.as_slice());
                    cx.tys.tuple(list)
                }
                TypeDescNode::Record { start, len } => {
                    let fs = self.field_slice(start, len, id)?;
                    let pairs = &mut work.pairs;
                    pairs.clear();
                    with alloc = scratch { pairs.reserve(fs.len()); }
                    for f in fs {
                        let ty = f.ty.resolved(results.as_slice())?;
                        if is_unsized(cx.tys.ty_kind(ty)) {
                            return Err(TypeDescError::BareUnsized(f.ty));
                        }
                        with alloc = scratch { pairs.push((f.name, ty)); }
                    }
                    let rec = RecordTy::from_fields(cx, pairs.as_slice(), scratch).map_err(TypeDescError::Record)?;
                    if id == root {
                        return Ok(EvaluatedDesc::Record(rec));
                    }
                    // Match blaze_typeck::RecordSchema::of_sorted_names and blaze_zir::Name::of.
                    // Neither higher layer can be a dependency of blaze-ty.
                    let bytes = |mut hash: u64, data: &[u8]| {
                        for &byte in data {
                            hash = (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3);
                        }
                        hash
                    };
                    let seed = 0xcbf29ce484222325u64;
                    let count = u64::from(len);
                    let mut schema = bytes(bytes(seed, b"record-schema\xff"), &count.to_le_bytes());
                    let args = &mut work.args;
                    args.clear();
                    with alloc = scratch { args.reserve(rec.len()); }
                    for rf in rec.fields() {
                        let name = bytes(bytes(seed, b"name\xff"), rf.name.as_bytes());
                        schema = bytes(schema, &name.to_le_bytes());
                        with alloc = scratch { args.push(rf.ty.arg()); }
                    }
                    let list = cx.tys.mk_list(args.as_slice());
                    cx.tys.record(schema, list)
                }
                TypeDescNode::Union { start, len } => {
                    let cs = self.child_slice(start, len, id)?;
                    let mems = &mut work.members;
                    mems.clear();
                    with alloc = scratch { mems.reserve(cs.len()); }
                    for &c in cs {
                        let ty = c.resolved(results.as_slice())?;
                        if is_unsized(cx.tys.ty_kind(ty)) {
                            return Err(TypeDescError::BareUnsized(c));
                        }
                        with alloc = scratch { mems.push(ty); }
                    }
                    let u = UnionTy::from_members(cx, mems.as_slice(), scratch).map_err(TypeDescError::Union)?;
                    if id == root {
                        return Ok(EvaluatedDesc::Union(u));
                    }
                    u.to_ty(cx)
                }
                TypeDescNode::IntPat { base, bit_width, signed, lo, hi } => {
                    let base_ty = base.resolved(results.as_slice())?;
                    if is_unsized(cx.tys.ty_kind(base_ty)) {
                        return Err(TypeDescError::BareUnsized(base));
                    }
                    let iv = IntInterval::new(lo, hi).map_err(TypeDescError::Pat)?;
                    let pat = IntPatTy::from_ranges(base_ty, bit_width, signed, &[iv], scratch)
                        .map_err(TypeDescError::Pat)?;
                    let ty = pat.intern_into(cx, scratch);
                    if id == root {
                        return Ok(EvaluatedDesc::IntPat { ty, pat });
                    }
                    ty
                }
                TypeDescNode::ConstSetPat { base, structural_eq, start, len } => {
                    let base_ty = base.resolved(results.as_slice())?;
                    if is_unsized(cx.tys.ty_kind(base_ty)) {
                        return Err(TypeDescError::BareUnsized(base));
                    }
                    let members = self.const_member_slice(start, len, id)?;
                    let pat = ConstSetPatTy::from_values(base_ty, structural_eq, members, scratch)
                        .map_err(TypeDescError::Pat)?;
                    let ty = pat.intern_into(cx, scratch);
                    if id == root {
                        return Ok(EvaluatedDesc::ConstSetPat { ty, pat });
                    }
                    ty
                }
            };

            // Direct handles and field callbacks can refer to rows outside this arena.
            if resolved.index() > crate::ids::MOST_ROWS || cx.tys.node_at(resolved.node().bits()).is_none() {
                return Err(TypeDescError::InvalidNode(id));
            }
            *results.get_mut(idx).ok_or(TypeDescError::InvalidNode(id))? = Some(resolved);
        }

        let out = root.resolved(results.as_slice())?;
        if is_unsized(cx.tys.ty_kind(out)) {
            return Err(TypeDescError::BareUnsized(root));
        }
        Ok(EvaluatedDesc::Ty(out))
    }

    /// Evaluates `root` and reflects its fields in declaration order (canonical field order for
    /// structural records, positional `"0"`, `"1"`, ... for tuples, and `lookup_struct_fields`
    /// for named/tuple ADTs), matching `for const f in fields_of::<T>()`.
    pub fn eval_fields_of<'b>(
        &self,
        cx: &mut TyCx<'_>,
        root: DescId,
        ref_region: Region,
        lookup_struct_field: impl Fn(Ty, &str) -> Option<Ty>,
        lookup_struct_fields: impl Fn(Ty, &mut GuardedVec<'b, (&'s str, Ty)>),
        alloc: Alloc<'b>,
    ) -> Result<GuardedVec<'b, ReflectedFieldMeta<'s>>, TypeDescError<'s>>
    where
        's: 'b,
    {
        let evaluated = self.eval(cx, root, ref_region, lookup_struct_field, alloc)?;
        let mut out;
        match evaluated {
            EvaluatedDesc::Record(rec) => {
                out = GuardedVec::with_capacity_in(rec.len(), alloc);
                for (idx, field) in rec.fields().iter().enumerate() {
                    let index = u32::try_from(idx).map_err(TypeDescError::node_limit)?;
                    out.push(ReflectedFieldMeta { name: field.name, index, ty: field.ty });
                }
            }
            EvaluatedDesc::Ty(ty) => {
                if let crate::tys::TyKind::Tuple(list) = cx.tys.ty_kind(ty) {
                    let args = cx.tys.list(list);
                    out = GuardedVec::with_capacity_in(args.len(), alloc);
                    for (idx, arg) in args.iter().enumerate() {
                        let index = u32::try_from(idx).map_err(TypeDescError::node_limit)?;
                        let name = tuple_field_name(index)
                            .ok_or(TypeDescError::FieldIndexOutOfBounds { index })?;
                        let fty = arg.ty().ok_or(TypeDescError::FieldIndexOutOfBounds { index })?;
                        out.push(ReflectedFieldMeta { name, index, ty: fty });
                    }
                } else {
                    let mut raw = GuardedVec::new_in(alloc);
                    lookup_struct_fields(ty, &mut raw);
                    out = GuardedVec::with_capacity_in(raw.len(), alloc);
                    for (idx, &(name, fty)) in raw.iter().enumerate() {
                        let index = u32::try_from(idx).map_err(TypeDescError::node_limit)?;
                        out.push(ReflectedFieldMeta { name, index, ty: fty });
                    }
                }
            },
            EvaluatedDesc::Union(_) | EvaluatedDesc::IntPat { .. } | EvaluatedDesc::ConstSetPat { .. } => {
                out = GuardedVec::new_in(alloc);
            }
        }
        Ok(out)
    }

    /// Evaluates `root` via [`Self::eval_fields_of`] and attaches deterministic layout + hot-reload
    /// flags (`offset`, `size`, `align`, `is_pod`, `has_default`, `needs_drop`, `is_immovable`)
    /// from `lookup_field_layout` in declaration order.
    pub fn eval_hot_fields<'b>(
        &self,
        cx: &mut TyCx<'_>,
        root: DescId,
        ref_region: Region,
        lookup_struct_field: impl Fn(Ty, &str) -> Option<Ty>,
        lookup_struct_fields: impl Fn(Ty, &mut GuardedVec<'b, (&'s str, Ty)>),
        lookup_field_layout: impl Fn(&ReflectedFieldMeta<'s>) -> HotFieldLayout,
        alloc: Alloc<'b>,
    ) -> Result<GuardedVec<'b, HotReflectedField<'s>>, TypeDescError<'s>>
    where
        's: 'b,
    {
        let fields = self.eval_fields_of(
            cx,
            root,
            ref_region,
            lookup_struct_field,
            lookup_struct_fields,
            alloc,
        )?;
        let mut out = GuardedVec::with_capacity_in(fields.len(), alloc);
        // The layout callback can unwind while spans are live.
        let mut storage = crate::guarded::guard(with alloc = alloc { Vec::with_capacity(fields.len()) }, alloc);
        let spans = &mut storage.0;
        for f in fields.as_slice() {
            let layout = lookup_field_layout(f);
            if !layout.align.is_power_of_two() || layout.offset % layout.align != 0
                || layout.size % layout.align != 0
            {
                return Err(TypeDescError::InvalidNode(root));
            }
            if layout.size != 0 {
                let end = layout.offset.checked_add(layout.size).ok_or(TypeDescError::InvalidNode(root))?;
                with alloc = alloc { spans.push((layout.offset, end)); }
            }
            out.push(HotReflectedField {
                name: f.name,
                index: f.index,
                ty: f.ty,
                offset: layout.offset,
                size: layout.size,
                align: layout.align,
                is_pod: layout.is_pod,
                has_default: layout.has_default,
                needs_drop: layout.needs_drop,
                is_immovable: layout.is_immovable,
            });
        }
        spans.sort_unstable();
        for pair in spans.windows(2) {
            if let [(_, end), (start, _)] = pair {
                if start < end {
                    return Err(TypeDescError::InvalidNode(root));
                }
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{
        ConstPatMember, DescId, EvaluatedDesc, FieldDesc, GuardedVec, HotFieldLayout,
        HotReflectedField, MAX_DESC_NODES, Mutability, PatTyError, ReflectedFieldMeta,
        Region, Ty, TyCx, TypeDescArena, TypeDescError,
    };
    use crate::guarded::guard;
    use crate::ids::{Def, IntTy, List, UintTy};

    #[test]
    fn nested_types_keep_identity_and_canonical_field_indices() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let mut arena = TypeDescArena::new(a);
        let b = arena.of_ty(Ty::BOOL);
        let n = arena.of_ty(Ty::uint(UintTy::U32));
        let r = arena.record(&[FieldDesc { name: "z", ty: n }, FieldDesc { name: "a", ty: b }]);
        let r2 = arena.record(&[FieldDesc { name: "x", ty: b }, FieldDesc { name: "z", ty: n }]);
        let first = arena.field_by_index(r, 0);
        assert!(matches!(arena.eval(&mut cx, first, Region::STATIC, |_, _| None, a),
            Ok(EvaluatedDesc::Ty(Ty::BOOL))));
        let union = arena.union(&[b, n]);
        let tup = arena.tuple(&[b, n]);
        let outer = arena.record(&[
            FieldDesc { name: "r", ty: r }, FieldDesc { name: "other", ty: r2 },
            FieldDesc { name: "u", ty: union }, FieldDesc { name: "t", ty: tup },
        ]);
        let Ok(EvaluatedDesc::Record(rec)) = arena.eval(&mut cx, outer, Region::STATIC, |_, _| None, a)
        else { panic!("expected record") };
        let field = |name| {
            let Some(field) = rec.field(name) else { panic!("missing field {name}") };
            field.ty
        };
        assert_ne!(field("r"), field("other"));
        assert_ne!(field("r"), field("t"));
        assert!(matches!(cx.tys.ty_kind(field("u")), crate::tys::TyKind::Union(_)));
    }

    #[test]
    fn rejects_excess_fanout_and_nested_unsized_values() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let mut arena = TypeDescArena::new(a);
        let b = arena.of_ty(Ty::BOOL);
        let stale = arena.of_ty(Ty(crate::ids::MOST_ROWS));
        assert_eq!(arena.eval(&mut cx, stale, Region::STATIC, |_, _| None, a).unwrap_err(),
            TypeDescError::InvalidNode(stale));
        let borrowed = arena.reference(Mutability::Not, b);
        for region in [Region(crate::ids::MOST_ROWS), Region(u32::MAX)] {
            assert_eq!(arena.eval(&mut cx, borrowed, region, |_, _| None, a).unwrap_err(),
                TypeDescError::InvalidNode(borrowed));
        }
        for ty in [cx.tys.dynamic(List::EMPTY, Region::STATIC), cx.tys.foreign(Def(11))] {
            let bare = arena.of_ty(ty);
            let tuple = arena.tuple(&[bare]);
            assert_eq!(arena.eval(&mut cx, tuple, Region::STATIC, |_, _| None, a).unwrap_err(),
                TypeDescError::BareUnsized(bare));
            let reference = arena.reference(Mutability::Not, bare);
            assert!(arena.eval(&mut cx, reference, Region::STATIC, |_, _| None, a).is_ok());
        }
        let bad = arena.tuple(&[DescId(u32::MAX)]);
        assert_eq!(arena.eval(&mut cx, bad, Region::STATIC, |_, _| None, a).unwrap_err(),
            TypeDescError::InvalidNode(DescId(u32::MAX)));
        let wide = arena.union(&[b; MAX_DESC_NODES]);
        assert_eq!(arena.eval(&mut cx, wide, Region::STATIC, |_, _| None, a).unwrap_err(),
            TypeDescError::NodeLimitExceeded);
        let s = arena.of_ty(Ty::STR);
        let u = arena.union(&[s, b]);
        let t = arena.tuple(&[u]);
        let slice = arena.slice(s);
        let reference = arena.reference(Mutability::Not, slice);
        for root in [t, reference] {
            assert_eq!(arena.eval(&mut cx, root, Region::STATIC, |_, _| None, a).unwrap_err(),
                TypeDescError::BareUnsized(s));
        }
    }

    #[test]
    fn rejects_invalid_hot_field_spans() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let mut arena = TypeDescArena::new(a);
        let b = arena.of_ty(Ty::BOOL);
        let pair = arena.tuple(&[b, b]);
        for (offset, size, align) in [(4, 4, 0), (4, 4, 3), (5, 4, 4), (4, 3, 4), (u32::MAX, 1, 1), (0, 1, 1)] {
            let result = arena.eval_hot_fields(&mut cx, pair, Region::STATIC, |_, _| None, |_, _| {},
                |f| if f.index == 0 {
                    HotFieldLayout { size: 4, align: 4, ..HotFieldLayout::default() }
                } else {
                    HotFieldLayout { offset, size, align, ..HotFieldLayout::default() }
                }, a);
            assert_eq!(result.unwrap_err(), TypeDescError::InvalidNode(pair));
        }
    }

    #[test]
    fn direct_of_ty_and_named_field_lookup_eliminate_positional_arg_indices() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);

        let person = cx.tys.adt(Def(1), List::EMPTY);
        let string_ty = cx.tys.adt(Def(2), List::EMPTY);
        let i64_ty = Ty::int(IntTy::I64);
        let u32_ty = Ty::uint(UintTy::U32);

        let mut arena = TypeDescArena::new(a);
        // Zero `Arg(0)` or numeric `FieldOf(&Arg(0), 2)` — use direct `of_ty` + `field_by_name`!
        let d_person = arena.of_ty(person);
        let d_name = arena.field_by_name(d_person, "name");
        let d_age = arena.field_by_name(d_person, "age");
        let d_u32 = arena.of_ty(u32_ty);
        let d_score = arena.int_pat(d_u32, 32, false, 0, 100);
        let d_row = arena.record(&[
            FieldDesc { name: "name", ty: d_name },
            FieldDesc { name: "age", ty: d_age },
            FieldDesc { name: "score", ty: d_score },
        ]);

        let lookup = |ty: Ty, field: &str| -> Option<Ty> {
            if ty == person {
                match field {
                    "name" => Some(string_ty),
                    "age" => Some(i64_ty),
                    _ => None,
                }
            } else {
                None
            }
        };

        let Ok(EvaluatedDesc::Record(row)) = arena.eval(&mut cx, d_row, Region::STATIC, lookup, a) else {
            panic!("expected Record");
        };
        assert_eq!(row.field_index("score"), Some(2));
        let names = guard(with alloc = a { row.canonical_fields_str() }, a);
        assert_eq!(names.0.as_str(), "age,name,score");
        assert_eq!(row.field("age").map(|f| f.ty), Some(i64_ty));
        assert_eq!(row.field("name").map(|f| f.ty), Some(string_ty));
        let Some(score) = row.field("score") else { panic!("missing score") };
        assert!(matches!(cx.tys.ty_kind(score.ty), crate::tys::TyKind::Pat(b, _) if b == u32_ty));

        // Missing field reports exact field name in diagnostic.
        let d_bad = arena.field_by_name(d_person, "email");
        assert_eq!(
            arena.eval(&mut cx, d_bad, Region::STATIC, lookup, a).unwrap_err(),
            TypeDescError::FieldNotFound { field: "email" }
        );

        // Bare `str` outside `&` is refused; `&str` succeeds.
        let d_bare_str = arena.of_ty(Ty::STR);
        assert_eq!(
            arena.eval(&mut cx, d_bare_str, Region::STATIC, lookup, a).unwrap_err(),
            TypeDescError::BareUnsized(d_bare_str)
        );
        let d_ref_str = arena.reference(Mutability::Not, d_bare_str);
        assert!(matches!(
            arena.eval(&mut cx, d_ref_str, Region::STATIC, lookup, a),
            Ok(EvaluatedDesc::Ty(_))
        ));
    }

    #[test]
    fn type_desc_builds_canonical_unions_and_pattern_types() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);

        let fs_err = cx.tys.adt(Def(10), List::EMPTY);
        let net_err = cx.tys.adt(Def(11), List::EMPTY);

        let mut arena = TypeDescArena::new(a);
        let d_net = arena.of_ty(net_err);
        let d_fs = arena.of_ty(fs_err);
        let d_u = arena.union(&[d_net, d_fs, d_net]);
        let Ok(EvaluatedDesc::Union(u)) = arena.eval(&mut cx, d_u, Region::STATIC, |_, _| None, a) else {
            panic!("expected Union");
        };
        assert_eq!(u.len(), 2);

        let d_u8 = arena.of_ty(Ty::uint(UintTy::U8));
        let d_pat = arena.int_pat(d_u8, 8, false, 1, 100);
        let Ok(EvaluatedDesc::IntPat { pat, .. }) =
            arena.eval(&mut cx, d_pat, Region::STATIC, |_, _| None, a)
        else {
            panic!("expected IntPat");
        };
        assert_eq!(pat.niche_count(), 156);
    }

    #[test]
    fn type_desc_builds_canonical_const_set_pattern_type_for_semver() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);

        let semver = cx.tys.adt(Def(99), List::EMPTY);
        let encode = |major: u16, minor: u16, patch: u16| -> [u8; 6] {
            let mut out = [0u8; 6];
            out[0..2].copy_from_slice(&major.to_le_bytes());
            out[2..4].copy_from_slice(&minor.to_le_bytes());
            out[4..6].copy_from_slice(&patch.to_le_bytes());
            out
        };
        let b_111 = encode(1, 1, 1);
        let b_122 = encode(1, 2, 2);
        let b_345 = encode(3, 4, 5);
        let v111 = ConstPatMember::from_bytes(&b_111, "1.1.1");
        let v122 = ConstPatMember::from_bytes(&b_122, "1.2.2");
        let v345 = ConstPatMember::from_bytes(&b_345, "3.4.5");

        let mut arena = TypeDescArena::new(a);
        let d_semver = arena.of_ty(semver);
        let d_versions_a = arena.const_set_pat(d_semver, true, &[v345, v111, v122, v111]);
        let d_versions_b = arena.const_set_pat(d_semver, true, &[v111, v122, v345]);

        let Ok(EvaluatedDesc::ConstSetPat { ty: ty_a, pat }) =
            arena.eval(&mut cx, d_versions_a, Region::STATIC, |_, _| None, a)
        else {
            panic!("expected ConstSetPat");
        };
        let Ok(EvaluatedDesc::ConstSetPat { ty: ty_b, .. }) =
            arena.eval(&mut cx, d_versions_b, Region::STATIC, |_, _| None, a)
        else {
            panic!("expected ConstSetPat");
        };
        assert_eq!(ty_a, ty_b);
        assert_eq!(pat.base(), semver);
        assert_eq!(pat.values(), &[v111, v122, v345]);
        assert!(matches!(cx.tys.ty_kind(ty_a), crate::tys::TyKind::Pat(b, _) if b == semver));

        // Also works nested inside a structural record.
        let d_rec = arena.record(&[FieldDesc { name: "version", ty: d_versions_a }]);
        let Ok(EvaluatedDesc::Record(rec)) =
            arena.eval(&mut cx, d_rec, Region::STATIC, |_, _| None, a)
        else {
            panic!("expected Record");
        };
        assert_eq!(rec.field("version").map(|f| f.ty), Some(ty_a));

        // Non-`StructuralPartialEq` base is refused through `TypeDescError::Pat`.
        let d_bad = arena.const_set_pat(d_semver, false, &[v111]);
        assert_eq!(
            arena.eval(&mut cx, d_bad, Region::STATIC, |_, _| None, a).unwrap_err(),
            TypeDescError::Pat(PatTyError::NotStructuralEq)
        );
    }

    #[test]
    fn type_desc_field_by_index_and_eval_fields_of_cover_structs_tuples_and_records()
        -> Result<(), TypeDescError<'static>>
    {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);

        let point = cx.tys.adt(Def(20), List::EMPTY);
        let pair_struct = cx.tys.adt(Def(21), List::EMPTY);
        let u32_ty = Ty::uint(UintTy::U32);
        let i64_ty = Ty::int(IntTy::I64);
        let bool_ty = Ty::BOOL;

        let lookup_field = |ty: Ty, field: &str| -> Option<Ty> {
            if ty == point {
                match field {
                    "x" => Some(u32_ty),
                    "y" => Some(i64_ty),
                    _ => None,
                }
            } else if ty == pair_struct {
                match field {
                    "0" => Some(u32_ty),
                    "1" => Some(bool_ty),
                    _ => None,
                }
            } else {
                None
            }
        };
        let lookup_fields = |ty: Ty, out: &mut GuardedVec<'_, (&'static str, Ty)>| {
            if ty == point {
                out.push(("x", u32_ty));
                out.push(("y", i64_ty));
            } else if ty == pair_struct {
                out.push(("0", u32_ty));
                out.push(("1", bool_ty));
            }
        };

        let mut arena = TypeDescArena::new(a);
        let d_point = arena.of_ty(point);
        let d_pair = arena.of_ty(pair_struct);
        let d_u32 = arena.of_ty(u32_ty);
        let d_i64 = arena.of_ty(i64_ty);
        let d_bool = arena.of_ty(bool_ty);
        let d_tup = arena.tuple(&[d_u32, d_bool, d_i64]);
        let d_rec = arena.record(&[
            FieldDesc { name: "z", ty: d_i64 },
            FieldDesc { name: "a", ty: d_u32 },
        ]);

        // 1. Named struct `eval_fields_of`
        let point_fields = arena
            .eval_fields_of(&mut cx, d_point, Region::STATIC, lookup_field, lookup_fields, a)?;
        assert_eq!(
            point_fields.as_slice(),
            &[
                ReflectedFieldMeta { name: "x", index: 0, ty: u32_ty },
                ReflectedFieldMeta { name: "y", index: 1, ty: i64_ty },
            ]
        );

        // 2. Tuple struct `eval_fields_of` + `field_by_index`
        let pair_fields = arena
            .eval_fields_of(&mut cx, d_pair, Region::STATIC, lookup_field, lookup_fields, a)?;
        assert_eq!(
            pair_fields.as_slice(),
            &[
                ReflectedFieldMeta { name: "0", index: 0, ty: u32_ty },
                ReflectedFieldMeta { name: "1", index: 1, ty: bool_ty },
            ]
        );
        let d_pair_1 = arena.field_by_index(d_pair, 1);
        let EvaluatedDesc::Ty(pair_1_ty) =
            arena.eval(&mut cx, d_pair_1, Region::STATIC, lookup_field, a)?
        else {
            panic!("expected Ty");
        };
        assert_eq!(pair_1_ty, bool_ty);

        // 3. Tuple `eval_fields_of` + `field_by_index` + out-of-bounds error
        let tup_fields = arena
            .eval_fields_of(&mut cx, d_tup, Region::STATIC, lookup_field, lookup_fields, a)?;
        assert_eq!(
            tup_fields.as_slice(),
            &[
                ReflectedFieldMeta { name: "0", index: 0, ty: u32_ty },
                ReflectedFieldMeta { name: "1", index: 1, ty: bool_ty },
                ReflectedFieldMeta { name: "2", index: 2, ty: i64_ty },
            ]
        );
        let d_tup_2 = arena.field_by_index(d_tup, 2);
        let EvaluatedDesc::Ty(tup_2_ty) =
            arena.eval(&mut cx, d_tup_2, Region::STATIC, lookup_field, a)?
        else {
            panic!("expected Ty");
        };
        assert_eq!(tup_2_ty, i64_ty);
        let d_tup_oob = arena.field_by_index(d_tup, 9);
        assert_eq!(
            arena.eval(&mut cx, d_tup_oob, Region::STATIC, lookup_field, a).unwrap_err(),
            TypeDescError::FieldIndexOutOfBounds { index: 9 }
        );

        // 4. Structural record `eval_fields_of` (canonical lexicographical field order)
        let rec_fields = arena
            .eval_fields_of(&mut cx, d_rec, Region::STATIC, lookup_field, lookup_fields, a)?;
        assert_eq!(
            rec_fields.as_slice(),
            &[
                ReflectedFieldMeta { name: "a", index: 0, ty: u32_ty },
                ReflectedFieldMeta { name: "z", index: 1, ty: i64_ty },
            ]
        );

        // 5. `eval_hot_fields` enriches reflected fields with deterministic offsets/sizes/aligns/flags.
        let hot_fields = arena
            .eval_hot_fields(
                &mut cx,
                d_rec,
                Region::STATIC,
                lookup_field,
                lookup_fields,
                |meta| match meta.name {
                    "a" => HotFieldLayout {
                        offset: 0,
                        size: 4,
                        align: 4,
                        is_pod: true,
                        has_default: true,
                        needs_drop: false,
                        is_immovable: false,
                    },
                    "z" => HotFieldLayout {
                        offset: 8,
                        size: 8,
                        align: 8,
                        is_pod: true,
                        has_default: false,
                        needs_drop: false,
                        is_immovable: false,
                    },
                    _ => HotFieldLayout::default(),
                },
                a,
            )?;
        assert_eq!(
            hot_fields.as_slice(),
            &[
                HotReflectedField {
                    name: "a",
                    index: 0,
                    ty: u32_ty,
                    offset: 0,
                    size: 4,
                    align: 4,
                    is_pod: true,
                    has_default: true,
                    needs_drop: false,
                    is_immovable: false,
                },
                HotReflectedField {
                    name: "z",
                    index: 1,
                    ty: i64_ty,
                    offset: 8,
                    size: 8,
                    align: 8,
                    is_pod: true,
                    has_default: false,
                    needs_drop: false,
                    is_immovable: false,
                },
            ]
        );
        Ok(())
    }
}
