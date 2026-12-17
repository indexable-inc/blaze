//! Deterministic, structural BLAKE3 schema hashing for ground Rust/blaze types.
//!
//! Computes a 32-byte schema digest under [`SCHEMA_DOMAIN`] (`"blaze-build type schema 1"`,
//! distinct from `blaze-format-core`'s `"blaze v2 schema 1"` since it hashes structural `PTy`
//! tags rather than `Part`-framed descriptions) for any persistable ground [`PTy`]: primitives, arrays
//! `[T; N]`, slices `[T]`, tuples, structural `Record`s (canonicalized by sorted field name),
//! structural unions, `Pat` range and const-set types, const-generic value arguments, and
//! nominal ADTs (`struct`, `enum`, `union`) with their `repr` attributes, canonical item paths,
//! variants (name, constructor kind, resolved discriminant), and fields (name, byte offset,
//! substituted type).
//!
//! # Design invariants
//!
//! - **Single home (Rule 30):** Evaluators implement [`SchemaFacts`] and call
//!   [`hash_type_schema`] so compile-time and runtime schema hashes agree.
//! - **Pure sans-IO & explicit allocation (Rules 11, 14, 75):** `#![forbid(unsafe_code)]`,
//!   `no_std`-compatible, zero ambient state, all scratch storage in the caller's
//!   [`blaze_own::Alloc`].
//! - **Iterative & bounded (Rule 18):** Explicit work stack with zero host recursion, bounded by
//!   [`MAX_TY_WALK`] steps (including pre-push checks against adversarial variant/field counts).
//! - **Machine-free & span-free (Rule 25):** Never hashes interner indices (`PTy`), list offsets,
//!   source spans, file paths, or memory addresses.
//! - **No silent fallbacks (Rule 3):** Non-persistable types (`&T`, `&mut T`, `*const T`,
//!   `*mut T`, closures, fn pointers, fn items, `dyn Trait`, futures, coroutines, extern types,
//!   and any unresolved param/alias/opaque/infer/error type) are refused with
//!   [`SchemaHashError::UnsupportedType`].
//! - **Cycle guard:** Recursive ADTs whose exact ground [`PTy`] re-enters an active ancestor on
//!   the walk stack are refused deterministically with [`SchemaHashError::CycleDetected`] (while
//!   non-cyclic nested instantiations such as `Option<Option<u32>>` and shared DAG diamonds such
//!   as `struct Segment { a: Point, b: Point }` succeed).

#![forbid(unsafe_code)]

use core::fmt;

use blaze_ids::Hasher;
use blaze_own::{Alloc, AllocFailure};
use blaze_own::cap::{String, Vec};
use crate::guarded::guard;
use blaze_typeck::{
    AdtKind, CtorKind, FloatTy, IntTy, ItemKey, List, Name, PNode, PTy, PTys, RecordSchema, UintTy,
};

use crate::layout::{IntRepr, ReprAttrs};

/// BLAKE3 derive-key domain for structural `PTy` schema hashes (`blaze_type_schema_hash`).
pub const SCHEMA_DOMAIN: &str = "blaze-build type schema 1";

/// Maximum number of type/variant/field walk steps allowed in a single [`hash_type_schema`] call
/// (Rule 18 bounded worklist).
pub const MAX_TY_WALK: usize = 4096;

/// Structural metadata of an ADT (`struct`, `enum`, or `union`) read by [`hash_type_schema`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdtSchemaInfo {
    pub kind: AdtKind,
    pub repr: ReprAttrs,
    pub variant_count: u32,
}

/// Structural metadata of one ADT variant (at 0-based declaration index `variant`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariantSchemaInfo {
    pub name: Name,
    pub ctor: CtorKind,
    /// Resolved discriminant value for an `enum` variant (`None` for structs, unions, or variants
    /// without a discriminant).
    pub discriminant: Option<i128>,
    pub field_count: u32,
}

/// Structural metadata of one field (at 0-based declaration index `field` within `variant`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldSchemaInfo {
    pub name: Name,
    /// Byte offset of this field in the ADT/variant layout, if laid out.
    pub offset: Option<u64>,
    /// Substituted (ground) field type in the [`PTys`] table passed to [`hash_type_schema`].
    pub ty: PTy,
}

/// Typed failure returned by [`hash_type_schema`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchemaHashError {
    /// A type construct that cannot appear in a persisted schema (e.g. reference, raw pointer,
    /// closure, fn pointer, `dyn Trait`, or non-ground parameter/alias/opaque/infer/error node).
    UnsupportedType { what: &'static str },
    /// The iterative walk exceeded [`MAX_TY_WALK`] steps or encountered a count exceeding the
    /// remaining budget.
    WalkLimitExceeded { limit: usize },
    /// An ADT's fields transitively reach the same instantiated ADT while it is still active on
    /// the walk stack.
    CycleDetected { adt: ItemKey },
    /// The caller-provided [`Alloc`] refused a scratch allocation.
    Alloc(AllocFailure),
    /// [`SchemaFacts`] or [`PTys`] failed to supply required metadata or held malformed indices.
    TypeList { what: &'static str, cause: blaze_typeck::CheckError },
    FactsFailed { what: &'static str },
}

impl SchemaHashError {
    /// Fixed summary phrase for callers whose refusal type carries only `&'static str`.
    pub const fn what(&self) -> &'static str {
        match self {
            SchemaHashError::UnsupportedType { what }
            | SchemaHashError::TypeList { what, .. }
            | SchemaHashError::FactsFailed { what } => {
                what
            }
            SchemaHashError::WalkLimitExceeded { .. } => "type schema walk exceeded MAX_TY_WALK",
            SchemaHashError::CycleDetected { .. } => "recursive ADT cycle in type schema",
            SchemaHashError::Alloc(_) => "allocator refused scratch buffer during schema hashing",
        }
    }
}

impl fmt::Display for SchemaHashError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SchemaHashError::UnsupportedType { what } => {
                write!(f, "schema hash: unsupported type ({what})")
            }
            SchemaHashError::WalkLimitExceeded { limit } => {
                write!(f, "schema hash: type walk exceeded limit of {limit} nodes")
            }
            SchemaHashError::CycleDetected { adt } => {
                write!(f, "schema hash: recursive cycle detected at ADT {:#x}", adt.0)
            }
            SchemaHashError::Alloc(err) => write!(f, "schema hash: scratch allocation: {err}"),
            SchemaHashError::TypeList { what, cause } => write!(f, "schema hash: {what}: {cause}"),
            SchemaHashError::FactsFailed { what } => {
                write!(f, "schema hash: missing or malformed type facts ({what})")
            }
        }
    }
}

impl core::error::Error for SchemaHashError {}

/// Sans-IO facts queried while hashing a ground type's persisted schema.
///
/// Evaluators implement this trait over their world, layout,
/// and [`crate::type_name::TypeNames`] views so one schema hasher serves compile-time and runtime
/// paths without duplicating logic (Rule 30).
///
/// Implementations that maintain an incremental read list should record `adt` inside
/// [`SchemaFacts::adt_info`].
pub trait SchemaFacts {
    /// Returns the structural header of ADT `adt` instantiated at ground generic arguments `args`,
    /// recording `adt` in the caller's dependency read list when applicable.
    fn adt_info(&self, adt: ItemKey, args: &[PTy]) -> Result<AdtSchemaInfo, SchemaHashError>;

    /// Streams the canonical module-qualified item path of `adt` (e.g. `my_crate::mod::MyType`)
    /// into `out`.
    ///
    /// Chunking does not affect the hash: all pieces passed to `out` are concatenated and framed
    /// as one length-prefixed part. Must be machine-free and span-free (never file paths, line
    /// numbers, or interner indices).
    fn item_path(&self, adt: ItemKey, out: &mut dyn FnMut(&str)) -> Result<(), SchemaHashError>;

    /// Returns metadata for variant `variant` (0-based declaration index) of `adt` at `args`.
    fn variant_info(
        &self,
        adt: ItemKey,
        args: &[PTy],
        variant: u32,
    ) -> Result<VariantSchemaInfo, SchemaHashError>;

    /// Returns metadata for field `field` (0-based declaration index) of `variant` of `adt` at
    /// `args`, including its byte offset (if known) and substituted ground type in `tys`.
    fn field_info(
        &self,
        adt: ItemKey,
        args: &[PTy],
        variant: u32,
        field: u32,
    ) -> Result<FieldSchemaInfo, SchemaHashError>;

    /// Returns the field names of a structural `PNode::Record(schema, _)` in the same order as
    /// its field type list. Defaults to reading [`PTys::record_names`].
    fn record_fields<'a>(
        &'a self,
        schema: RecordSchema,
        tys: PTys<'a>,
    ) -> Result<&'a [Name], SchemaHashError> {
        if schema == RecordSchema::EMPTY {
            return Ok(&[]);
        }
        tys.record_names(schema).ok_or(SchemaHashError::FactsFailed {
            what: "structural record has no registered field names",
        })
    }

    /// Resolves the constant length `len` of an array type `[T; N]`. Defaults to reading a
    /// ground `usize` [`PNode::ConstValue`] directly from `tys`.
    fn eval_const_len(&self, len: PTy, tys: PTys<'_>) -> Result<u64, SchemaHashError> {
        default_eval_const_len(len, tys)
    }
}

/// Default array length resolution from a ground `usize` [`PNode::ConstValue`].
fn default_eval_const_len(len: PTy, tys: PTys<'_>) -> Result<u64, SchemaHashError> {
    let Some(&node) = tys.get(len) else {
        return Err(SchemaHashError::FactsFailed {
            what: "array length handle past type table",
        });
    };
    match node {
        PNode::ConstValue { ty, bits } => match tys.get(ty) {
            Some(PNode::Uint(UintTy::Usize)) => u64::try_from(bits).map_err(|_| {
                SchemaHashError::FactsFailed {
                    what: "array length constant exceeds u64",
                }
            }),
            Some(_) => Err(SchemaHashError::FactsFailed {
                what: "array length constant does not have type `usize`",
            }),
            None => Err(SchemaHashError::FactsFailed {
                what: "array length constant type past type table",
            }),
        },
        PNode::ConstParam(_) => Err(SchemaHashError::UnsupportedType {
            what: "unresolved const generic parameter in array length",
        }),
        PNode::Infer => Err(SchemaHashError::UnsupportedType {
            what: "unresolved inference variable in array length",
        }),
        PNode::Error => Err(SchemaHashError::UnsupportedType {
            what: "error type in array length",
        }),
        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
        | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
        | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
        | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::ExTrait(..) | PNode::ExProj { .. }
        | PNode::ExAuto(..) | PNode::Foreign(..) | PNode::Param(..) | PNode::Alias { .. }
        | PNode::Opaque(..) | PNode::Dynamic(..) | PNode::Closure { .. }
        | PNode::FnDef(..) | PNode::FnPtr(..) => Err(SchemaHashError::FactsFailed {
            what: "array length is not a constant value",
        }),
    }
}

// Stable wire tags fed into the BLAKE3 schema stream (never renumbered once published).
const TAG_BOOL: u8 = 0x01;
const TAG_CHAR: u8 = 0x02;
const TAG_INT: u8 = 0x03;
const TAG_UINT: u8 = 0x04;
const TAG_FLOAT: u8 = 0x05;
const TAG_STR: u8 = 0x06;
const TAG_NEVER: u8 = 0x07;
const TAG_TUPLE: u8 = 0x08;
const TAG_RECORD: u8 = 0x09;
const TAG_RECORD_FIELD: u8 = 0x0A;
const TAG_STRUCTURAL_UNION: u8 = 0x0B;
const TAG_ARRAY: u8 = 0x0C;
const TAG_SLICE: u8 = 0x0D;
const TAG_PAT: u8 = 0x0E;
const TAG_ADT: u8 = 0x0F;
const TAG_VARIANT: u8 = 0x10;
const TAG_ADT_FIELD: u8 = 0x11;
const TAG_END_ADT: u8 = 0x12;
const TAG_CONST_VALUE: u8 = 0x13;

const PAT_KIND_RANGES: u8 = 0x00;
const PAT_KIND_CONST_SET: u8 = 0x01;

/// One frame on the iterative schema walk stack.
#[derive(Clone, Copy)]
enum Work {
    VisitTy(PTy),
    VisitVariant { adt: ItemKey, args: List, variant: u32 },
    VisitField { adt: ItemKey, args: List, variant: u32, field: u32 },
    VisitRecordField { name: Name, ty: PTy },
    EndAdt,
}

/// Computes the deterministic 32-byte BLAKE3 schema hash (under [`SCHEMA_DOMAIN`]) of ground
/// type `root` in `tys`, querying ADT/record/array facts through `facts` and allocating all
/// scratch buffers in `alloc`.
pub fn hash_type_schema<F: SchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    root: PTy,
    alloc: Alloc<'_>,
) -> Result<[u8; 32], SchemaHashError> {
    with alloc = alloc {
        hash_type_schema_inner(facts, tys, root)
    }
}

fn hash_type_schema_inner<F: SchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    root: PTy,
) -> Result<[u8; 32], SchemaHashError> using alloc: Alloc<'_> {
    let mut h = Hasher::new(SCHEMA_DOMAIN);
    let mut work = guard(Vec::new(), alloc);
    let mut active_adts = guard(Vec::new(), alloc);
    let mut path_buf = guard(String::new(), alloc);
    let mut record_buf = guard(Vec::new(), alloc);
    let mut steps: usize = 0;

    try_push(&mut work.0, Work::VisitTy(root))?;

    while let Some(item) = work.0.pop() {
        if !matches!(item, Work::EndAdt) {
            steps = steps.saturating_add(1);
            if steps > MAX_TY_WALK {
                return Err(SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK });
            }
        }

        // Each active ADT owns exactly one uncharged EndAdt marker.
        // Reserve the budget of queued siblings before expanding this node.
        let committed = steps + work.0.len().saturating_sub(active_adts.0.len());
        match item {
            Work::EndAdt => {
                let _ = active_adts.0.pop();
                h.update(&[TAG_END_ADT]);
            }
            Work::VisitRecordField { name, ty } => {
                h.update(&[TAG_RECORD_FIELD]);
                h.update(&name.0.to_le_bytes());
                try_push(&mut work.0, Work::VisitTy(ty))?;
            }
            Work::VisitVariant { adt, args, variant } => {
                let arg_slice = tys.list(args).map_err(|cause| SchemaHashError::TypeList {
                    cause,
                    what: "ADT generic argument list past type table",
                })?;
                let vinfo = facts.variant_info(adt, arg_slice, variant)?;
                h.update(&[TAG_VARIANT]);
                h.update(&vinfo.name.0.to_le_bytes());
                h.update(&[ctor_tag(vinfo.ctor)]);
                match vinfo.discriminant {
                    None => {
                        h.update(&[0]);
                    }
                    Some(discr) => {
                        h.update(&[1]);
                        h.update(&discr.to_le_bytes());
                    }
                }
                h.update(&u64::from(vinfo.field_count).to_le_bytes());

                let field_count = usize::try_from(vinfo.field_count)
                    .map_err(|_| SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK })?;
                check_budget(field_count, committed)?;
                work.0.try_reserve(field_count).map_err(SchemaHashError::Alloc)?;
                for field in (0..vinfo.field_count).rev() {
                    try_push(&mut work.0, Work::VisitField { adt, args, variant, field })?;
                }
            }
            Work::VisitField { adt, args, variant, field } => {
                let arg_slice = tys.list(args).map_err(|cause| SchemaHashError::TypeList {
                    cause,
                    what: "ADT generic argument list past type table",
                })?;
                let finfo = facts.field_info(adt, arg_slice, variant, field)?;
                h.update(&[TAG_ADT_FIELD]);
                h.update(&finfo.name.0.to_le_bytes());
                match finfo.offset {
                    None => {
                        h.update(&[0]);
                    }
                    Some(offset) => {
                        h.update(&[1]);
                        h.update(&offset.to_le_bytes());
                    }
                }
                try_push(&mut work.0, Work::VisitTy(finfo.ty))?;
            }
            Work::VisitTy(ty) => {
                let node = tys.get(ty).copied().ok_or(SchemaHashError::FactsFailed {
                    what: "type handle past type table",
                })?;
                match node {
                    PNode::Bool => {
                        h.update(&[TAG_BOOL]);
                    }
                    PNode::Char => {
                        h.update(&[TAG_CHAR]);
                    }
                    PNode::Int(i) => {
                        h.update(&[TAG_INT, int_tag(i)]);
                    }
                    PNode::Uint(u) => {
                        h.update(&[TAG_UINT, uint_tag(u)]);
                    }
                    PNode::Float(f) => {
                        h.update(&[TAG_FLOAT, float_tag(f)]);
                    }
                    PNode::Str => {
                        h.update(&[TAG_STR]);
                    }
                    PNode::Never => {
                        h.update(&[TAG_NEVER]);
                    }
                    PNode::Tuple(list) => {
                        let elems = tys.list(list).map_err(|cause| SchemaHashError::TypeList {
                            cause,
                            what: "tuple element list past type table",
                        })?;
                        h.update(&[TAG_TUPLE]);
                        h.update(&u64_len(elems.len())?.to_le_bytes());
                        check_budget(elems.len(), committed)?;
                        work.0.try_reserve(elems.len()).map_err(SchemaHashError::Alloc)?;
                        for &elem in elems.iter().rev() {
                            try_push(&mut work.0, Work::VisitTy(elem))?;
                        }
                    }
                    PNode::Record(schema, list) => {
                        let field_tys = tys.list(list).map_err(|cause| SchemaHashError::TypeList {
                            cause,
                            what: "structural record field list past type table",
                        })?;
                        h.update(&[TAG_RECORD]);
                        h.update(&u64_len(field_tys.len())?.to_le_bytes());
                        if !field_tys.is_empty() {
                            let names = facts.record_fields(schema, tys)?;
                            if names.len() != field_tys.len() {
                                return Err(SchemaHashError::FactsFailed {
                                    what: "structural record field name count does not match field type count",
                                });
                            }
                            check_budget(field_tys.len(), committed)?;
                            record_buf.0.clear();
                            record_buf.0
                                .try_reserve(field_tys.len())
                                .map_err(SchemaHashError::Alloc)?;
                            for (&name, &fty) in names.iter().zip(field_tys.iter()) {
                                try_push(&mut record_buf.0, (name, fty))?;
                            }
                            record_buf.0.sort_unstable_by_key(|&(name, _)| name);
                            work.0.try_reserve(record_buf.0.len())
                                .map_err(SchemaHashError::Alloc)?;
                            for &(name, fty) in record_buf.0.iter().rev() {
                                try_push(&mut work.0, Work::VisitRecordField { name, ty: fty })?;
                            }
                        }
                    }
                    PNode::Union(list) => {
                        let members = tys.list(list).map_err(|cause| SchemaHashError::TypeList {
                            cause,
                            what: "structural union member list past type table",
                        })?;
                        h.update(&[TAG_STRUCTURAL_UNION]);
                        h.update(&u64_len(members.len())?.to_le_bytes());
                        check_budget(members.len(), committed)?;
                        work.0.try_reserve(members.len()).map_err(SchemaHashError::Alloc)?;
                        for &member in members.iter().rev() {
                            try_push(&mut work.0, Work::VisitTy(member))?;
                        }
                    }
                    PNode::Array(elem, len) => {
                        let n = facts.eval_const_len(len, tys)?;
                        h.update(&[TAG_ARRAY]);
                        h.update(&n.to_le_bytes());
                        try_push(&mut work.0, Work::VisitTy(elem))?;
                    }
                    PNode::Slice(elem) => {
                        h.update(&[TAG_SLICE]);
                        try_push(&mut work.0, Work::VisitTy(elem))?;
                    }
                    PNode::Pat(base, ranges) => {
                        let items = tys.list(ranges).map_err(|cause| SchemaHashError::TypeList {
                            cause,
                            what: "pattern type range list past type table",
                        })?;
                        h.update(&[TAG_PAT]);
                        check_budget(items.len(), committed)?;
                        steps += items.len();
                        if let Some((_, members)) = items.split_first().filter(|(ty, _)| {
                            matches!(tys.get(**ty), Some(PNode::Never))
                        }) {
                            if members.is_empty() {
                                return Err(SchemaHashError::FactsFailed {
                                    what: "const-set pattern type has no members",
                                });
                            }
                            h.update(&[PAT_KIND_CONST_SET]);
                            h.update(&u64_len(members.len())?.to_le_bytes());
                            for &member in members {
                                let PNode::ConstValue { ty: mty, bits } =
                                    tys.get(member).copied().ok_or(SchemaHashError::FactsFailed {
                                        what: "const-set pattern member past type table",
                                    })?
                                else {
                                    return Err(SchemaHashError::FactsFailed {
                                        what: "const-set pattern member is not a const value",
                                    });
                                };
                                if !matches!(tys.get(mty), Some(PNode::Uint(UintTy::U128))) {
                                    return Err(SchemaHashError::FactsFailed {
                                        what: "const-set pattern member is not a `u128` digest",
                                    });
                                }
                                h.update(&bits.to_le_bytes());
                            }
                        } else {
                            let pairs = items.chunks_exact(2);
                            if items.is_empty() || !pairs.remainder().is_empty() {
                                return Err(SchemaHashError::FactsFailed {
                                    what: "pattern type range list is empty or has odd length",
                                });
                            }
                            h.update(&[PAT_KIND_RANGES]);
                            h.update(&u64_len(pairs.len())?.to_le_bytes());
                            for pair in pairs {
                                for &bound in pair {
                                    let PNode::ConstValue { ty: bty, bits } = tys
                                        .get(bound)
                                        .copied()
                                        .ok_or(SchemaHashError::FactsFailed {
                                            what: "pattern range bound past type table",
                                        })?
                                    else {
                                        return Err(SchemaHashError::FactsFailed {
                                            what: "pattern range bound is not a const value",
                                        });
                                    };
                                    if tys.get(bty).is_none() {
                                        return Err(SchemaHashError::FactsFailed {
                                            what: "pattern range bound type past type table",
                                        });
                                    }
                                    h.update(&bits.to_le_bytes());
                                }
                            }
                        }
                        try_push(&mut work.0, Work::VisitTy(base))?;
                    }
                    PNode::ConstValue { ty: cty, bits } => {
                        h.update(&[TAG_CONST_VALUE]);
                        h.update(&bits.to_le_bytes());
                        try_push(&mut work.0, Work::VisitTy(cty))?;
                    }
                    PNode::Adt(adt, args_list) => {
                        if active_adts.0.iter().any(|&active| active == ty) {
                            return Err(SchemaHashError::CycleDetected { adt });
                        }
                        let arg_slice =
                            tys.list(args_list).map_err(|cause| SchemaHashError::TypeList {
                                cause,
                                what: "ADT generic argument list past type table",
                            })?;
                        let info = facts.adt_info(adt, arg_slice)?;

                        path_buf.0.clear();
                        let mut path_result = Ok(());
                        facts.item_path(adt, &mut |piece| {
                            if path_result.is_ok() {
                                path_result = with alloc = alloc { path_buf.0.try_push_str(piece) };
                            }
                        })?;
                        path_result.map_err(SchemaHashError::Alloc)?;

                        h.update(&[TAG_ADT, adt_kind_tag(info.kind)]);
                        hash_repr(&mut h, info.repr);
                        h.part(path_buf.0.as_bytes());
                        h.update(&u64_len(arg_slice.len())?.to_le_bytes());
                        h.update(&u64::from(info.variant_count).to_le_bytes());

                        let variant_count = usize::try_from(info.variant_count).map_err(|_| {
                            SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK }
                        })?;
                        let pending = arg_slice.len().checked_add(variant_count).ok_or(
                            SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK },
                        )?;
                        check_budget(pending, committed)?;

                        try_push(&mut active_adts.0, ty)?;
                        work.0.try_reserve(pending.saturating_add(1))
                            .map_err(SchemaHashError::Alloc)?;
                        try_push(&mut work.0, Work::EndAdt)?;
                        for variant in (0..info.variant_count).rev() {
                            try_push(
                                &mut work.0,
                                Work::VisitVariant { adt, args: args_list, variant },
                            )?;
                        }
                        for &arg in arg_slice.iter().rev() {
                            try_push(&mut work.0, Work::VisitTy(arg))?;
                        }
                    }
                    // Non-persistable or non-ground types: refused explicitly by name (Rule 3).
                    PNode::Ref(_, _) | PNode::OutRef(_) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "reference (`&T` / `&mut T` / `&out T`) cannot appear in a persisted schema",
                        });
                    }
                    PNode::Ptr(_, _) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "raw pointer (`*const T` / `*mut T`) cannot appear in a persisted schema",
                        });
                    }
                    PNode::FnDef(_, _) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "function item type cannot appear in a persisted schema",
                        });
                    }
                    PNode::FnPtr(_, _) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "function pointer (`fn(..)`) cannot appear in a persisted schema",
                        });
                    }
                    PNode::Closure { .. } => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "closure type cannot appear in a persisted schema",
                        });
                    }
                    PNode::Future(_, _, _) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "async future type cannot appear in a persisted schema",
                        });
                    }
                    PNode::Coroutine { .. } => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "coroutine type cannot appear in a persisted schema",
                        });
                    }
                    PNode::Param(_) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "unresolved generic type parameter in persisted schema",
                        });
                    }
                    PNode::ConstParam(_) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "unresolved const generic parameter in persisted schema",
                        });
                    }
                    PNode::Alias { .. } => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "unnormalized associated type projection in persisted schema",
                        });
                    }
                    PNode::Opaque(_, _) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "unrevealed opaque `impl Trait` type in persisted schema",
                        });
                    }
                    PNode::Infer => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "unresolved inference variable (`_`) in persisted schema",
                        });
                    }
                    PNode::Error => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "error type in persisted schema",
                        });
                    }
                    PNode::Dynamic(_) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "trait object (`dyn Trait`) cannot appear in a persisted schema",
                        });
                    }
                    PNode::ExTrait(_, _) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "existential trait predicate outside `dyn` in persisted schema",
                        });
                    }
                    PNode::ExProj { .. } => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "existential projection predicate outside `dyn` in persisted schema",
                        });
                    }
                    PNode::ExAuto(_) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "existential auto-trait predicate outside `dyn` in persisted schema",
                        });
                    }
                    PNode::Foreign(_) => {
                        return Err(SchemaHashError::UnsupportedType {
                            what: "extern foreign type cannot appear in a persisted schema",
                        });
                    }
                }
            }
        }
    }

    Ok(h.finish().0)
}

fn check_budget(pending: usize, steps: usize) -> Result<(), SchemaHashError> {
    if pending > MAX_TY_WALK.saturating_sub(steps) {
        return Err(SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK });
    }
    Ok(())
}

fn try_push<T>(vec: &mut Vec<T>, #[blaze::consumes] value: T) -> Result<(), SchemaHashError> using alloc: Alloc<'_> {
    vec.try_push(value).map_err(|err| SchemaHashError::Alloc(err.why))
}

pub(super) fn u64_len(len: usize) -> Result<u64, SchemaHashError> {
    u64::try_from(len).map_err(|_| SchemaHashError::FactsFailed {
        what: "collection length exceeds u64",
    })
}

fn hash_repr(h: &mut Hasher, repr: ReprAttrs) {
    h.update(&[
        u8::from(repr.c),
        u8::from(repr.transparent),
        u8::from(repr.simd),
        u8::from(repr.hide_niche),
        u8::from(repr.soa),
    ]);
    match repr.wire_version {
        None => {
            h.update(&[0]);
        }
        Some(v) => {
            let [lo, hi] = v.to_le_bytes();
            h.update(&[1, lo, hi]);
        }
    }
    match repr.packed {
        None => {
            h.update(&[0]);
        }
        Some(align_log2) => {
            h.update(&[1, align_log2]);
        }
    }
    match repr.align {
        None => {
            h.update(&[0]);
        }
        Some(align_log2) => {
            h.update(&[1, align_log2]);
        }
    }
    match repr.int {
        None => {
            h.update(&[0]);
        }
        Some(IntRepr::Signed(i)) => {
            h.update(&[1, int_tag(i)]);
        }
        Some(IntRepr::Unsigned(u)) => {
            h.update(&[2, uint_tag(u)]);
        }
    }
}

const fn int_tag(i: IntTy) -> u8 {
    i.code_u8()
}

const fn uint_tag(u: UintTy) -> u8 {
    u.code_u8()
}

const fn float_tag(f: FloatTy) -> u8 {
    match f {
        FloatTy::F16 => 0,
        FloatTy::F32 => 1,
        FloatTy::F64 => 2,
        FloatTy::F128 => 3,
    }
}

const fn adt_kind_tag(kind: AdtKind) -> u8 {
    match kind {
        AdtKind::Struct => 0,
        AdtKind::Enum => 1,
        AdtKind::Union => 2,
    }
}

const fn ctor_tag(ctor: CtorKind) -> u8 {
    match ctor {
        CtorKind::Braces => 0,
        CtorKind::Tuple => 1,
        CtorKind::Unit => 2,
    }
}

#[cfg(test)]
mod tests {
    use core::cell::RefCell;

    use blaze_own::{Alloc, Erased, Inline, cap::Vec};
    use crate::guarded::{Guarded, guard};
    use blaze_typeck::{
        AdtKind, CtorKind, FnPtrHeader, IntTy, ItemKey, List, Mutbl, Name, PNode, PTy, PTys,
        PortableTys, RecordSchema, UintTy,
    };

    use super::{
        AdtSchemaInfo, FieldSchemaInfo, MAX_TY_WALK, SCHEMA_DOMAIN, SchemaFacts, SchemaHashError,
        VariantSchemaInfo, hash_type_schema,
    };
    use crate::layout::{IntRepr, ReprAttrs};

    const STRUCT_A: ItemKey = ItemKey(0x1001);
    const STRUCT_INNER: ItemKey = ItemKey(0x1002);
    const STRUCT_OUTER: ItemKey = ItemKey(0x1003);
    const ENUM_E: ItemKey = ItemKey(0x2001);
    const OPTION_K: ItemKey = ItemKey(0x2002);
    const NODE_K: ItemKey = ItemKey(0x3001);
    const HUGE_K: ItemKey = ItemKey(0x3002);
    const TRAIT_K: ItemKey = ItemKey(0x4001);
    const FN_OWNER: ItemKey = ItemKey(0x4002);
    const OPAQUE_K: ItemKey = ItemKey(0x4003);
    const FOREIGN_K: ItemKey = ItemKey(0x4004);

    #[track_caller]
    fn ok<T, E: core::fmt::Debug>(#[blaze::consumes] result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        }
    }

    fn append<T>(items: &mut Guarded<'_, Vec<T>>, #[blaze::consumes] value: T) {
        with alloc = items.1 {
            items.0.push(value);
        }
    }

    struct MockVariant<'a> {
        name: &'static str,
        ctor: CtorKind,
        discriminant: Option<i128>,
        fields: Guarded<'a, Vec<FieldSchemaInfo>>,
    }

    struct MockAdt<'a> {
        key: ItemKey,
        path_pieces: &'static [&'static str],
        kind: AdtKind,
        repr: ReprAttrs,
        /// Optional override for `variant_count` (used to test adversarial counts).
        variant_count_override: Option<u32>,
        variants: Guarded<'a, Vec<MockVariant<'a>>>,
    }

    struct MockFacts<'a> {
        adts: Guarded<'a, Vec<MockAdt<'a>>>,
        reads: RefCell<Guarded<'a, Vec<ItemKey>>>,
        record_override: Option<(RecordSchema, [Name; 2])>,
    }

    impl<'a> MockFacts<'a> {
        fn new(alloc: Alloc<'a>) -> Self {
            Self {
                adts: guard(Vec::new(), alloc),
                reads: RefCell::new(guard(Vec::new(), alloc)),
                record_override: None,
            }
        }

        fn push_struct(
            &mut self,
            key: ItemKey,
            path_pieces: &'static [&'static str],
            repr: ReprAttrs,
            fields: &[(&'static str, Option<u64>, PTy)],
            alloc: Alloc<'a>,
        ) {
            let mut fvec = guard(Vec::new(), alloc);
            for &(name, offset, ty) in fields {
                append(&mut fvec, FieldSchemaInfo { name: Name::of(name), offset, ty });
            }
            let mut vvec = guard(Vec::new(), alloc);
            append(&mut vvec, MockVariant {
                name: "",
                ctor: CtorKind::Braces,
                discriminant: None,
                fields: fvec,
            });
            append(&mut self.adts, MockAdt {
                key,
                path_pieces,
                kind: AdtKind::Struct,
                repr,
                variant_count_override: None,
                variants: vvec,
            });
        }

        fn push_enum(
            &mut self,
            key: ItemKey,
            path_pieces: &'static [&'static str],
            repr: ReprAttrs,
            variants: Guarded<'a, Vec<MockVariant<'a>>>,
        ) {
            append(&mut self.adts, MockAdt {
                key,
                path_pieces,
                kind: AdtKind::Enum,
                repr,
                variant_count_override: None,
                variants,
            });
        }

        fn find(&self, key: ItemKey) -> Result<&MockAdt<'a>, SchemaHashError> {
            self.adts.0
                .iter()
                .find(|a| a.key == key)
                .ok_or(SchemaHashError::FactsFailed { what: "unknown mock ADT" })
        }
    }

    impl SchemaFacts for MockFacts<'_> {
        fn adt_info(&self, adt: ItemKey, _args: &[PTy]) -> Result<AdtSchemaInfo, SchemaHashError> {
            let entry = self.find(adt)?;
            append(&mut *self.reads.borrow_mut(), adt);
            let variant_count = match entry.variant_count_override {
                Some(n) => n,
                None => u32::try_from(entry.variants.0.len())
                    .map_err(|_| SchemaHashError::FactsFailed { what: "variant count overflow" })?,
            };
            Ok(AdtSchemaInfo { kind: entry.kind, repr: entry.repr, variant_count })
        }

        fn item_path(
            &self,
            adt: ItemKey,
            out: &mut dyn FnMut(&str),
        ) -> Result<(), SchemaHashError> {
            let entry = self.find(adt)?;
            for &piece in entry.path_pieces {
                out(piece);
            }
            Ok(())
        }

        fn variant_info(
            &self,
            adt: ItemKey,
            _args: &[PTy],
            variant: u32,
        ) -> Result<VariantSchemaInfo, SchemaHashError> {
            let entry = self.find(adt)?;
            let idx = usize::try_from(variant)
                .map_err(|_| SchemaHashError::FactsFailed { what: "variant index overflow" })?;
            let v = entry
                .variants.0
                .get(idx)
                .ok_or(SchemaHashError::FactsFailed { what: "variant out of range" })?;
            let field_count = u32::try_from(v.fields.0.len())
                .map_err(|_| SchemaHashError::FactsFailed { what: "field count overflow" })?;
            Ok(VariantSchemaInfo {
                name: Name::of(v.name),
                ctor: v.ctor,
                discriminant: v.discriminant,
                field_count,
            })
        }

        fn field_info(
            &self,
            adt: ItemKey,
            args: &[PTy],
            variant: u32,
            field: u32,
        ) -> Result<FieldSchemaInfo, SchemaHashError> {
            let entry = self.find(adt)?;
            let v_idx = usize::try_from(variant)
                .map_err(|_| SchemaHashError::FactsFailed { what: "variant index overflow" })?;
            let f_idx = usize::try_from(field)
                .map_err(|_| SchemaHashError::FactsFailed { what: "field index overflow" })?;
            let v = entry
                .variants.0
                .get(v_idx)
                .ok_or(SchemaHashError::FactsFailed { what: "variant out of range" })?;
            let mut info = *v
                .fields.0
                .get(f_idx)
                .ok_or(SchemaHashError::FactsFailed { what: "field out of range" })?;
            // Support generic Option<T> mock by substituting arg 0 when present.
            if adt == OPTION_K && variant == 1 && field == 0 {
                if let Some(&arg0) = args.first() {
                    info.ty = arg0;
                }
            }
            Ok(info)
        }

        fn record_fields<'b>(
            &'b self,
            schema: RecordSchema,
            tys: PTys<'b>,
        ) -> Result<&'b [Name], SchemaHashError> {
            if let Some((s, names)) = &self.record_override {
                if *s == schema {
                    return Ok(names.as_slice());
                }
            }
            if schema == RecordSchema::EMPTY {
                return Ok(&[]);
            }
            tys.record_names(schema).ok_or(SchemaHashError::FactsFailed {
                what: "structural record has no registered field names",
            })
        }
    }

    #[test]
    fn comptime_schema_tracks_the_call_and_nested_user_fields() {
        use blaze_ids::ContentId;
        use blaze_typeck::typed_body::comptime_type::{
            ComptimeTypeDef, ComptimeTypeKey, SynthEnumDef, SynthRepr, SynthVariant,
            SynthVariantFields,
        };
        use crate::comptime_type::{ComptimeSchemaFacts, ComptimeTypes};

        let alloc = blaze_own::testing::heap().alloc();
        let hash = |argument, noise, width| {
            let mut base = PortableTys::new_in(alloc);
            if noise {
                if let Err(err) = base.intern(PNode::Bool) {
                    panic!("unrelated type: {err:?}");
                }
            }
            let word = match base.intern(PNode::Uint(width)) {
                Ok(value) => value,
                Err(err) => panic!("word: {err:?}"),
            };
            let payload = match base.intern(PNode::Adt(STRUCT_A, List::EMPTY)) {
                Ok(value) => value,
                Err(err) => panic!("payload: {err:?}"),
            };
            let mut inner = MockFacts::new(alloc);
            inner.push_struct(STRUCT_A, &["app::A"], ReprAttrs::RUST, &[("x", Some(0), word)], alloc);

            let key = ComptimeTypeKey {
                def_id: ContentId([1; 32]),
                comptime_args_digest: [argument; 32],
            };
            let def = ComptimeTypeDef::Enum(SynthEnumDef {
                repr: SynthRepr::U8,
                variants: &[SynthVariant {
                    name: "Some",
                    discriminant: 7,
                    fields: SynthVariantFields::Tuple(&[ContentId([2; 32])]),
                }],
            });
            let mut types = guard(
                ComptimeTypes::new(base.view(), &|key| key == STRUCT_A),
                alloc,
            );
            let reg = with alloc = alloc {
                match types.0.intern(key, def, |_| Some(payload)) {
                    Ok(value) => value,
                    Err(err) => panic!("synthesized enum: {err:?}"),
                }
            };
            let mut ground = match PortableTys::over(&base, alloc) {
                Ok(value) => value,
                Err(err) => panic!("ground table: {err:?}"),
            };
            let root = match ground.intern(PNode::Adt(reg.item, List::EMPTY)) {
                Ok(value) => value,
                Err(err) => panic!("root: {err:?}"),
            };
            let facts = ComptimeSchemaFacts::new(&inner, &types.0);
            let digest = match hash_type_schema(&facts, ground.view(), root, alloc) {
                Ok(value) => value,
                Err(err) => panic!("schema: {err:?}"),
            };
            assert_eq!(inner.reads.borrow().0.as_slice(), &[STRUCT_A]);
            digest
        };

        let first = hash(3, false, UintTy::U8);
        assert_eq!(first, hash(3, true, UintTy::U8));
        assert_ne!(first, hash(4, false, UintTy::U8));
        assert_ne!(first, hash(3, false, UintTy::U32));
    }

    #[test]
    fn domain_is_distinct_type_schema_domain() {
        assert_eq!(SCHEMA_DOMAIN, "blaze-build type schema 1");
    }

    #[test]
    fn deterministic_across_runs_and_independent_of_interner_indices() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Table 1: intern target types directly.
        let mut g1 = PortableTys::new_in(alloc);
        let u32_1 = ok(g1.intern(PNode::Uint(UintTy::U32)));
        let u8_1 = ok(g1.intern(PNode::Uint(UintTy::U8)));
        let arr_1 = ok(g1.array_n(u8_1, 4));
        let s_1 = ok(g1.intern(PNode::Adt(STRUCT_A, List::EMPTY)));

        let mut f1 = MockFacts::new(alloc);
        f1.push_struct(
            STRUCT_A,
            &["app::model::User"],
            ReprAttrs::RUST,
            &[("id", Some(0), u32_1), ("tag", Some(4), arr_1)],
            alloc,
        );

        let h1a = ok(hash_type_schema(&f1, g1.view(), s_1, alloc));
        let h1b = ok(hash_type_schema(&f1, g1.view(), s_1, alloc));
        assert_eq!(h1a, h1b);
        assert_eq!(f1.reads.borrow().0.as_slice(), &[STRUCT_A, STRUCT_A]);

        // Table 2: intern unrelated noise first so every PTy index differs, and stream path in 3 pieces.
        let mut g2 = PortableTys::new_in(alloc);
        let _ = ok(g2.intern(PNode::Bool));
        let _ = ok(g2.intern(PNode::Char));
        let _ = ok(g2.intern(PNode::Int(IntTy::I128)));
        let _ = ok(g2.intern(PNode::Str));
        let u8_2 = ok(g2.intern(PNode::Uint(UintTy::U8)));
        let u32_2 = ok(g2.intern(PNode::Uint(UintTy::U32)));
        let arr_2 = ok(g2.array_n(u8_2, 4));
        let s_2 = ok(g2.intern(PNode::Adt(STRUCT_A, List::EMPTY)));
        assert_ne!(s_1, s_2);

        let mut f2 = MockFacts::new(alloc);
        f2.push_struct(
            STRUCT_A,
            &["app", "::model::", "User"],
            ReprAttrs::RUST,
            &[("id", Some(0), u32_2), ("tag", Some(4), arr_2)],
            alloc,
        );

        let h2 = ok(hash_type_schema(&f2, g2.view(), s_2, alloc));
        assert_eq!(h1a, h2);
    }

    #[test]
    fn struct_field_rename_reorder_type_add_remove_and_offset_change_hash() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));
        let i32_t = ok(g.intern(PNode::Int(IntTy::I32)));
        let u8_t = ok(g.intern(PNode::Uint(UintTy::U8)));
        let s_ty = ok(g.intern(PNode::Adt(STRUCT_A, List::EMPTY)));

        let hash_fields = |fields: &[(&'static str, Option<u64>, PTy)]| -> [u8; 32] {
            let mut f = MockFacts::new(alloc);
            f.push_struct(STRUCT_A, &["m::S"], ReprAttrs::RUST, fields, alloc);
            ok(hash_type_schema(&f, g.view(), s_ty, alloc))
        };

        let base = hash_fields(&[("a", Some(0), u32_t), ("b", Some(4), u32_t)]);
        let renamed = hash_fields(&[("x", Some(0), u32_t), ("b", Some(4), u32_t)]);
        let reordered = hash_fields(&[("b", Some(0), u32_t), ("a", Some(4), u32_t)]);
        let type_changed = hash_fields(&[("a", Some(0), i32_t), ("b", Some(4), u32_t)]);
        let added = hash_fields(&[("a", Some(0), u32_t), ("b", Some(4), u32_t), ("c", Some(8), u8_t)]);
        let removed = hash_fields(&[("a", Some(0), u32_t)]);
        let offset_changed = hash_fields(&[("a", Some(0), u32_t), ("b", Some(8), u32_t)]);
        let offset_none = hash_fields(&[("a", None, u32_t), ("b", Some(4), u32_t)]);

        assert_ne!(base, renamed);
        assert_ne!(base, reordered);
        assert_ne!(base, type_changed);
        assert_ne!(base, added);
        assert_ne!(base, removed);
        assert_ne!(base, offset_changed);
        assert_ne!(base, offset_none);
    }

    #[test]
    fn enum_variant_rename_discriminant_and_ctor_change_hash() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let e_ty = ok(g.intern(PNode::Adt(ENUM_E, List::EMPTY)));

        let hash_enum = |v0_name: &'static str,
                         v0_ctor: CtorKind,
                         v0_discr: Option<i128>,
                         v1_discr: Option<i128>|
         -> [u8; 32] {
            let mut f = MockFacts::new(alloc);
            let mut variants = guard(Vec::new(), alloc);
            append(&mut variants, MockVariant {
                name: v0_name,
                ctor: v0_ctor,
                discriminant: v0_discr,
                fields: guard(Vec::new(), alloc),
            });
            append(&mut variants, MockVariant {
                name: "Beta",
                ctor: CtorKind::Unit,
                discriminant: v1_discr,
                fields: guard(Vec::new(), alloc),
            });
            f.push_enum(ENUM_E, &["m::E"], ReprAttrs::RUST, variants);
            ok(hash_type_schema(&f, g.view(), e_ty, alloc))
        };

        let base = hash_enum("Alpha", CtorKind::Unit, Some(0), Some(1));
        let renamed = hash_enum("Gamma", CtorKind::Unit, Some(0), Some(1));
        let discr_changed = hash_enum("Alpha", CtorKind::Unit, Some(1), Some(2));
        let discr_none = hash_enum("Alpha", CtorKind::Unit, None, Some(1));
        let ctor_braces = hash_enum("Alpha", CtorKind::Braces, Some(0), Some(1));

        assert_ne!(base, renamed);
        assert_ne!(base, discr_changed);
        assert_ne!(base, discr_none);
        assert_ne!(base, ctor_braces);
    }

    #[test]
    fn repr_attributes_change_hash() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));
        let s_ty = ok(g.intern(PNode::Adt(STRUCT_A, List::EMPTY)));

        let hash_repr_case = |repr: ReprAttrs| -> [u8; 32] {
            let mut f = MockFacts::new(alloc);
            f.push_struct(STRUCT_A, &["m::S"], repr, &[("x", Some(0), u32_t)], alloc);
            ok(hash_type_schema(&f, g.view(), s_ty, alloc))
        };

        let h_rust = hash_repr_case(ReprAttrs::RUST);
        let h_c = hash_repr_case(ReprAttrs { c: true, ..ReprAttrs::RUST });
        let h_transparent = hash_repr_case(ReprAttrs { transparent: true, ..ReprAttrs::RUST });
        let h_packed = hash_repr_case(ReprAttrs { packed: Some(0), ..ReprAttrs::RUST });
        let h_align16 = hash_repr_case(ReprAttrs { align: Some(4), ..ReprAttrs::RUST });
        let h_u8 = hash_repr_case(ReprAttrs {
            int: Some(IntRepr::Unsigned(UintTy::U8)),
            ..ReprAttrs::RUST
        });
        let h_u16 = hash_repr_case(ReprAttrs {
            int: Some(IntRepr::Unsigned(UintTy::U16)),
            ..ReprAttrs::RUST
        });

        let all = [h_rust, h_c, h_transparent, h_packed, h_align16, h_u8, h_u16];
        for (i, a) in all.iter().enumerate() {
            for (j, b) in all.iter().enumerate().skip(i + 1) {
                assert_ne!(a, b, "repr cases {i} and {j} must hash differently");
            }
        }
    }

    #[test]
    fn nested_struct_field_edit_changes_outer_hash() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));
        let u64_t = ok(g.intern(PNode::Uint(UintTy::U64)));
        let inner_ty = ok(g.intern(PNode::Adt(STRUCT_INNER, List::EMPTY)));
        let outer_ty = ok(g.intern(PNode::Adt(STRUCT_OUTER, List::EMPTY)));

        let hash_outer = |inner_field_ty: PTy| -> [u8; 32] {
            let mut f = MockFacts::new(alloc);
            f.push_struct(STRUCT_INNER, &["m::Inner"], ReprAttrs::RUST, &[("v", Some(0), inner_field_ty)], alloc);
            f.push_struct(STRUCT_OUTER, &["m::Outer"], ReprAttrs::RUST, &[("inner", Some(0), inner_ty)], alloc);
            ok(hash_type_schema(&f, g.view(), outer_ty, alloc))
        };

        assert_ne!(hash_outer(u32_t), hash_outer(u64_t));
    }

    #[test]
    fn arrays_and_slices_distinguished() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u8_t = ok(g.intern(PNode::Uint(UintTy::U8)));
        let arr4 = ok(g.array_n(u8_t, 4));
        let arr8 = ok(g.array_n(u8_t, 8));
        let slice = ok(g.intern(PNode::Slice(u8_t)));
        let facts = MockFacts::new(alloc);

        let h4 = ok(hash_type_schema(&facts, g.view(), arr4, alloc));
        let h8 = ok(hash_type_schema(&facts, g.view(), arr8, alloc));
        let hs = ok(hash_type_schema(&facts, g.view(), slice, alloc));
        assert_ne!(h4, h8);
        assert_ne!(h4, hs);
        assert_ne!(h8, hs);
    }

    #[test]
    fn structural_record_sorts_fields_canonically() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u8_t = ok(g.intern(PNode::Uint(UintTy::U8)));
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));
        let i32_t = ok(g.intern(PNode::Int(IntTy::I32)));

        let na = Name::of("alpha");
        let nb = Name::of("beta");
        let mut sorted = [na, nb];
        sorted.sort_unstable();
        let schema = RecordSchema::of_sorted_names(&sorted);
        ok(g.register_record_schema(schema, &sorted));

        // Types aligned with `sorted` order.
        let sorted_tys = if sorted[0] == na { [u8_t, u32_t] } else { [u32_t, u8_t] };
        let l_sorted = ok(g.intern_list(&sorted_tys));
        let rec_sorted = ok(g.intern(PNode::Record(schema, l_sorted)));

        // Reverse order supplied via `record_fields` override must hash identically.
        let [first, second] = sorted;
        let rev_names = [second, first];
        let rev_schema = RecordSchema(schema.0 ^ 1);
        let l_rev = ok(g.intern_list(&[sorted_tys[1], sorted_tys[0]]));
        let rec_rev = ok(g.intern(PNode::Record(rev_schema, l_rev)));

        let f_default = MockFacts::new(alloc);
        let mut f_rev = MockFacts::new(alloc);
        f_rev.record_override = Some((rev_schema, rev_names));

        let h_sorted = ok(hash_type_schema(&f_default, g.view(), rec_sorted, alloc));
        let h_rev = ok(hash_type_schema(&f_rev, g.view(), rec_rev, alloc));
        assert_eq!(h_sorted, h_rev);

        // Changing a field's type changes the record's hash.
        let diff_tys = if sorted[0] == na { [u8_t, i32_t] } else { [i32_t, u8_t] };
        let l_diff = ok(g.intern_list(&diff_tys));
        let rec_diff = ok(g.intern(PNode::Record(schema, l_diff)));
        let h_diff = ok(hash_type_schema(&f_default, g.view(), rec_diff, alloc));
        assert_ne!(h_sorted, h_diff);
    }

    #[test]
    fn pattern_types_hash_range_bounds_and_const_sets() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));
        let nz1 = ok(g.pattern(u32_t, u32_t, 32, &[(1, u128::from(u32::MAX))]));
        let nz2 = ok(g.pattern(u32_t, u32_t, 32, &[(2, u128::from(u32::MAX))]));
        let set_a = ok(g.pattern_const_set(u32_t, &[10, 20]));
        let set_b = ok(g.pattern_const_set(u32_t, &[10, 30]));
        let facts = MockFacts::new(alloc);

        let h_plain = ok(hash_type_schema(&facts, g.view(), u32_t, alloc));
        let h_nz1 = ok(hash_type_schema(&facts, g.view(), nz1, alloc));
        let h_nz2 = ok(hash_type_schema(&facts, g.view(), nz2, alloc));
        let h_set_a = ok(hash_type_schema(&facts, g.view(), set_a, alloc));
        let h_set_b = ok(hash_type_schema(&facts, g.view(), set_b, alloc));

        assert_ne!(h_plain, h_nz1);
        assert_ne!(h_nz1, h_nz2);
        assert_ne!(h_nz1, h_set_a);
        assert_ne!(h_set_a, h_set_b);
    }

    #[test]
    fn nested_generic_option_and_diamond_dag_succeed_without_false_cycle() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));
        let l_u32 = ok(g.intern_list(&[u32_t]));
        let opt_u32 = ok(g.intern(PNode::Adt(OPTION_K, l_u32)));
        let l_opt = ok(g.intern_list(&[opt_u32]));
        let opt_opt_u32 = ok(g.intern(PNode::Adt(OPTION_K, l_opt)));

        // Diamond: Outer { left: Inner, right: Inner }
        let inner_ty = ok(g.intern(PNode::Adt(STRUCT_INNER, List::EMPTY)));
        let outer_ty = ok(g.intern(PNode::Adt(STRUCT_OUTER, List::EMPTY)));

        let mut facts = MockFacts::new(alloc);
        let mut opt_variants = guard(Vec::new(), alloc);
        append(&mut opt_variants, MockVariant {
            name: "None",
            ctor: CtorKind::Unit,
            discriminant: Some(0),
            fields: guard(Vec::new(), alloc),
        });
        let mut some_fields = guard(Vec::new(), alloc);
        append(&mut some_fields, FieldSchemaInfo { name: Name::of("0"), offset: Some(4), ty: u32_t });
        append(&mut opt_variants, MockVariant {
            name: "Some",
            ctor: CtorKind::Tuple,
            discriminant: Some(1),
            fields: some_fields,
        });
        facts.push_enum(OPTION_K, &["core::option::Option"], ReprAttrs::RUST, opt_variants);
        facts.push_struct(STRUCT_INNER, &["m::Point"], ReprAttrs::RUST, &[("x", Some(0), u32_t)], alloc);
        facts.push_struct(
            STRUCT_OUTER,
            &["m::Segment"],
            ReprAttrs::RUST,
            &[("left", Some(0), inner_ty), ("right", Some(4), inner_ty)],
            alloc,
        );

        let h1 = ok(hash_type_schema(&facts, g.view(), opt_u32, alloc));
        let h2 = ok(hash_type_schema(&facts, g.view(), opt_opt_u32, alloc));
        let h_outer = ok(hash_type_schema(&facts, g.view(), outer_ty, alloc));
        assert_ne!(h1, h2);
        assert_ne!(h_outer, h1);
    }

    #[test]
    fn refuses_non_persistable_types() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let u8_t = ok(g.intern(PNode::Uint(UintTy::U8)));
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));

        let ref_u32 = ok(g.intern(PNode::Ref(Mutbl::Not, u32_t)));
        let mut_ref_u32 = ok(g.intern(PNode::Ref(Mutbl::Mut, u32_t)));
        let ptr_u8 = ok(g.intern(PNode::Ptr(Mutbl::Not, u8_t)));
        let mut_ptr_u8 = ok(g.intern(PNode::Ptr(Mutbl::Mut, u8_t)));
        let closure = ok(g.intern(PNode::Closure { owner: FN_OWNER, ordinal: 0, args: List::EMPTY }));
        let ex_trait = ok(g.intern(PNode::ExTrait(TRAIT_K, List::EMPTY)));
        let dyn_trait = ok(g.dynamic(&[ex_trait]));
        let fn_sig = ok(g.intern_list(&[u32_t, u32_t]));
        let fn_ptr = ok(g.intern(PNode::FnPtr(fn_sig, FnPtrHeader::RUST)));
        let param = ok(g.intern(PNode::Param(0)));
        let const_param = ok(g.intern(PNode::ConstParam(0)));
        let infer = ok(g.intern(PNode::Infer));
        let err_ty = ok(g.intern(PNode::Error));
        let opaque = ok(g.intern(PNode::Opaque(OPAQUE_K, List::EMPTY)));
        let foreign = ok(g.intern(PNode::Foreign(FOREIGN_K)));
        let bad_struct = ok(g.intern(PNode::Adt(STRUCT_A, List::EMPTY)));

        let mut facts = MockFacts::new(alloc);
        facts.push_struct(STRUCT_A, &["m::Bad"], ReprAttrs::RUST, &[("ptr", Some(0), ptr_u8)], alloc);

        for ty in [
            ref_u32,
            mut_ref_u32,
            ptr_u8,
            mut_ptr_u8,
            closure,
            dyn_trait,
            fn_ptr,
            param,
            const_param,
            infer,
            err_ty,
            opaque,
            foreign,
            bad_struct,
        ] {
            let err = match hash_type_schema(&facts, g.view(), ty, alloc) {
                Err(err) => err,
                Ok(hash) => panic!("expected Err, got Ok({hash:?})"),
            };
            assert!(
                matches!(err, SchemaHashError::UnsupportedType { .. }),
                "expected UnsupportedType for {ty:?}, got {err:?}",
            );
        }
    }

    #[test]
    fn detects_recursive_adt_cycle() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let node_ty = ok(g.intern(PNode::Adt(NODE_K, List::EMPTY)));

        let mut facts = MockFacts::new(alloc);
        facts.push_struct(NODE_K, &["m::Node"], ReprAttrs::RUST, &[("next", Some(0), node_ty)], alloc);

        assert_eq!(
            hash_type_schema(&facts, g.view(), node_ty, alloc),
            Err(SchemaHashError::CycleDetected { adt: NODE_K }),
        );
    }

    #[test]
    fn enforces_walk_limit_bound() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        let mut cur = ok(g.intern(PNode::Uint(UintTy::U8)));
        for _ in 0..=MAX_TY_WALK {
            let list = ok(g.intern_list(&[cur]));
            cur = ok(g.intern(PNode::Tuple(list)));
        }
        let facts = MockFacts::new(alloc);
        assert_eq!(
            hash_type_schema(&facts, g.view(), cur, alloc),
            Err(SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK }),
        );

        let base = ok(g.intern(PNode::Uint(UintTy::U8)));
        let bound = ok(g.intern(PNode::ConstValue { ty: base, bits: 0 }));
        let wide = ok(g.intern_list(&[bound; MAX_TY_WALK]));
        let pattern = ok(g.intern(PNode::Pat(base, wide)));
        assert_eq!(
            hash_type_schema(&facts, g.view(), pattern, alloc),
            Err(SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK }),
        );

        // Adversarial ADT reporting u32::MAX variants must fail the budget check before reserving.
        let huge_ty = ok(g.intern(PNode::Adt(HUGE_K, List::EMPTY)));
        let mut adv_facts = MockFacts::new(alloc);
        append(&mut adv_facts.adts, MockAdt {
            key: HUGE_K,
            path_pieces: &["m::Huge"],
            kind: AdtKind::Enum,
            repr: ReprAttrs::RUST,
            variant_count_override: Some(u32::MAX),
            variants: guard(Vec::new(), alloc),
        });
        assert_eq!(
            hash_type_schema(&adv_facts, g.view(), huge_ty, alloc),
            Err(SchemaHashError::WalkLimitExceeded { limit: MAX_TY_WALK }),
        );
    }

    #[test]
    fn returns_alloc_error_when_scratch_allocator_is_exhausted() {
        let heap = blaze_own::testing::heap();
        let g_alloc = heap.alloc();
        let mut g = PortableTys::new_in(g_alloc);
        let u32_t = ok(g.intern(PNode::Uint(UintTy::U32)));
        let facts = MockFacts::new(g_alloc);

        let empty = Inline::<0>::new();
        let erased = Erased::new(&empty);
        assert!(matches!(
            hash_type_schema(&facts, g.view(), u32_t, erased.handle()),
            Err(SchemaHashError::Alloc(blaze_own::AllocFailure::Refused { .. }))
        ));
    }
}
