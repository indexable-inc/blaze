//! The checked body as one record (D163 request R1; typeck.md, "Results: one record in
//! columns"): what a run reads in place of checking the body again (blaze-ladder's
//! front2/program/lazy/typed.rs `TypedRecords::typed`).
//!
//! The record is the columns of a CLEAN check that later passes read: the type table (nodes,
//! list entries and the list rows, so a decode lays every type and list at the index the check
//! gave it), the per-node types, and the sparse tables. It holds no diagnostic, suggestion,
//! stalled goal, finding, undecided place or read list: a record is kept only after a clean
//! check ([`encode`] refuses any other), a finding is a record of its own (rule 81), and the
//! reads are the record's key, not its value (rule 51).
//!
//! The key (decided, rule 21): `typed_key(check, out)`, the check's name AND the body row's
//! `out` digest, never the name alone, so two checks of one name with other answers are two
//! records.
//!
//! A body whose check left stalled goals is decided later (blaze-ladder front2
//! stalled_goals.rs). When every one held on its exact interior (`Decision::Proved`) the body
//! keeps the record a clean check keeps ([`encode_decided`]: no column holds stalled rows, and a
//! run reads none; F18). Any other decision files a diagnostic, a gap or a refusal, and
//! [`encode`] refuses its stalled rows (`NotClean { what: "stalled" }`): the body's
//! `BodyReads::typed_stalled` (front2 tables/task.rs) is set and a run's census counts it.
//!
//! Layout, little-endian, nothing of the machine (rule 25):
//!
//! ```text
//! CHECKED_RECORD_MAGIC | u32 column count | u32 rows per column, in [`Col`] order
//! | each column's rows, fixed width ([`Col::width`]), unused bytes zero
//! ```
//!
//! Every column is a run of fixed-width rows at an offset the header gives, so [`CheckedRecord`]
//! reads a row in place by index (rule 51); [`CheckedRecord::checked_in`] builds the owned
//! [`Checked`] the checker's readers take. A decoded record re-encodes to equal bytes (rule 26),
//! which the suite's `checked_record` tests hold, with planted controls.

use blaze_own::{Alloc, AllocFailure, Soa, Vec, blaze_int::Cast};
use crate::u32_to_usize;

use crate::columns::{
    AdjustKind, CaptureKind, Checked, CoroutineWitness, ResolvedUsingArg, SigFrom, SupertraitOrigin,
    UnionPat, UsingPassMode,
};
use crate::error::CheckError;
use crate::ids::{ExprId, FloatTy, FnPtrHeader, IntTy, ItemKey, LangItem, List, Mutbl, Name, PatId, PathIdx, RecordSchema, ScopeId, UintTy};
use crate::portable::{MAX_OBJECT_PREDS, PNode, PTy, PortableTys, object_pred_key};
use crate::rules::suggest::Suggests;
use crate::selected::{Projected, Selected};
use crate::ty::ClosureKind;
use crate::world::{CtorKind, Def, Needs, Prim, Question, ReadList, Shape};

/// The record's first bytes: its form and version. A record of another version is refused by
/// name ([`CheckedRecordError::Magic`]), never read.
/// 02: closure captures are places (capture_places.rs): the capture rows, the closure kinds and
/// the environment tuples (`closures` column 3) are the places', not the whole bindings'.
/// 03: a selection row names a non-impl source (`Selected` tags 4 to 7: `ParamEnv`,
/// `OpaqueBound`, `ObjectBound`, `Builtin`).
/// 04: the captured places themselves (`capture_places`, `capture_projs`: one row per
/// environment field of each closure the place analysis decided, RFC 2229).
/// 05: a decided async block that suspends is `NeedsSavedLocals` (its interior's captures are
/// its places, rules/closure.rs `analyze_closures`), no longer `NeedsCapturePlaces`; and a
/// borrow of a `repr(packed)` struct's field captures the struct (capture_places.rs
/// `packed_field`).
/// 06: a type node may be an extern type (`PNode::Foreign`, node tag 30).
/// 07: structural record schemas/names, union pattern narrowing (`union_pats`), and union
/// coercion adjustments (`AdjustKind::UnionInject`, `AdjustKind::UnionWiden`).
/// 08: closure `SigFrom::Supertrait` (with `SupertraitOrigin`) and `SigFrom::Clause::output_trait`
/// provenance (`Col::Closures`, row width 65).
/// 09: `Col::BoundsElided` (`Checked::bounds_elided`: statically proven in-bounds index expressions
/// lowered via `StmtKind::Assume` → `Op::Assume`).
/// 10: `Col::CallUsingArgs` (resolved implicit `using` capability arguments) and
/// `Col::LocalRegionOwners` (`T in r` / unique-region owning binding map).
/// 11: `UsingPassMode::Convert { fn_key, reborrow }` in `Col::CallUsingArgs` (row width 33).
/// 12: `Question::ConstCall` (tag 26) for const-check `E0015` and `#[rustc_const_unstable]` gating.
/// 13: 8-byte-aligned header & column offsets (`COL_ALIGN = 8`, zero-verified padding) for direct
/// zero-copy `mmap` slices via [`CheckedRecord::open`].
/// 14: `UsingPassMode::CanonicalDefault { witness_adt, by_ref }` (tags 7..=8) and
/// `UsingPassMode::Unsize { reborrow }` (tags 9..=10) in `Col::CallUsingArgs` (same 33B width).
/// 15: `Question::SameCrate` (tag 27) for the scope of `#[non_exhaustive]`.
/// 16: executable rows use dense runtime-only node and closure identities.
/// 17: tags 12 and 13 in `Col::Adjusts` apply to the error payload of `?`.
pub const CHECKED_RECORD_MAGIC: [u8; 8] = *b"bzchkd17";

/// Alignment of the header end and every column start since `bzchkd13` (zero-padded).
pub const COL_ALIGN: usize = 8;
const COL_MASK: usize = COL_ALIGN - 1;

/// Aligned header length: `magic(8) + cols(4) + counts(4 * COLS.len())` rounded up to `COL_ALIGN`.
pub const HEADER_LEN: usize = (CHECKED_RECORD_MAGIC.len() + 4 + 4 * COLS.len() + COL_MASK) & !COL_MASK;

/// The record's columns, in the order the header and the body lay them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Col {
    TyNodes,
    TyLists,
    TyListRows,
    ExprTy,
    PatTy,
    LocalTy,
    Adjusts,
    Callees,
    ExprDefs,
    ConstArgs,
    PatConstArgs,
    PatDefs,
    Fields,
    Captures,
    Closures,
    Hidden,
    Promoted,
    CoroutineWitnesses,
    Awaited,
    Selected,
    FruFields,
    DefaultFields,
    IndexMut,
    NeedQuestions,
    NeedMissing,
    NeedFirst,
    CapturePlaces,
    CaptureProjs,
    TyRecordSchemas,
    TyRecordNames,
    UnionPats,
    BoundsElided,
    CallUsingArgs,
    LocalRegionOwners,
}

/// Every column, in layout order.
pub const COLS: [Col; 34] = [
    Col::TyNodes,
    Col::TyLists,
    Col::TyListRows,
    Col::ExprTy,
    Col::PatTy,
    Col::LocalTy,
    Col::Adjusts,
    Col::Callees,
    Col::ExprDefs,
    Col::ConstArgs,
    Col::PatConstArgs,
    Col::PatDefs,
    Col::Fields,
    Col::Captures,
    Col::Closures,
    Col::Hidden,
    Col::Promoted,
    Col::CoroutineWitnesses,
    Col::Awaited,
    Col::Selected,
    Col::FruFields,
    Col::DefaultFields,
    Col::IndexMut,
    Col::NeedQuestions,
    Col::NeedMissing,
    Col::NeedFirst,
    Col::CapturePlaces,
    Col::CaptureProjs,
    Col::TyRecordSchemas,
    Col::TyRecordNames,
    Col::UnionPats,
    Col::BoundsElided,
    Col::CallUsingArgs,
    Col::LocalRegionOwners,
];

/// A type node: a tag and at most 36 payload bytes (`ExProj`).
const NODE: usize = 40;
/// A [`Def`]: tag, two sub-bytes, a pad byte, a `u32`, a key.
const DEF: usize = 24;
/// A [`Shape`]: tag, a sub-byte or flag, a `u32` or a key.
const SHAPE: usize = 18;
/// A [`Question`]: tag, a key, a [`Shape`] (`ImplsOf`).
const QUESTION: usize = 1 + 16 + SHAPE;
/// The widest row (`Selected`), the stack buffer a row is written in.
const MOST_WIDTH: usize = 72;

impl Col {
    /// The bytes of one row.
    pub const fn width(self) -> usize {
        match self {
            Col::TyNodes => NODE,
            Col::TyLists => 4,
            Col::TyListRows => 8,
            Col::ExprTy | Col::PatTy | Col::LocalTy | Col::Promoted | Col::IndexMut | Col::BoundsElided => 4,
            Col::Adjusts => 4 + 2 + 4 + 4,
            Col::Callees => 4 + 16 + 8,
            Col::ExprDefs | Col::PatDefs => 4 + DEF,
            Col::ConstArgs | Col::PatConstArgs => 4 + 8,
            Col::Fields => 4 + 4 + 4,
            Col::Captures => 4 + 4 + 1,
            Col::CapturePlaces => 4 + 4 + 4 + 4 + 1 + 4,
            Col::CaptureProjs => 1 + 4 + 4 + 4,
            Col::Closures => 4 + 1 + 4 + 5 + 51,
            Col::Hidden => 16 + 4,
            Col::CoroutineWitnesses => 4 + 1,
            Col::Awaited => 4 + 4,
            Col::Selected => 4 + 4 + 16 + 9 + 8 + 1 + 25,
            Col::FruFields => 4 + 4 + 4,
            Col::DefaultFields => 4 + 4 + 16,
            Col::NeedQuestions | Col::NeedMissing | Col::NeedFirst => QUESTION,
            Col::TyRecordSchemas => 8 + 8,
            Col::TyRecordNames => 8,
            Col::UnionPats => 4 + 1 + 4,
            Col::CallUsingArgs => 4 + 4 + 4 + 1 + 4 + 16,
            Col::LocalRegionOwners => 4 + 4,
        }
    }

    /// The column's name, as errors print it (`Checked`'s field it holds).
    pub const fn name(self) -> &'static str {
        match self {
            Col::TyNodes => "types.nodes",
            Col::TyLists => "types.lists",
            Col::TyListRows => "types.list_rows",
            Col::ExprTy => "expr_ty",
            Col::PatTy => "pat_ty",
            Col::LocalTy => "local_ty",
            Col::Adjusts => "adjusts",
            Col::Callees => "callees",
            Col::ExprDefs => "expr_defs",
            Col::ConstArgs => "const_args",
            Col::PatConstArgs => "pat_const_args",
            Col::PatDefs => "pat_defs",
            Col::Fields => "fields",
            Col::Captures => "captures",
            Col::CapturePlaces => "capture_places",
            Col::CaptureProjs => "capture_projs",
            Col::Closures => "closures",
            Col::Hidden => "hidden",
            Col::Promoted => "promoted",
            Col::CoroutineWitnesses => "coroutine_witnesses",
            Col::Awaited => "awaited",
            Col::Selected => "selected",
            Col::FruFields => "fru_fields",
            Col::DefaultFields => "default_fields",
            Col::IndexMut => "index_mut",
            Col::NeedQuestions => "needs.questions",
            Col::NeedMissing => "needs.missing",
            Col::NeedFirst => "needs.first",
            Col::TyRecordSchemas => "types.record_schemas",
            Col::TyRecordNames => "types.record_names",
            Col::UnionPats => "union_pats",
            Col::BoundsElided => "bounds_elided",
            Col::CallUsingArgs => "call_using_args",
            Col::LocalRegionOwners => "local_region_owners",
        }
    }

    const fn at(self) -> usize {
        match self {
            Col::TyNodes => 0,
            Col::TyLists => 1,
            Col::TyListRows => 2,
            Col::ExprTy => 3,
            Col::PatTy => 4,
            Col::LocalTy => 5,
            Col::Adjusts => 6,
            Col::Callees => 7,
            Col::ExprDefs => 8,
            Col::ConstArgs => 9,
            Col::PatConstArgs => 10,
            Col::PatDefs => 11,
            Col::Fields => 12,
            Col::Captures => 13,
            Col::Closures => 14,
            Col::Hidden => 15,
            Col::Promoted => 16,
            Col::CoroutineWitnesses => 17,
            Col::Awaited => 18,
            Col::Selected => 19,
            Col::FruFields => 20,
            Col::DefaultFields => 21,
            Col::IndexMut => 22,
            Col::NeedQuestions => 23,
            Col::NeedMissing => 24,
            Col::NeedFirst => 25,
            Col::CapturePlaces => 26,
            Col::CaptureProjs => 27,
            Col::TyRecordSchemas => 28,
            Col::TyRecordNames => 29,
            Col::UnionPats => 30,
            Col::BoundsElided => 31,
            Col::CallUsingArgs => 32,
            Col::LocalRegionOwners => 33,
        }
    }
}

#[cfg(test)]
#[test]
fn column_indices_follow_wire_order() {
    for (index, col) in COLS.into_iter().enumerate() {
        assert_eq!(col.at(), index);
    }
}

/// Why a checked body was not written as a record, or a record not read: each names the
/// column and row (rule 19), under the record's rule (rule 26: a record round-trips or is
/// refused).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckedRecordError {
    /// The check was not clean: a record is kept only of a body with no diagnostic, stalled
    /// goal or undecided place (`what` names which column was not empty).
    NotClean { what: &'static str, rows: u32 },
    /// A column exceeds the row count or record size limit.
    TooBig { column: &'static str },
    /// A column count or byte offset cannot be represented at the required width.
    Narrowed { column: &'static str, cause: blaze_own::blaze_int::Narrowed },
    /// A checked column or output buffer could not be allocated.
    Allocation { column: &'static str, cause: AllocFailure },
    /// A row's payload past its width: the encoder's own bug.
    Width { column: &'static str, row: u32 },
    /// The bytes do not start with [`CHECKED_RECORD_MAGIC`].
    Magic,
    /// The header names a different column count than this version.
    Columns { have: u32 },
    /// The bytes are `have` long where the header's columns need `need`.
    Length { need: u64, have: u64 },
    /// A tag (or a sub-byte, a flag) no value of the column's type has.
    Tag { column: &'static str, row: u32, tag: u8 },
    /// A type id at or past the type table's length, or a node's child not before it.
    TypeOrder { column: &'static str, row: u32, ty: u32 },
    /// A list outside the type table's list entries.
    ListOutside { column: &'static str, row: u32, start: u32, len: u32 },
    /// The list rows do not cover the list entries in order: row `row` starts at `start`
    /// where the rows before it end at `expected`.
    ListRows { row: u32, start: u32, expected: u32 },
    /// The row has a noncanonical payload, index, or sort order.
    NotCanonical { column: &'static str, row: u32 },
    /// The type table refused a node or list.
    Types(CheckError),
}

impl core::fmt::Display for CheckedRecordError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        const AT: &str = "checked-body record (blaze-typeck checked_record.rs, rule 26)";
        match *self {
            CheckedRecordError::NotClean { what, rows } => write!(f, "{AT}: the check is not clean ({rows} rows of `{what}`): no record is kept of it"),
            CheckedRecordError::TooBig { column } => write!(f, "{AT}: column `{column}` exceeds the row count or record size limit"),
            CheckedRecordError::Narrowed { column, cause } => write!(f, "{AT}: column `{column}`: {cause}"),
            CheckedRecordError::Allocation { column, cause } => write!(f, "{AT}: could not allocate `{column}`: {cause}"),
            CheckedRecordError::Width { column, row } => write!(f, "{AT}: row {row} of `{column}` is wider than its column"),
            CheckedRecordError::Magic => write!(f, "{AT}: the bytes are not a checked-body record of this version"),
            CheckedRecordError::Columns { have } => write!(f, "{AT}: the header names {have} columns, this version {}", COLS.len()),
            CheckedRecordError::Length { need, have } => write!(f, "{AT}: {have} bytes where the header's columns need {need}"),
            CheckedRecordError::Tag { column, row, tag } => write!(f, "{AT}: row {row} of `{column}` has tag {tag}, which no value has"),
            CheckedRecordError::TypeOrder { column, row, ty } => write!(f, "{AT}: row {row} of `{column}` names type {ty}, not in the table before it"),
            CheckedRecordError::ListOutside { column, row, start, len } => {
                write!(f, "{AT}: row {row} of `{column}` names the list {start}+{len}, outside the list entries")
            }
            CheckedRecordError::ListRows { row, start, expected } => write!(f, "{AT}: list row {row} starts at {start}, where the rows before it end at {expected}"),
            CheckedRecordError::NotCanonical { column, row } => write!(f, "{AT}: row {row} of `{column}` is not canonical"),
            CheckedRecordError::Types(e) => write!(f, "{AT}: the type table refused a row: {e:?}"),
        }
    }
}

type E = CheckedRecordError;

fn rows_u32(n: usize, column: &'static str) -> Result<u32, E> {
    blaze_own::blaze_int::len32(n).map_err(|cause| E::Narrowed { column, cause })
}

/// One row being written: a stack buffer, its unused bytes zero.
struct Put {
    buf: [u8; MOST_WIDTH],
    at: usize,
    over: bool,
}

impl Put {
    fn new() -> Put {
        Put { buf: [0; MOST_WIDTH], at: 0, over: false }
    }
    fn bytes(&mut self, b: &[u8]) {
        match self.buf.get_mut(self.at..self.at + b.len()) {
            Some(to) => to.copy_from_slice(b),
            None => self.over = true,
        }
        self.at += b.len();
    }
    fn u8(&mut self, v: u8) {
        self.bytes(&[v]);
    }
    fn u32(&mut self, v: u32) {
        self.bytes(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.bytes(&v.to_le_bytes());
    }
    fn u128(&mut self, v: u128) {
        self.bytes(&v.to_le_bytes());
    }
    fn key(&mut self, k: ItemKey) {
        self.u128(k.0);
    }
    fn ty(&mut self, t: PTy) {
        self.u32(t.0);
    }
    fn list(&mut self, l: List) {
        self.u32(l.start);
        self.u32(l.len);
    }
    /// Skips to `at` (zeros): a variant shorter than its column.
    fn to(&mut self, at: usize) {
        if self.at > at {
            self.over = true;
        }
        self.at = at;
    }
    /// The row, `col.width()` bytes, appended to `out`.
    fn finish(self, col: Col, row: usize, out: &mut Vec<u8, Alloc<'_>>) -> Result<(), E> {
        let width = col.width();
        let bad = E::Width { column: col.name(), row: rows_u32(row, col.name())? };
        if self.over || self.at > width {
            return Err(bad);
        }
        out.extend_from_slice(self.buf.get(..width).ok_or(bad)?);
        Ok(())
    }
}

/// One row being read, in place.
struct Get<'r> {
    row: &'r [u8],
    at: usize,
    col: Col,
    n: u32,
}

impl<'r> Get<'r> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], E> {
        let width = E::Width { column: self.col.name(), row: self.n };
        let end = self.at.checked_add(N).ok_or(width)?;
        let b = self.row.get(self.at..).and_then(|rest| rest.first_chunk::<N>()).ok_or(width)?;
        self.at = end;
        Ok(*b)
    }
    fn u8(&mut self) -> Result<u8, E> {
        let [value] = self.take::<1>()?;
        Ok(value)
    }
    fn u32(&mut self) -> Result<u32, E> {
        Ok(u32::from_le_bytes(self.take()?))
    }
    fn u64(&mut self) -> Result<u64, E> {
        Ok(u64::from_le_bytes(self.take()?))
    }
    fn u128(&mut self) -> Result<u128, E> {
        Ok(u128::from_le_bytes(self.take()?))
    }
    fn key(&mut self) -> Result<ItemKey, E> {
        Ok(ItemKey(self.u128()?))
    }
    fn raw_ty(&mut self) -> Result<PTy, E> {
        Ok(PTy(self.u32()?))
    }
    fn raw_list(&mut self) -> Result<List, E> {
        Ok(List { start: self.u32()?, len: self.u32()? })
    }
    // Fixed-size nested payloads must use the writer's canonical padding
    // and sentinel values even when the decoder ignores a field.
    fn check_payload(&mut self, start: usize, put: Put) -> Result<(), E> {
        let end = start.checked_add(put.at).ok_or_else(|| self.noncanonical())?;
        if put.over || self.at > end || self.row.get(start..end) != put.buf.get(..put.at) {
            return Err(self.noncanonical());
        }
        self.at = end;
        Ok(())
    }
    fn noncanonical(&self) -> E {
        E::NotCanonical { column: self.col.name(), row: self.n }
    }
    fn bad(&self, tag: u8) -> E {
        E::Tag { column: self.col.name(), row: self.n, tag }
    }
}

// ---- small enums ---------------------------------------------------------------------------

pub(crate) const fn mutbl_tag(m: Mutbl) -> u8 {
    match m {
        Mutbl::Not => 0,
        Mutbl::Mut => 1,
    }
}
fn mutbl_of(g: &Get<'_>, t: u8) -> Result<Mutbl, E> {
    match t {
        0 => Ok(Mutbl::Not),
        1 => Ok(Mutbl::Mut),
        _ => Err(g.bad(t)),
    }
}
fn int_tag(i: IntTy) -> u8 {
    i.code_u8()
}
fn int_of(g: &Get<'_>, t: u8) -> Result<IntTy, E> {
    IntTy::of_code(u32::from(t)).ok_or_else(|| g.bad(t))
}
fn uint_tag(u: UintTy) -> u8 {
    u.code_u8()
}
fn uint_of(g: &Get<'_>, t: u8) -> Result<UintTy, E> {
    UintTy::of_code(u32::from(t)).ok_or_else(|| g.bad(t))
}
pub(crate) const fn float_tag(f: FloatTy) -> u8 {
    match f {
        FloatTy::F16 => 0,
        FloatTy::F32 => 1,
        FloatTy::F64 => 2,
        FloatTy::F128 => 3,
    }
}
fn float_of(g: &Get<'_>, t: u8) -> Result<FloatTy, E> {
    Ok(match t {
        0 => FloatTy::F16,
        1 => FloatTy::F32,
        2 => FloatTy::F64,
        3 => FloatTy::F128,
        _ => return Err(g.bad(t)),
    })
}
fn bool_of(g: &Get<'_>, t: u8) -> Result<bool, E> {
    match t {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(g.bad(t)),
    }
}

// ---- types ---------------------------------------------------------------------------------

fn put_node(p: &mut Put, n: PNode, record_defaults_tag: u64) {
    match n {
        PNode::Bool => p.u8(0),
        PNode::Char => p.u8(1),
        PNode::Int(i) => {
            p.u8(2);
            p.u8(int_tag(i));
        }
        PNode::Uint(u) => {
            p.u8(3);
            p.u8(uint_tag(u));
        }
        PNode::Float(x) => {
            p.u8(4);
            p.u8(float_tag(x));
        }
        PNode::Str => p.u8(5),
        PNode::Never => p.u8(6),
        PNode::Tuple(l) => {
            p.u8(7);
            p.list(l);
        }
        PNode::Ref(m, t) => {
            p.u8(8);
            p.u8(mutbl_tag(m));
            p.ty(t);
        }
        PNode::Ptr(m, t) => {
            p.u8(9);
            p.u8(mutbl_tag(m));
            p.ty(t);
        }
        PNode::Array(e, len) => {
            p.u8(10);
            p.ty(e);
            p.ty(len);
        }
        PNode::Slice(t) => {
            p.u8(11);
            p.ty(t);
        }
        PNode::Pat(base, ranges) => {
            p.u8(12);
            p.ty(base);
            p.list(ranges);
        }
        PNode::Adt(k, l) => {
            p.u8(13);
            p.key(k);
            p.list(l);
        }
        PNode::FnDef(k, l) => {
            p.u8(14);
            p.key(k);
            p.list(l);
        }
        PNode::FnPtr(l, h) => {
            p.u8(15);
            p.u8(h.bits());
            p.list(l);
        }
        PNode::Closure { owner, ordinal, args } => {
            p.u8(16);
            p.key(owner);
            p.u32(ordinal);
            p.list(args);
        }
        PNode::Future(e, out, interior) => {
            p.u8(17);
            p.u32(e.0);
            p.ty(out);
            p.ty(interior);
        }
        PNode::Coroutine { owner, ordinal, args } => {
            p.u8(18);
            p.key(owner);
            p.u32(ordinal);
            p.list(args);
        }
        PNode::Param(i) => {
            p.u8(19);
            p.u32(i);
        }
        PNode::Alias { trait_, name, args } => {
            p.u8(20);
            p.key(trait_);
            p.u64(name.0);
            p.list(args);
        }
        PNode::Opaque(k, l) => {
            p.u8(21);
            p.key(k);
            p.list(l);
        }
        PNode::Infer => p.u8(22),
        PNode::Error => p.u8(23),
        PNode::ConstValue { ty, bits } => {
            p.u8(24);
            p.ty(ty);
            p.u128(bits);
        }
        PNode::ConstParam(i) => {
            p.u8(25);
            p.u32(i);
        }
        PNode::Dynamic(l) => {
            p.u8(26);
            p.list(l);
        }
        PNode::ExTrait(k, l) => {
            p.u8(27);
            p.key(k);
            p.list(l);
        }
        PNode::ExProj { trait_, name, args, term } => {
            p.u8(28);
            p.key(trait_);
            p.u64(name.0);
            p.list(args);
            p.ty(term);
        }
        PNode::ExAuto(k) => {
            p.u8(29);
            p.key(k);
        }
        PNode::Foreign(k) => {
            p.u8(30);
            p.key(k);
        }
        PNode::Record(s, l) => {
            if record_defaults_tag != 0 {
                p.u8(33);
                p.u64(s.0);
                p.list(l);
                p.u64(record_defaults_tag);
            } else {
                p.u8(31);
                p.u64(s.0);
                p.list(l);
            }
        }
        PNode::Union(l) => {
            p.u8(32);
            p.list(l);
        }
        PNode::OutRef(t) => {
            p.u8(34);
            p.ty(t);
        }
    }
}

/// Only the start of an interned list has a nonzero length. Its largest child
/// proves descent for every node sharing that list in constant time.
#[derive(Clone, Copy)]
struct Bounds<'a> {
    nodes: u32,
    list_bounds: &'a [(u32, u32)],
}

impl Bounds<'_> {
    /// A type id of a column (`below`: the node's own index, for a child).
    fn ty(self, g: &mut Get<'_>, below: u32) -> Result<PTy, E> {
        let t = g.raw_ty()?;
        if t.0 >= below.min(self.nodes) {
            return Err(E::TypeOrder { column: g.col.name(), row: g.n, ty: t.0 });
        }
        Ok(t)
    }
    fn list(self, g: &mut Get<'_>) -> Result<List, E> {
        let l = g.raw_list()?;
        if l == List::EMPTY {
            return Ok(l);
        }
        let outside = E::ListOutside { column: g.col.name(), row: g.n, start: l.start, len: l.len };
        let end = l.start.checked_add(l.len).ok_or(outside)?;
        if u32_to_usize(end) > self.list_bounds.len() {
            return Err(outside);
        }
        let &(len, largest) = self.list_bounds.get(u32_to_usize(l.start)).ok_or(outside)?;
        if len == 0 || len != l.len {
            return Err(g.noncanonical());
        }
        if g.col == Col::TyNodes && largest >= g.n {
            return Err(E::TypeOrder { column: g.col.name(), row: g.n, ty: largest });
        }
        Ok(l)
    }
    fn opt_ty(self, g: &mut Get<'_>) -> Result<Option<PTy>, E> {
        let flag = g.u8()?;
        if !bool_of(g, flag)? {
            // An absent type uses zero even when there are no nodes.
            if g.raw_ty()? != PTy(0) {
                return Err(g.noncanonical());
            }
            return Ok(None);
        }
        Ok(Some(self.ty(g, u32::MAX)?))
    }
}

fn get_node(g: &mut Get<'_>, b: Bounds<'_>) -> Result<(PNode, u64), E> {
    let me = g.n;
    let tag = g.u8()?;
    if tag == 33 {
        let s = RecordSchema(g.u64()?);
        let l = b.list(g)?;
        let dtag = g.u64()?;
        if dtag == 0 {
            return Err(g.noncanonical());
        }
        return Ok((PNode::Record(s, l), dtag));
    }
    Ok((match tag {
        0 => PNode::Bool,
        1 => PNode::Char,
        2 => {
            let t = g.u8()?;
            PNode::Int(int_of(g, t)?)
        }
        3 => {
            let t = g.u8()?;
            PNode::Uint(uint_of(g, t)?)
        }
        4 => {
            let t = g.u8()?;
            PNode::Float(float_of(g, t)?)
        }
        5 => PNode::Str,
        6 => PNode::Never,
        7 => PNode::Tuple(b.list(g)?),
        8 | 9 => {
            let t = g.u8()?;
            let m = mutbl_of(g, t)?;
            let to = b.ty(g, me)?;
            if tag == 8 { PNode::Ref(m, to) } else { PNode::Ptr(m, to) }
        }
        10 => PNode::Array(b.ty(g, me)?, b.ty(g, me)?),
        11 => PNode::Slice(b.ty(g, me)?),
        12 => PNode::Pat(b.ty(g, me)?, b.list(g)?),
        13 => PNode::Adt(g.key()?, b.list(g)?),
        14 => PNode::FnDef(g.key()?, b.list(g)?),
        15 => {
            let h = g.u8()?;
            let header = FnPtrHeader::from_bits(h).ok_or(g.bad(h))?;
            let signature = b.list(g)?;
            // Even a zero-argument signature has a return type.
            if signature.len == 0 {
                return Err(g.noncanonical());
            }
            PNode::FnPtr(signature, header)
        }
        16 => PNode::Closure { owner: g.key()?, ordinal: g.u32()?, args: b.list(g)? },
        17 => PNode::Future(ExprId(g.u32()?), b.ty(g, me)?, b.ty(g, me)?),
        18 => PNode::Coroutine { owner: g.key()?, ordinal: g.u32()?, args: b.list(g)? },
        19 => PNode::Param(g.u32()?),
        20 => PNode::Alias { trait_: g.key()?, name: Name(g.u64()?), args: b.list(g)? },
        21 => PNode::Opaque(g.key()?, b.list(g)?),
        22 => PNode::Infer,
        23 => PNode::Error,
        24 => PNode::ConstValue { ty: b.ty(g, me)?, bits: g.u128()? },
        25 => PNode::ConstParam(g.u32()?),
        26 => PNode::Dynamic(b.list(g)?),
        27 => PNode::ExTrait(g.key()?, b.list(g)?),
        28 => PNode::ExProj { trait_: g.key()?, name: Name(g.u64()?), args: b.list(g)?, term: b.ty(g, me)? },
        29 => PNode::ExAuto(g.key()?),
        30 => PNode::Foreign(g.key()?),
        31 => PNode::Record(RecordSchema(g.u64()?), b.list(g)?),
        32 => PNode::Union(b.list(g)?),
        34 => PNode::OutRef(b.ty(g, me)?),
        _ => return Err(g.bad(tag)),
    }, 0))
}

// ---- rows of the sparse tables -------------------------------------------------------------

fn put_adjust(p: &mut Put, k: AdjustKind, residual: bool) {
    let (tag, arg, variant) = match k {
        AdjustKind::NeverToAny => (0, 0, 0),
        AdjustKind::Deref { overloaded: None } => (1, 0, 0),
        AdjustKind::Deref { overloaded: Some(Mutbl::Not) } => (1, 1, 0),
        AdjustKind::Deref { overloaded: Some(Mutbl::Mut) } => (1, 2, 0),
        AdjustKind::Borrow { mutbl, two_phase, raw } => {
            (2, mutbl_tag(mutbl) | u8::from(two_phase) << 1 | u8::from(raw) << 2, 0)
        }
        AdjustKind::ReifyFnPointer => (3, 0, 0),
        AdjustKind::ClosureFnPointer => (4, 0, 0),
        AdjustKind::UnsafeFnPointer => (5, 0, 0),
        AdjustKind::MutToConstPointer => (6, 0, 0),
        AdjustKind::Unsize => (7, 0, 0),
        AdjustKind::UnionInject { variant } => (if residual { 12 } else { 8 }, 0, variant),
        AdjustKind::UnionWiden => (if residual { 13 } else { 9 }, 0, 0),
        AdjustKind::RecordProject => (10, 0, 0),
        AdjustKind::UniformityWiden => (11, 0, 0),
    };
    p.u8(tag);
    p.u8(arg);
    p.u32(variant);
}

fn get_adjust(g: &mut Get<'_>) -> Result<(AdjustKind, bool), E> {
    let tag = g.u8()?;
    let arg = g.u8()?;
    let variant = g.u32()?;
    let plain = |k: AdjustKind| if arg == 0 && variant == 0 { Ok(k) } else { Err(g.bad(arg)) };
    let kind = match tag {
        0 => plain(AdjustKind::NeverToAny),
        1 if variant == 0 => Ok(AdjustKind::Deref {
            overloaded: match arg {
                0 => None,
                1 => Some(Mutbl::Not),
                2 => Some(Mutbl::Mut),
                _ => return Err(g.bad(arg)),
            },
        }),
        2 if arg < 8 && variant == 0 => Ok(AdjustKind::Borrow {
            mutbl: if arg & 1 == 0 { Mutbl::Not } else { Mutbl::Mut },
            two_phase: arg & 2 != 0,
            raw: arg & 4 != 0,
        }),
        1 | 2 => Err(g.bad(arg)),
        3 => plain(AdjustKind::ReifyFnPointer),
        4 => plain(AdjustKind::ClosureFnPointer),
        5 => plain(AdjustKind::UnsafeFnPointer),
        6 => plain(AdjustKind::MutToConstPointer),
        7 => plain(AdjustKind::Unsize),
        8 | 12 if arg == 0 => Ok(AdjustKind::UnionInject { variant }),
        8 | 12 => Err(g.bad(arg)),
        9 | 13 => plain(AdjustKind::UnionWiden),
        10 => plain(AdjustKind::RecordProject),
        11 => plain(AdjustKind::UniformityWiden),
        _ => Err(g.bad(tag)),
    }?;
    Ok((kind, matches!(tag, 12 | 13)))
}

fn prim_tags(p: Prim) -> (u8, u8) {
    match p {
        Prim::Bool => (0, 0),
        Prim::Char => (1, 0),
        Prim::Str => (2, 0),
        Prim::Int(i) => (3, int_tag(i)),
        Prim::Uint(u) => (4, uint_tag(u)),
        Prim::Float(f) => (5, float_tag(f)),
    }
}

pub(crate) const fn ctor_tag(k: CtorKind) -> u8 {
    match k {
        CtorKind::Braces => 0,
        CtorKind::Tuple => 1,
        CtorKind::Unit => 2,
    }
}

/// A [`Def`] in [`DEF`] bytes: tag, a, b, pad, u32, key.
fn put_def(p: &mut Put, d: Def) {
    let (tag, a, b, n, key) = match d {
        Def::Fn(k) => (0, 0, 0, 0, k),
        Def::Const(k) => (1, 0, 0, 0, k),
        Def::Static(k, m) => (2, mutbl_tag(m), 0, 0, k),
        Def::Ctor { adt, variant, kind } => (3, ctor_tag(kind), 0, variant, adt),
        Def::Adt(k) => (4, 0, 0, 0, k),
        Def::Trait(k) => (5, 0, 0, 0, k),
        Def::TyParam(i) => (6, 0, 0, i, ItemKey(0)),
        Def::Prim(prim) => {
            let (a, b) = prim_tags(prim);
            (7, a, b, 0, ItemKey(0))
        }
        Def::SelfTy => (8, 0, 0, 0, ItemKey(0)),
        Def::Alias(k) => (9, 0, 0, 0, k),
    };
    p.u8(tag);
    p.u8(a);
    p.u8(b);
    p.u8(0);
    p.u32(n);
    p.key(key);
}

fn get_def(g: &mut Get<'_>) -> Result<Def, E> {
    let start = g.at;
    let tag = g.u8()?;
    let a = g.u8()?;
    let b = g.u8()?;
    let _pad = g.u8()?;
    let n = g.u32()?;
    let key = g.key()?;
    let def = match tag {
        0 => Def::Fn(key),
        1 => Def::Const(key),
        2 => Def::Static(key, mutbl_of(g, a)?),
        3 => Def::Ctor {
            adt: key,
            variant: n,
            kind: match a {
                0 => CtorKind::Braces,
                1 => CtorKind::Tuple,
                2 => CtorKind::Unit,
                _ => return Err(g.bad(a)),
            },
        },
        4 => Def::Adt(key),
        5 => Def::Trait(key),
        6 => Def::TyParam(n),
        7 => Def::Prim(match a {
            0 => Prim::Bool,
            1 => Prim::Char,
            2 => Prim::Str,
            3 => Prim::Int(int_of(g, b)?),
            4 => Prim::Uint(uint_of(g, b)?),
            5 => Prim::Float(float_of(g, b)?),
            _ => return Err(g.bad(a)),
        }),
        8 => Def::SelfTy,
        9 => Def::Alias(key),
        _ => return Err(g.bad(tag)),
    };
    let mut put = Put::new();
    put_def(&mut put, def);
    g.check_payload(start, put)?;
    Ok(def)
}

/// A [`Shape`] in [`SHAPE`] bytes: tag, a sub-byte or flag, then a `u32` or a key.
fn put_shape(p: &mut Put, s: Shape) {
    let start = p.at;
    match s {
        Shape::Bool => p.u8(0),
        Shape::Char => p.u8(1),
        Shape::Int(i) => {
            p.u8(2);
            p.u8(int_tag(i));
        }
        Shape::Uint(u) => {
            p.u8(3);
            p.u8(uint_tag(u));
        }
        Shape::Float(f) => {
            p.u8(4);
            p.u8(float_tag(f));
        }
        Shape::Str => p.u8(5),
        Shape::Never => p.u8(6),
        Shape::Tuple(n) => {
            p.u8(7);
            p.u8(0);
            p.u32(n);
        }
        Shape::Ref(m) => {
            p.u8(8);
            p.u8(mutbl_tag(m));
        }
        Shape::Ptr(m) => {
            p.u8(9);
            p.u8(mutbl_tag(m));
        }
        Shape::Array => p.u8(10),
        Shape::Slice => p.u8(11),
        Shape::Pat => p.u8(12),
        Shape::Adt(k) => {
            p.u8(13);
            p.u8(0);
            p.key(k);
        }
        Shape::FnDef(k) => {
            p.u8(14);
            p.u8(0);
            p.key(k);
        }
        Shape::FnPtr(n) => {
            p.u8(15);
            p.u8(0);
            p.u32(n);
        }
        Shape::Closure => p.u8(16),
        Shape::Param => p.u8(17),
        Shape::Opaque(k) => {
            p.u8(18);
            p.u8(0);
            p.key(k);
        }
        Shape::Foreign(k) => {
            p.u8(19);
            p.u8(0);
            p.key(k);
        }
        Shape::Dynamic(k) => {
            p.u8(20);
            p.u8(u8::from(k.is_some()));
            p.key(k.unwrap_or(ItemKey(0)));
        }
        Shape::AnyInt => p.u8(21),
        Shape::AnyFloat => p.u8(22),
        Shape::Record(s, n) => {
            p.u8(23);
            p.u8(0);
            p.u64(s);
            p.u32(n);
        }
        Shape::Union(n) => {
            p.u8(24);
            p.u8(0);
            p.u32(n);
        }
        Shape::OutRef => p.u8(25),
    }
    p.to(start + SHAPE);
}

fn get_shape(g: &mut Get<'_>) -> Result<Shape, E> {
    let start = g.at;
    let tag = g.u8()?;
    let a = g.u8()?;
    let s = match tag {
        0 => Shape::Bool,
        1 => Shape::Char,
        2 => Shape::Int(int_of(g, a)?),
        3 => Shape::Uint(uint_of(g, a)?),
        4 => Shape::Float(float_of(g, a)?),
        5 => Shape::Str,
        6 => Shape::Never,
        7 => Shape::Tuple(g.u32()?),
        8 => Shape::Ref(mutbl_of(g, a)?),
        9 => Shape::Ptr(mutbl_of(g, a)?),
        10 => Shape::Array,
        11 => Shape::Slice,
        12 => Shape::Pat,
        13 => Shape::Adt(g.key()?),
        14 => Shape::FnDef(g.key()?),
        15 => Shape::FnPtr(g.u32()?),
        16 => Shape::Closure,
        17 => Shape::Param,
        18 => Shape::Opaque(g.key()?),
        19 => Shape::Foreign(g.key()?),
        20 => {
            let some = bool_of(g, a)?;
            let k = g.key()?;
            Shape::Dynamic(some.then_some(k))
        }
        21 => Shape::AnyInt,
        22 => Shape::AnyFloat,
        23 => Shape::Record(g.u64()?, g.u32()?),
        24 => Shape::Union(g.u32()?),
        25 => Shape::OutRef,
        _ => return Err(g.bad(tag)),
    };
    let mut put = Put::new();
    put_shape(&mut put, s);
    g.check_payload(start, put)?;
    Ok(s)
}

fn key_name(p: &mut Put, tag: u8, k: ItemKey, n: Name) {
    p.u8(tag);
    p.key(k);
    p.u64(n.0);
}

fn key(p: &mut Put, tag: u8, k: ItemKey) {
    p.u8(tag);
    p.key(k);
}

fn get_lang(g: &mut Get<'_>) -> Result<LangItem, E> {
    let t = g.u8()?;
    LangItem::of_tag(t).ok_or(g.bad(t))
}

/// A [`Question`] in [`QUESTION`] bytes: tag, then its fields.
fn put_question(p: &mut Put, q: Question) {
    match q {
        Question::FnSig(k) => key(p, 0, k),
        Question::Predicates(k) => key(p, 1, k),
        Question::Adt(k) => key(p, 2, k),
        Question::ImplsOf(k, s) => {
            key(p, 3, k);
            put_shape(p, s);
        }
        Question::ImplHeader(k) => key(p, 4, k),
        Question::Inherent(s, n) => {
            p.u8(5);
            put_shape(p, s);
            p.u64(n.0);
        }
        Question::AssocItem(k, n) => key_name(p, 6, k, n),
        Question::TraitsInScope(s) => {
            p.u8(7);
            p.u32(s.0);
        }
        Question::Path(s, i) => {
            p.u8(8);
            p.u32(s.0);
            p.u32(i.0);
        }
        Question::Lang(l) => {
            p.u8(9);
            p.u8(l.tag());
        }
        Question::LangPath(l) => {
            p.u8(10);
            p.u8(l.tag());
        }
        Question::Const(k) => key(p, 11, k),
        Question::Opaque(k) => key(p, 12, k),
        Question::Attrs(k) => key(p, 13, k),
        Question::TraitDef(k) => key(p, 14, k),
        Question::AssocParent(k) => key(p, 15, k),
        Question::ConstHolds(k, h) => {
            key(p, 16, k);
            p.u64(h);
        }
        Question::ConstParams(k) => key(p, 17, k),
        Question::Closure(k, i) => {
            key(p, 18, k);
            p.u32(i);
        }
        Question::Coroutine(k, i) => {
            key(p, 19, k);
            p.u32(i);
        }
        Question::AssocGenerics(k, n) => key_name(p, 20, k, n),
        Question::TypeAlias(k) => key(p, 21, k),
        Question::FieldDefaults(k) => key(p, 22, k),
        Question::MemberVisible(k, n) => key_name(p, 23, k, n),
        Question::MemberUnstable(k, n) => key_name(p, 24, k, n),
        Question::AdtHeader(k) => key(p, 25, k),
        Question::ConstCall(k) => key(p, 26, k),
        Question::SameCrate(k) => key(p, 27, k),
    }
}

fn get_question(g: &mut Get<'_>) -> Result<Question, E> {
    let tag = g.u8()?;
    Ok(match tag {
        0 => Question::FnSig(g.key()?),
        1 => Question::Predicates(g.key()?),
        2 => Question::Adt(g.key()?),
        3 => Question::ImplsOf(g.key()?, get_shape(g)?),
        4 => Question::ImplHeader(g.key()?),
        5 => Question::Inherent(get_shape(g)?, Name(g.u64()?)),
        6 => Question::AssocItem(g.key()?, Name(g.u64()?)),
        7 => Question::TraitsInScope(ScopeId(g.u32()?)),
        8 => Question::Path(ScopeId(g.u32()?), PathIdx(g.u32()?)),
        9 => Question::Lang(get_lang(g)?),
        10 => Question::LangPath(get_lang(g)?),
        11 => Question::Const(g.key()?),
        12 => Question::Opaque(g.key()?),
        13 => Question::Attrs(g.key()?),
        14 => Question::TraitDef(g.key()?),
        15 => Question::AssocParent(g.key()?),
        16 => Question::ConstHolds(g.key()?, g.u64()?),
        17 => Question::ConstParams(g.key()?),
        18 => Question::Closure(g.key()?, g.u32()?),
        19 => Question::Coroutine(g.key()?, g.u32()?),
        20 => Question::AssocGenerics(g.key()?, Name(g.u64()?)),
        21 => Question::TypeAlias(g.key()?),
        22 => Question::FieldDefaults(g.key()?),
        23 => Question::MemberVisible(g.key()?, Name(g.u64()?)),
        24 => Question::MemberUnstable(g.key()?, Name(g.u64()?)),
        25 => Question::AdtHeader(g.key()?),
        26 => Question::ConstCall(g.key()?),
        27 => Question::SameCrate(g.key()?),
        _ => return Err(g.bad(tag)),
    })
}

pub(crate) const fn closure_kind_tag(k: ClosureKind) -> u8 {
    match k {
        ClosureKind::Fn => 0,
        ClosureKind::FnMut => 1,
        ClosureKind::FnOnce => 2,
    }
}

fn capture_tag(k: CaptureKind) -> u8 {
    match k {
        CaptureKind::ByRef => 0,
        CaptureKind::ByMutRef => 1,
        CaptureKind::ByValue => 2,
    }
}

fn witness_tag(w: CoroutineWitness) -> u8 {
    match w {
        CoroutineWitness::NeedsCapturePlaces => 0,
        CoroutineWitness::NeedsSavedLocals => 1,
        CoroutineWitness::Complete => 2,
    }
}

// ---- the encoder ---------------------------------------------------------------------------

/// The writer of one record: the header's row counts, then each column in order.
struct Writer<'o, 'b> {
    out: &'o mut Vec<u8, Alloc<'b>>,
}

impl Writer<'_, '_> {
    fn column<T>(&mut self, col: Col, rows: impl Iterator<Item = T>, mut row: impl FnMut(&mut Put, T)) -> Result<(), E> {
        let aligned = self.out.len().checked_add(COL_MASK).ok_or(E::TooBig { column: col.name() })? & !COL_MASK;
        self.out.resize(aligned, 0);
        for (i, r) in rows.enumerate() {
            let mut p = Put::new();
            row(&mut p, r);
            p.finish(col, i, self.out)?;
        }
        Ok(())
    }
}

/// The record of the clean check `c` (rule 26: [`decode`] of it re-encodes to these bytes), in
/// `alloc`. Refuses a check with a diagnostic, a stalled goal or an undecided place
/// ([`CheckedRecordError::NotClean`]): a record is kept only after a clean check.
pub fn encode<'b>(c: &Checked<'_>, alloc: Alloc<'b>) -> Result<Vec<u8, Alloc<'b>>, CheckedRecordError> {
    encode_rows(c, false, alloc)
}

/// [`encode`] of a check whose stalled goals were each decided to hold on its exact interior
/// afterwards (blaze-ladder front2 stalled_goals.rs `Decision::Proved`, its one caller,
/// borrows.rs `check_borrows_in`): the record holds no stalled column (a run reads none), so its
/// bytes are a clean check's, and [`decode`] of them re-encodes to them (F18).
pub fn encode_decided<'b>(c: &Checked<'_>, alloc: Alloc<'b>) -> Result<Vec<u8, Alloc<'b>>, CheckedRecordError> {
    encode_rows(c, true, alloc)
}

/// [`encode`]'s one body: `stalled_proved` says the check's stalled rows were each decided to
/// hold ([`encode_decided`]), so they do not make it unclean.
fn encode_rows<'b>(c: &Checked<'_>, stalled_proved: bool, alloc: Alloc<'b>) -> Result<Vec<u8, Alloc<'b>>, CheckedRecordError> {
    let stalled = if stalled_proved { 0 } else { c.stalled.len() };
    for (what, n) in [("diags", c.diags.len()), ("why", c.why.len()), ("stalled", stalled), ("undecided", c.undecided.len())] {
        if n != 0 {
            return Err(E::NotClean { what, rows: rows_u32(n, what)? });
        }
    }
    let view = c.types.view();
    let list_rows = c.types.list_rows_in(alloc).map_err(E::Types)?;
    let first: &[Question] = match &c.needs.first {
        Some(q) => core::slice::from_ref(q),
        None => &[],
    };
    let rows: [usize; COLS.len()] = [
        view.len(),
        view.lists_len(),
        list_rows.len(),
        c.expr_ty.len(),
        c.pat_ty.len(),
        c.local_ty.len(),
        c.adjusts.len().checked_add(c.types.try_adjusts.len()).ok_or(E::TooBig { column: Col::Adjusts.name() })?,
        c.callees.len(),
        c.expr_defs.len(),
        c.const_args.len(),
        c.pat_const_args.len(),
        c.pat_defs.len(),
        c.fields.len(),
        c.captures.len(),
        c.closures.len(),
        c.hidden.len(),
        c.promoted.len(),
        c.coroutine_witnesses.len(),
        c.awaited.len(),
        c.selected.len(),
        c.fru_fields.len(),
        c.default_fields.len(),
        c.index_mut.len(),
        c.needs.questions.len(),
        c.needs.missing.len(),
        first.len(),
        c.capture_places.len(),
        c.capture_projs.len(),
        view.record_schemas_len(),
        view.record_names_len(),
        c.union_pats.len(),
        c.bounds_elided.len(),
        c.call_using_args.len(),
        c.local_region_owners.len(),
    ];
    let mut size = HEADER_LEN;
    for (col, count) in COLS.into_iter().zip(rows) {
        rows_u32(count, col.name())?;
        let full = E::TooBig { column: col.name() };
        let aligned = size.checked_add(COL_MASK).ok_or(full)? & !COL_MASK;
        let bytes = count.checked_mul(col.width()).ok_or(full)?;
        size = aligned.checked_add(bytes).ok_or(full)?;
        if isize::try_from(size).is_err() {
            return Err(full);
        }
    }
    let mut out = Vec::try_with_capacity_in(size, alloc).map_err(|cause| E::Allocation { column: "record", cause })?;
    out.extend_from_slice(&CHECKED_RECORD_MAGIC);
    out.extend_from_slice(&rows_u32(COLS.len(), "columns")?.to_le_bytes());
    for (col, count) in COLS.into_iter().zip(rows) {
        out.extend_from_slice(&rows_u32(count, col.name())?.to_le_bytes());
    }
    out.resize(HEADER_LEN, 0);
    let mut w = Writer { out: &mut out };
    w.column(Col::TyNodes, view.nodes().enumerate(), |p, (i, &n)| {
        // Row counts were checked before allocating the output.
        match u32::try_from(i) {
            Ok(idx) => put_node(p, n, view.record_defaults_tag(PTy(idx))),
            Err(_) => p.over = true,
        }
    })?;
    w.column(Col::TyLists, view.lists(), |p, &t| p.ty(t))?;
    w.column(Col::TyListRows, list_rows.iter(), |p, &l| p.list(l))?;
    w.column(Col::ExprTy, c.expr_ty.iter(), |p, &t| p.ty(t))?;
    w.column(Col::PatTy, c.pat_ty.iter(), |p, &t| p.ty(t))?;
    w.column(Col::LocalTy, c.local_ty.iter(), |p, &t| p.ty(t))?;
    // Keep the wire column sorted, with the residual first for a site that
    // also coerces its success value. Preserve ordinary adjustment order.
    let mut ordinary = c.adjusts.iter().peekable();
    let mut residuals = c.types.try_adjusts.iter().peekable();
    let adjustments = core::iter::from_fn(|| {
        if let Some(&(expr, ..)) = residuals.peek()
            && ordinary.peek().is_none_or(|&(other, ..)| expr <= other)
        {
            return residuals.next().map(|row| (row, true));
        }
        ordinary.next().map(|row| (row, false))
    });
    w.column(Col::Adjusts, adjustments, |p, ((&expr, &kind, &ty), residual)| {
        p.u32(expr.0);
        put_adjust(p, kind, residual);
        p.ty(ty);
    })?;
    w.column(Col::Callees, c.callees.iter(), |p, (&expr, &key, &args)| {
        p.u32(expr.0);
        p.key(key);
        p.list(args);
    })?;
    w.column(Col::ExprDefs, c.expr_defs.iter(), |p, (&expr, &def)| {
        p.u32(expr.0);
        put_def(p, def);
    })?;
    w.column(Col::ConstArgs, c.const_args.iter(), |p, (&expr, &args)| {
        p.u32(expr.0);
        p.list(args);
    })?;
    w.column(Col::PatConstArgs, c.pat_const_args.iter(), |p, (&pat, &args)| {
        p.u32(pat.0);
        p.list(args);
    })?;
    w.column(Col::PatDefs, c.pat_defs.iter(), |p, (&pat, &def)| {
        p.u32(pat.0);
        put_def(p, def);
    })?;
    w.column(Col::Fields, c.fields.iter(), |p, (&expr, &variant, &field)| {
        p.u32(expr.0);
        p.u32(variant);
        p.u32(field);
    })?;
    w.column(Col::Captures, c.captures.iter(), |p, (&expr, &pat, &kind)| {
        p.u32(expr.0);
        p.u32(pat.0);
        p.u8(capture_tag(kind));
    })?;
    w.column(Col::Closures, c.closures.iter(), |p, (&owner, &kind, &sig, &places, &from)| {
        p.u32(owner.0);
        p.u8(closure_kind_tag(kind));
        p.ty(sig);
        p.u8(u8::from(places.is_some()));
        p.ty(places.unwrap_or(PTy(0)));
        match from {
            SigFrom::Clause { expr, nth, output, output_trait } => {
                p.u8(0);
                p.u32(expr.0);
                p.u32(nth);
                p.u8(u8::from(output.is_some()));
                p.u32(output.unwrap_or(0));
                p.u8(u8::from(output_trait.is_some()));
                p.key(output_trait.unwrap_or(ItemKey(0)));
            }
            SigFrom::Written => p.u8(1),
            SigFrom::Inferred => p.u8(2),
            SigFrom::Object => p.u8(3),
            SigFrom::FnPtr => p.u8(4),
            SigFrom::Supertrait { origin, trait_, nth, output } => {
                p.u8(5);
                match origin {
                    SupertraitOrigin::Clause { expr, nth: root_nth } => {
                        p.u8(0);
                        p.u32(expr.0);
                        p.u32(root_nth);
                    }
                    SupertraitOrigin::Object { expr } => {
                        p.u8(1);
                        p.u32(expr.0);
                        p.u32(0);
                    }
                    SupertraitOrigin::Other => {
                        p.u8(2);
                        p.u32(0);
                        p.u32(0);
                    }
                }
                p.key(trait_);
                p.u32(nth);
                p.u8(u8::from(output.is_some()));
                let (ot, on) = output.unwrap_or((ItemKey(0), 0));
                p.key(ot);
                p.u32(on);
            }
        }
    })?;
    w.column(Col::Hidden, c.hidden.iter(), |p, &(k, t)| {
        p.key(k);
        p.ty(t);
    })?;
    w.column(Col::Promoted, c.promoted.iter(), |p, &e| p.u32(e.0))?;
    w.column(Col::CoroutineWitnesses, c.coroutine_witnesses.iter(), |p, &(e, wit)| {
        p.u32(e.0);
        p.u8(witness_tag(wit));
    })?;
    w.column(Col::Awaited, c.awaited.iter(), |p, &(e, t)| {
        p.u32(e.0);
        p.ty(t);
    })?;
    w.column(Col::Selected, c.selected.iter(), |p, s| {
        p.u32(s.expr.0);
        p.u32(s.at);
        p.key(s.trait_);
        p.u8(u8::from(s.name.is_some()));
        p.u64(s.name.map_or(0, |n| n.0));
        p.list(s.args);
        p.u8(u8::from(s.global_env));
        match s.selected {
            Selected::Impl { imp, args } => {
                p.u8(0);
                p.key(imp);
                p.list(args);
            }
            Selected::Generic => p.u8(1),
            Selected::NotImpl => p.u8(2),
            Selected::Unanswered => p.u8(3),
            Selected::ParamEnv { clause } => {
                p.u8(4);
                p.u32(clause);
            }
            Selected::OpaqueBound => p.u8(5),
            Selected::ObjectBound => p.u8(6),
            Selected::Builtin => p.u8(7),
        }
    })?;
    w.column(Col::FruFields, c.fru_fields.iter(), |p, (&expr, &field, &ty)| {
        p.u32(expr.0);
        p.u32(field);
        p.ty(ty);
    })?;
    w.column(Col::DefaultFields, c.default_fields.iter(), |p, (&expr, &field, &key)| {
        p.u32(expr.0);
        p.u32(field);
        p.key(key);
    })?;
    w.column(Col::IndexMut, c.index_mut.iter(), |p, &e| p.u32(e.0))?;
    w.column(Col::NeedQuestions, c.needs.questions.iter(), |p, &q| put_question(p, q))?;
    w.column(Col::NeedMissing, c.needs.missing.iter(), |p, &q| put_question(p, q))?;
    w.column(Col::NeedFirst, first.iter(), |p, &q| put_question(p, q))?;
    w.column(Col::CapturePlaces, c.capture_places.iter(), |p, (&expr, &pat, &start, &len, &kind, &ty)| {
        p.u32(expr.0);
        p.u32(pat.0);
        p.u32(start);
        p.u32(len);
        p.u8(capture_tag(kind));
        p.ty(ty);
    })?;
    w.column(Col::CaptureProjs, c.capture_projs.iter(), |p, (&tag, &variant, &field, &ty)| {
        p.u8(tag);
        p.u32(variant);
        p.u32(field);
        p.ty(ty);
    })?;
    w.column(Col::TyRecordSchemas, view.record_schema_rows(), |p, &(s, l)| {
        p.u64(s.0);
        p.list(l);
    })?;
    w.column(Col::TyRecordNames, view.record_names_iter(), |p, &n| p.u64(n.0))?;
    w.column(Col::UnionPats, c.union_pats.iter(), |p, (&pat, &kind)| {
        p.u32(pat.0);
        match kind {
            UnionPat::Variant(v) => {
                p.u8(0);
                p.u32(v);
            }
            UnionPat::Residual => {
                p.u8(1);
                p.u32(0);
            }
        }
    })?;
    w.column(Col::BoundsElided, c.bounds_elided.iter(), |p, &e| p.u32(e.0))?;
    w.column(Col::CallUsingArgs, c.call_using_args.iter(), |p, a| {
        p.u32(a.call.0);
        p.u32(a.ordinal);
        p.u32(a.binding.0);
        let (tag, fn_key) = match a.pass {
            UsingPassMode::CopyLocal => (0, ItemKey(0)),
            UsingPassMode::Borrow { mutbl: Mutbl::Not } => (1, ItemKey(0)),
            UsingPassMode::Borrow { mutbl: Mutbl::Mut } => (2, ItemKey(0)),
            UsingPassMode::Reborrow { mutbl: Mutbl::Not } => (3, ItemKey(0)),
            UsingPassMode::Reborrow { mutbl: Mutbl::Mut } => (4, ItemKey(0)),
            UsingPassMode::Convert { fn_key, reborrow: false } => (5, fn_key),
            UsingPassMode::Convert { fn_key, reborrow: true } => (6, fn_key),
            UsingPassMode::CanonicalDefault { witness_adt, by_ref: false } => (7, witness_adt),
            UsingPassMode::CanonicalDefault { witness_adt, by_ref: true } => (8, witness_adt),
            UsingPassMode::Unsize { reborrow: false } => (9, ItemKey(0)),
            UsingPassMode::Unsize { reborrow: true } => (10, ItemKey(0)),
        };
        p.u8(tag);
        p.ty(a.target_ty);
        p.key(fn_key);
    })?;
    w.column(Col::LocalRegionOwners, c.local_region_owners.iter(), |p, &(pat, owner)| {
        p.u32(pat.0);
        p.u32(owner.0);
    })?;
    Ok(out)
}

// ---- the record, read in place -------------------------------------------------------------

fn word_at(bytes: &[u8], offset: usize) -> Option<u32> {
    let bytes = bytes.get(offset..offset.checked_add(4)?)?;
    let &[a, b, c, d] = bytes else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

// Chunks are exactly four bytes. Building the word by iteration keeps the
// mapped iterator exact-sized without a fallible conversion or indexing.
fn words(bytes: &[u8]) -> impl ExactSizeIterator<Item = u32> + '_ {
    bytes.chunks_exact(4).map(|chunk| {
        let mut word = [0; 4];
        word.copy_from_slice(chunk);
        u32::from_le_bytes(word)
    })
}

/// Zero-copy direct view over a fixed-width 4-byte `u32`-backed column in a mapped
/// [`CheckedRecord<'r>`] (zero heap allocations, O(1) indexed reads).
#[derive(Clone, Copy, Debug)]
pub struct ColU32View<'r, T> {
    bytes: &'r [u8],
    len: usize,
    _marker: core::marker::PhantomData<fn() -> T>,
}

impl<'r, T: Copy> ColU32View<'r, T> {
    #[inline]
    fn from_bytes(bytes: &'r [u8], len: usize) -> Self {
        Self { bytes, len, _marker: core::marker::PhantomData }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn raw_u32(&self, i: usize) -> Option<u32> {
        word_at(self.bytes, i.checked_mul(4)?)
    }

    #[inline]
    pub fn as_bytes(&self) -> &'r [u8] {
        self.bytes
    }
}

impl<'r> ColU32View<'r, PTy> {
    #[inline]
    pub fn get(&self, i: usize) -> Option<PTy> {
        self.raw_u32(i).map(PTy)
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = PTy> + 'r {
        words(self.bytes).map(PTy)
    }
}

impl<'r> ColU32View<'r, ExprId> {
    #[inline]
    pub fn get(&self, i: usize) -> Option<ExprId> {
        self.raw_u32(i).map(ExprId)
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = ExprId> + 'r {
        words(self.bytes).map(ExprId)
    }

    /// Binary search over a sorted `ExprId` column directly on mapped bytes.
    #[inline]
    pub fn contains_sorted(&self, target: ExprId) -> bool {
        let (mut lo, mut hi) = (0usize, self.len);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let Some(v) = self.raw_u32(mid) else { return false };
            if v < target.0 { lo = mid + 1 } else { hi = mid }
        }
        self.raw_u32(lo) == Some(target.0)
    }
}

/// Zero-copy direct view over `Col::TyListRows` (`(start: u32, len: u32)` rows) in a mapped
/// [`CheckedRecord<'r>`].
#[derive(Clone, Copy, Debug)]
pub struct ColListView<'r> {
    bytes: &'r [u8],
    len: usize,
}

impl<'r> ColListView<'r> {
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn get(&self, i: usize) -> Option<List> {
        let off = i.checked_mul(8)?;
        Some(List { start: word_at(self.bytes, off)?, len: word_at(self.bytes, off.checked_add(4)?)? })
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = List> + 'r {
        words(self.bytes).step_by(2).zip(words(self.bytes).skip(1).step_by(2))
            .map(|(start, len)| List { start, len })
    }
}

/// A checked-body record, its header checked once ([`CheckedRecord::open`]): each column read
/// in place by row or direct zero-copy slice (rule 51), the owned [`Checked`] built by
/// [`CheckedRecord::checked_in`].
#[derive(Clone, Copy, Debug)]
pub struct CheckedRecord<'r> {
    bytes: &'r [u8],
    rows: [u32; COLS.len()],
    at: [usize; COLS.len()],
}

impl<'r> CheckedRecord<'r> {
    /// The record in `bytes`: its magic, column count, 8-byte alignment padding, and length
    /// checked once (rule 74: the rest of the reads take this as their proof that every row lies
    /// in the bytes).
    pub fn open(bytes: &'r [u8]) -> Result<CheckedRecord<'r>, CheckedRecordError> {
        let magic = CHECKED_RECORD_MAGIC.len();
        if bytes.get(..magic) != Some(CHECKED_RECORD_MAGIC.as_slice()) {
            return Err(E::Magic);
        }
        let byte_len = Cast::<usize, u64>::widen(bytes.len());
        let word = |at: usize| -> Result<u32, E> {
            word_at(bytes, at).ok_or(E::Length { need: Cast::<usize, u64>::widen(at + 4), have: byte_len })
        };
        let have = word(magic)?;
        if u32_to_usize(have) != COLS.len() {
            return Err(E::Columns { have });
        }
        let raw_hdr_end = magic + 4 + 4 * COLS.len();
        let padding = bytes.get(raw_hdr_end..HEADER_LEN)
            .ok_or(E::Length { need: Cast::<usize, u64>::widen(HEADER_LEN), have: byte_len })?;
        if let Some(&b) = padding.iter().find(|&&b| b != 0) {
            return Err(E::Tag { column: "header", row: 0, tag: b });
        }
        let mut rows = [0u32; COLS.len()];
        let mut at = [0usize; COLS.len()];
        let mut next = Cast::<usize, u64>::widen(HEADER_LEN);
        const { assert!(COLS.len() <= 64); }
        for col in COLS {
            let n = word(magic + 4 + 4 * col.at())?;
            let mask = Cast::<usize, u64>::widen(COL_MASK);
            let aligned = next.checked_add(mask).ok_or(E::TooBig { column: col.name() })? & !mask;
            let full = E::TooBig { column: col.name() };
            let offset = |cause| E::Narrowed { column: col.name(), cause };
            let end = Cast::<u64, usize>::narrow(aligned).map_err(offset)?;
            let start = Cast::<u64, usize>::narrow(next).map_err(offset)?;
            let padding = bytes.get(start..end).ok_or(E::Length { need: aligned, have: byte_len })?;
            if let Some(&b) = padding.iter().find(|&&b| b != 0) {
                return Err(E::Tag { column: col.name(), row: 0, tag: b });
            }
            *rows.get_mut(col.at()).ok_or(full)? = n;
            *at.get_mut(col.at()).ok_or(full)? = end;
            next = aligned + u64::from(n) * Cast::<usize, u64>::widen(col.width());
        }
        if next != byte_len {
            return Err(E::Length { need: next, have: byte_len });
        }
        Ok(CheckedRecord { bytes, rows, at })
    }

    /// Raw mapped bytes of `col` (`rows(col) * col.width()` bytes, starting at an 8-byte-aligned
    /// offset within the record).
    #[inline]
    pub fn col_bytes(&self, col: Col) -> &'r [u8] {
        // Only open constructs this view, after proving the whole range fits.
        let Some(&start) = self.at.get(col.at()) else { return &[] };
        let len = u32_to_usize(self.rows(col)) * col.width();
        self.bytes.get(start..start + len).unwrap_or_default()
    }

    /// Direct zero-copy view of `Col::ExprTy`.
    #[inline]
    pub fn expr_tys(&self) -> ColU32View<'r, PTy> {
        ColU32View::from_bytes(self.col_bytes(Col::ExprTy), u32_to_usize(self.rows(Col::ExprTy)))
    }

    /// Direct zero-copy view of `Col::PatTy`.
    #[inline]
    pub fn pat_tys(&self) -> ColU32View<'r, PTy> {
        ColU32View::from_bytes(self.col_bytes(Col::PatTy), u32_to_usize(self.rows(Col::PatTy)))
    }

    /// Direct zero-copy view of `Col::LocalTy`.
    #[inline]
    pub fn local_tys(&self) -> ColU32View<'r, PTy> {
        ColU32View::from_bytes(self.col_bytes(Col::LocalTy), u32_to_usize(self.rows(Col::LocalTy)))
    }

    /// Direct zero-copy view of `Col::TyLists`.
    #[inline]
    pub fn ty_lists(&self) -> ColU32View<'r, PTy> {
        ColU32View::from_bytes(self.col_bytes(Col::TyLists), u32_to_usize(self.rows(Col::TyLists)))
    }

    /// Direct zero-copy view of `Col::TyListRows`.
    #[inline]
    pub fn ty_list_rows(&self) -> ColListView<'r> {
        ColListView { bytes: self.col_bytes(Col::TyListRows), len: u32_to_usize(self.rows(Col::TyListRows)) }
    }

    /// Direct zero-copy view of `Col::Promoted`.
    #[inline]
    pub fn promoted(&self) -> ColU32View<'r, ExprId> {
        ColU32View::from_bytes(self.col_bytes(Col::Promoted), u32_to_usize(self.rows(Col::Promoted)))
    }

    /// Direct zero-copy view of `Col::IndexMut`.
    #[inline]
    pub fn index_mut(&self) -> ColU32View<'r, ExprId> {
        ColU32View::from_bytes(self.col_bytes(Col::IndexMut), u32_to_usize(self.rows(Col::IndexMut)))
    }

    /// Direct zero-copy view of `Col::BoundsElided`.
    #[inline]
    pub fn bounds_elided(&self) -> ColU32View<'r, ExprId> {
        ColU32View::from_bytes(self.col_bytes(Col::BoundsElided), u32_to_usize(self.rows(Col::BoundsElided)))
    }

    /// Zero-copy binary-search lookup of `(variant_index, field_index)` for expression `e` in `Col::Fields`.
    pub fn field_of(&self, e: ExprId) -> Option<(u32, u32)> {
        let n = self.rows(Col::Fields);
        let expr = |i: u32| self.row(Col::Fields, i).and_then(|r| word_at(r, 0));
        let (mut lo, mut hi) = (0u32, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if expr(mid)? < e.0 { lo = mid + 1 } else { hi = mid }
        }
        if expr(lo)? != e.0 {
            return None;
        }
        let r = self.row(Col::Fields, lo)?;
        Some((
            word_at(r, 4)?,
            word_at(r, 8)?,
        ))
    }

    /// Zero-copy binary-search lookup of the owning region binding for pattern `p` in `Col::LocalRegionOwners`.
    pub fn local_region_owner_of(&self, p: PatId) -> Option<PatId> {
        let n = self.rows(Col::LocalRegionOwners);
        let pat = |i: u32| self.row(Col::LocalRegionOwners, i).and_then(|r| word_at(r, 0));
        let (mut lo, mut hi) = (0u32, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if pat(mid)? < p.0 { lo = mid + 1 } else { hi = mid }
        }
        if pat(lo)? != p.0 {
            return None;
        }
        let r = self.row(Col::LocalRegionOwners, lo)?;
        Some(PatId(word_at(r, 4)?))
    }

    /// The rows of `col`.
    pub fn rows(&self, col: Col) -> u32 {
        self.rows.get(col.at()).copied().unwrap_or(0)
    }

    /// Row `i` of `col`, in place.
    pub fn row(&self, col: Col, i: u32) -> Option<&'r [u8]> {
        if i >= self.rows(col) {
            return None;
        }
        let w = col.width();
        let start = *self.at.get(col.at())? + u32_to_usize(i) * w;
        self.bytes.get(start..start + w)
    }

    fn one_ty(&self, col: Col, i: u32) -> Option<PTy> {
        let r = self.row(col, i)?;
        Some(PTy(word_at(r, 0)?))
    }

    /// Expression `e`'s type, read in place (a type of the record's table).
    pub fn expr_ty(&self, e: ExprId) -> Option<PTy> {
        self.one_ty(Col::ExprTy, e.0)
    }

    /// Pattern `p`'s type, read in place.
    pub fn pat_ty(&self, p: PatId) -> Option<PTy> {
        self.one_ty(Col::PatTy, p.0)
    }

    /// Pattern `p`'s binding type, read in place.
    pub fn local_ty(&self, p: PatId) -> Option<PTy> {
        self.one_ty(Col::LocalTy, p.0)
    }

    /// The resolved callee of the call `e` and its generic arguments, read in place: a binary
    /// search over the column's expressions (sorted, as the check writes it).
    pub fn callee_of(&self, e: ExprId) -> Option<(ItemKey, List)> {
        let n = self.rows(Col::Callees);
        let expr = |i: u32| self.row(Col::Callees, i).and_then(|r| word_at(r, 0));
        let (mut lo, mut hi) = (0u32, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if expr(mid)? < e.0 { lo = mid + 1 } else { hi = mid }
        }
        if expr(lo)? != e.0 {
            return None;
        }
        let r = self.row(Col::Callees, lo)?;
        let mut g = Get { row: r, at: 4, col: Col::Callees, n: lo };
        Some((g.key().ok()?, g.raw_list().ok()?))
    }

    fn each(&self, col: Col, mut f: impl FnMut(&mut Get<'r>) -> Result<(), E>) -> Result<(), E> {
        let sorted = matches!(col,
            Col::Adjusts | Col::Callees | Col::ExprDefs | Col::ConstArgs | Col::PatConstArgs | Col::PatDefs
            | Col::Fields | Col::Captures | Col::CapturePlaces | Col::Closures | Col::Promoted | Col::CoroutineWitnesses | Col::Awaited | Col::Selected
            | Col::FruFields | Col::DefaultFields | Col::IndexMut | Col::UnionPats | Col::BoundsElided
            | Col::CallUsingArgs | Col::LocalRegionOwners
        );
        let mut previous = None;
        for i in 0..self.rows(col) {
            let row = self.row(col, i).ok_or(E::Width { column: col.name(), row: i })?;
            let mut g = Get { row, at: 0, col, n: i };
            if sorted {
                let width = E::Width { column: col.name(), row: i };
                let primary = word_at(row, 0).ok_or(width)?;
                let secondary = if matches!(col, Col::CallUsingArgs | Col::FruFields | Col::DefaultFields) {
                    word_at(row, 4).ok_or(width)?
                } else {
                    0
                };
                let key = (primary, secondary);
                if previous.is_some_and(|old| old > key) {
                    return Err(g.noncanonical());
                }
                previous = Some(key);
            }
            f(&mut g)?;
            let padding = row.get(g.at..).ok_or(E::Width { column: col.name(), row: i })?;
            if padding.iter().any(|&byte| byte != 0) {
                return Err(g.noncanonical());
            }
        }
        Ok(())
    }

    /// The record as the owned [`Checked`] the checker's readers take, in `alloc`: its own
    /// type table, every type and list at the index the check gave it. The columns the record
    /// does not hold are empty (a clean check: no diagnostic, suggestion, stalled goal,
    /// finding, undecided place; the read list is the record's key, not its value).
    pub fn checked_in<'a>(&self, alloc: Alloc<'a>) -> Result<Checked<'a>, CheckedRecordError> {
        // open checked every count against the mapped bytes. Reserve only
        // that many rows, fallibly, before appending the corresponding column.
        let nodes = self.rows(Col::TyNodes);
        let lists = self.rows(Col::TyLists);
        if self.rows(Col::NeedFirst) > 1 {
            return Err(E::Tag { column: Col::NeedFirst.name(), row: 1, tag: 0 });
        }
        let mut entries = crate::scratch_vec::<PTy>(alloc);
        with alloc = alloc { entries.try_reserve_exact(u32_to_usize(lists)) }
            .map_err(|cause| E::Allocation { column: Col::TyLists.name(), cause })?;
        let mut list_bounds = crate::scratch_vec::<(u32, u32)>(alloc);
        with alloc = alloc { list_bounds.try_reserve_exact(u32_to_usize(lists)) }
            .map_err(|cause| E::Allocation { column: Col::TyLists.name(), cause })?;
        self.each(Col::TyLists, |g| {
            let t = g.raw_ty()?;
            if t.0 >= nodes {
                return Err(E::TypeOrder { column: g.col.name(), row: g.n, ty: t.0 });
            }
            with alloc = alloc {
                entries.push(t);
                list_bounds.push((0u32, 0u32));
            };
            Ok(())
        })?;
        let mut types = PortableTys::with_capacity_in(
            u32_to_usize(nodes),
            u32_to_usize(lists),
            u32_to_usize(self.rows(Col::TyListRows)),
            alloc,
        ).map_err(E::Types)?;
        let mut end = 0u32;
        self.each(Col::TyListRows, |g| {
            let l = g.raw_list()?;
            if l.start != end || l.len == 0 {
                return Err(E::ListRows { row: g.n, start: l.start, expected: end });
            }
            let outside = E::ListOutside { column: g.col.name(), row: g.n, start: l.start, len: l.len };
            end = l.start.checked_add(l.len).ok_or(outside)?;
            let values = entries.get(u32_to_usize(l.start)..u32_to_usize(end)).ok_or(outside)?;
            let largest = values.iter().map(|t| t.0).max().ok_or(outside)?;
            *list_bounds.get_mut(u32_to_usize(l.start)).ok_or(outside)? = (l.len, largest);
            let got = types.intern_list(values).map_err(E::Types)?;
            if got != l {
                return Err(g.noncanonical());
            }
            Ok(())
        })?;
        if end != lists {
            return Err(E::ListRows { row: self.rows(Col::TyListRows), start: lists, expected: end });
        }
        let b = Bounds { nodes, list_bounds: list_bounds.as_slice() };
        self.each(Col::TyNodes, |g| {
            let (n, dtag) = get_node(g, b)?;
            if let PNode::Dynamic(l) = n {
                if u32_to_usize(l.len) > MAX_OBJECT_PREDS {
                    return Err(E::Types(CheckError::Limit(crate::error::Limit::ObjectPreds)));
                }
                let preds = entries.get(l.range())
                    .ok_or(E::ListOutside { column: g.col.name(), row: g.n, start: l.start, len: l.len })?;
                let view = types.view();
                let mut previous = None;
                for &pred in preds {
                    let key = object_pred_key(view.node(pred).map_err(E::Types)?).ok_or_else(|| g.noncanonical())?;
                    if previous.is_some_and(|old| old >= key) {
                        return Err(g.noncanonical());
                    }
                    previous = Some(key);
                }
            }
            let t = match n {
                PNode::Record(s, l) if dtag != 0 => types.intern_record_with_defaults(s, l, dtag).map_err(E::Types)?,
                other => types.intern(other).map_err(E::Types)?,
            };
            if t.0 != g.n {
                return Err(E::NotCanonical { column: Col::TyNodes.name(), row: g.n });
            }
            Ok(())
        })?;
        let n_rnames = u32_to_usize(self.rows(Col::TyRecordNames));
        let mut record_names = crate::scratch_vec::<Name>(alloc);
        with alloc = alloc { record_names.try_reserve_exact(n_rnames) }
            .map_err(|cause| E::Allocation { column: Col::TyRecordNames.name(), cause })?;
        self.each(Col::TyRecordNames, |g| {
            let name = Name(g.u64()?);
            with alloc = alloc { record_names.push(name) };
            Ok(())
        })?;
        let n_record_names = u64::from(self.rows(Col::TyRecordNames));
        self.each(Col::TyRecordSchemas, |g| {
            let schema = RecordSchema(g.u64()?);
            let l = g.raw_list()?;
            if u64::from(l.start) + u64::from(l.len) > n_record_names {
                return Err(E::ListOutside { column: Col::TyRecordSchemas.name(), row: g.n, start: l.start, len: l.len });
            }
            if types.view().record_names(schema).is_some() || (l.len == 0 && l != List::EMPTY)
                || (l.len != 0 && u32_to_usize(l.start) != types.view().record_names_len()) {
                return Err(g.noncanonical());
            }
            let names: &[Name] = if l.len == 0 {
                &[]
            } else {
                record_names
                    .get(l.range())
                    .ok_or(E::ListOutside { column: Col::TyRecordSchemas.name(), row: g.n, start: l.start, len: l.len })?
            };
            types
                .register_record_schema(schema, names)
                .map_err(E::Types)?;
            Ok(())
        })?;
        if types.view().record_names_len() != record_names.len() {
            return Err(E::NotCanonical { column: Col::TyRecordNames.name(), row: rows_u32(types.view().record_names_len(), Col::TyRecordNames.name())? });
        }
        let tys = |col: Col| -> Result<Vec<PTy, Alloc<'a>>, E> {
            let n = u32_to_usize(self.rows(col));
            let mut v = Vec::try_with_capacity_in(n, alloc).map_err(|cause| E::Allocation { column: col.name(), cause })?;
            self.each(col, |g| {
                v.push(b.ty(g, u32::MAX)?);
                Ok(())
            })?;
            Ok(v)
        };
        let exprs = |col: Col| -> Result<Vec<ExprId, Alloc<'a>>, E> {
            let n = u32_to_usize(self.rows(col));
            let mut v = Vec::try_with_capacity_in(n, alloc).map_err(|cause| E::Allocation { column: col.name(), cause })?;
            self.each(col, |g| {
                v.push(ExprId(g.u32()?));
                Ok(())
            })?;
            Ok(v)
        };
        let questions = |col: Col| -> Result<Vec<Question, Alloc<'a>>, E> {
            let n = u32_to_usize(self.rows(col));
            let mut v = Vec::try_with_capacity_in(n, alloc).map_err(|cause| E::Allocation { column: col.name(), cause })?;
            self.each(col, |g| {
                v.push(get_question(g)?);
                Ok(())
            })?;
            Ok(v)
        };
        let soa_for = |col: Col| -> usize { u32_to_usize(self.rows(col)) };
        let expr_ty = tys(Col::ExprTy)?;
        let pat_ty = tys(Col::PatTy)?;
        let local_ty = tys(Col::LocalTy)?;
        let mut adjusts = Soa::try_with_capacity_in(soa_for(Col::Adjusts), alloc)
            .map_err(|cause| E::Allocation { column: Col::Adjusts.name(), cause })?;
        let mut last_adjustment = None;
        self.each(Col::Adjusts, |g| {
            let e = ExprId(g.u32()?);
            let (kind, residual) = get_adjust(g)?;
            let target = b.ty(g, u32::MAX)?;
            if residual {
                let Some(PNode::Union(members)) = types.view().get(target) else {
                    return Err(g.noncanonical());
                };
                if last_adjustment == Some(e) || e.0 >= self.rows(Col::ExprTy)
                    || matches!(kind, AdjustKind::UnionInject { variant } if variant >= members.len)
                {
                    return Err(g.noncanonical());
                }
                types.try_adjusts.try_push((e, kind, target))
                    .map_err(|r| E::Allocation { column: Col::Adjusts.name(), cause: r.why })?;
            } else {
                adjusts.push((e, kind, target));
            }
            last_adjustment = Some(e);
            Ok(())
        })?;
        let mut callees = Soa::try_with_capacity_in(soa_for(Col::Callees), alloc)
            .map_err(|cause| E::Allocation { column: Col::Callees.name(), cause })?;
        self.each(Col::Callees, |g| {
            let e = ExprId(g.u32()?);
            let k = g.key()?;
            callees.push((e, k, b.list(g)?));
            Ok(())
        })?;
        let mut expr_defs = Soa::try_with_capacity_in(soa_for(Col::ExprDefs), alloc)
            .map_err(|cause| E::Allocation { column: Col::ExprDefs.name(), cause })?;
        self.each(Col::ExprDefs, |g| {
            let e = ExprId(g.u32()?);
            expr_defs.push((e, get_def(g)?));
            Ok(())
        })?;
        let mut const_args = Soa::try_with_capacity_in(soa_for(Col::ConstArgs), alloc)
            .map_err(|cause| E::Allocation { column: Col::ConstArgs.name(), cause })?;
        self.each(Col::ConstArgs, |g| {
            let e = ExprId(g.u32()?);
            const_args.push((e, b.list(g)?));
            Ok(())
        })?;
        let mut pat_const_args = Soa::try_with_capacity_in(soa_for(Col::PatConstArgs), alloc)
            .map_err(|cause| E::Allocation { column: Col::PatConstArgs.name(), cause })?;
        self.each(Col::PatConstArgs, |g| {
            let p = PatId(g.u32()?);
            pat_const_args.push((p, b.list(g)?));
            Ok(())
        })?;
        let mut pat_defs = Soa::try_with_capacity_in(soa_for(Col::PatDefs), alloc)
            .map_err(|cause| E::Allocation { column: Col::PatDefs.name(), cause })?;
        self.each(Col::PatDefs, |g| {
            let p = PatId(g.u32()?);
            pat_defs.push((p, get_def(g)?));
            Ok(())
        })?;
        let mut union_pats = Soa::try_with_capacity_in(soa_for(Col::UnionPats), alloc)
            .map_err(|cause| E::Allocation { column: Col::UnionPats.name(), cause })?;
        self.each(Col::UnionPats, |g| {
            let p = PatId(g.u32()?);
            let tag = g.u8()?;
            let v = g.u32()?;
            let kind = match tag {
                0 => UnionPat::Variant(v),
                1 if v == 0 => UnionPat::Residual,
                _ => return Err(g.bad(tag)),
            };
            union_pats.push((p, kind));
            Ok(())
        })?;
        let mut fields = Soa::try_with_capacity_in(soa_for(Col::Fields), alloc)
            .map_err(|cause| E::Allocation { column: Col::Fields.name(), cause })?;
        self.each(Col::Fields, |g| {
            fields.push((ExprId(g.u32()?), g.u32()?, g.u32()?));
            Ok(())
        })?;
        let mut captures = Soa::try_with_capacity_in(soa_for(Col::Captures), alloc)
            .map_err(|cause| E::Allocation { column: Col::Captures.name(), cause })?;
        self.each(Col::Captures, |g| {
            let e = ExprId(g.u32()?);
            let p = PatId(g.u32()?);
            let t = g.u8()?;
            let k = match t {
                0 => CaptureKind::ByRef,
                1 => CaptureKind::ByMutRef,
                2 => CaptureKind::ByValue,
                _ => return Err(g.bad(t)),
            };
            captures.push((e, p, k));
            Ok(())
        })?;
        let mut capture_projs = Soa::try_with_capacity_in(soa_for(Col::CaptureProjs), alloc)
            .map_err(|cause| E::Allocation { column: Col::CaptureProjs.name(), cause })?;
        self.each(Col::CaptureProjs, |g| {
            let t = g.u8()?;
            if t > 2 {
                return Err(g.bad(t));
            }
            let v = g.u32()?;
            let f = g.u32()?;
            capture_projs.push((t, v, f, b.ty(g, u32::MAX)?));
            Ok(())
        })?;
        let mut capture_places = Soa::try_with_capacity_in(soa_for(Col::CapturePlaces), alloc)
            .map_err(|cause| E::Allocation { column: Col::CapturePlaces.name(), cause })?;
        let n_projs = Cast::<usize, u64>::widen(capture_projs.len());
        self.each(Col::CapturePlaces, |g| {
            let e = ExprId(g.u32()?);
            let p = PatId(g.u32()?);
            let start = g.u32()?;
            let len = g.u32()?;
            if u64::from(start) + u64::from(len) > n_projs {
                return Err(E::ListOutside { column: Col::CapturePlaces.name(), row: g.n, start, len });
            }
            let t = g.u8()?;
            let k = match t {
                0 => CaptureKind::ByRef,
                1 => CaptureKind::ByMutRef,
                2 => CaptureKind::ByValue,
                _ => return Err(g.bad(t)),
            };
            capture_places.push((e, p, start, len, k, b.ty(g, u32::MAX)?));
            Ok(())
        })?;
        let mut closures = Soa::try_with_capacity_in(soa_for(Col::Closures), alloc)
            .map_err(|cause| E::Allocation { column: Col::Closures.name(), cause })?;
        self.each(Col::Closures, |g| {
            let e = ExprId(g.u32()?);
            let t = g.u8()?;
            let kind = match t {
                0 => ClosureKind::Fn,
                1 => ClosureKind::FnMut,
                2 => ClosureKind::FnOnce,
                _ => return Err(g.bad(t)),
            };
            let sig = b.ty(g, u32::MAX)?;
            let places = b.opt_ty(g)?;
            let t = g.u8()?;
            let from = match t {
                0 => {
                    let expr = ExprId(g.u32()?);
                    let nth = g.u32()?;
                    let f = g.u8()?;
                    let some = bool_of(g, f)?;
                    let output = g.u32()?;
                    let ft = g.u8()?;
                    let has_trait = bool_of(g, ft)?;
                    let output_trait = g.key()?;
                    if (!some && output != 0) || (!has_trait && output_trait != ItemKey(0)) {
                        return Err(g.noncanonical());
                    }
                    SigFrom::Clause { expr, nth, output: some.then_some(output), output_trait: has_trait.then_some(output_trait) }
                }
                1 => SigFrom::Written,
                2 => SigFrom::Inferred,
                3 => SigFrom::Object,
                4 => SigFrom::FnPtr,
                5 => {
                    let ot = g.u8()?;
                    let oe = ExprId(g.u32()?);
                    let on_root = g.u32()?;
                    let origin = match ot {
                        0 => SupertraitOrigin::Clause { expr: oe, nth: on_root },
                        1 if on_root == 0 => SupertraitOrigin::Object { expr: oe },
                        2 if oe == ExprId(0) && on_root == 0 => SupertraitOrigin::Other,
                        _ => return Err(g.bad(ot)),
                    };
                    let trait_ = g.key()?;
                    let nth = g.u32()?;
                    let f = g.u8()?;
                    let some = bool_of(g, f)?;
                    let out_t = g.key()?;
                    let out_n = g.u32()?;
                    if !some && (out_t != ItemKey(0) || out_n != 0) {
                        return Err(g.noncanonical());
                    }
                    SigFrom::Supertrait { origin, trait_, nth, output: some.then_some((out_t, out_n)) }
                }
                _ => return Err(g.bad(t)),
            };
            closures.push((e, kind, sig, places, from));
            Ok(())
        })?;
        let mut hidden = Vec::try_with_capacity_in(u32_to_usize(self.rows(Col::Hidden)), alloc)
            .map_err(|cause| E::Allocation { column: Col::Hidden.name(), cause })?;
        self.each(Col::Hidden, |g| {
            let k = g.key()?;
            hidden.push((k, b.ty(g, u32::MAX)?));
            Ok(())
        })?;
        let promoted = exprs(Col::Promoted)?;
        let mut coroutine_witnesses = Vec::try_with_capacity_in(u32_to_usize(self.rows(Col::CoroutineWitnesses)), alloc)
            .map_err(|cause| E::Allocation { column: Col::CoroutineWitnesses.name(), cause })?;
        self.each(Col::CoroutineWitnesses, |g| {
            let e = ExprId(g.u32()?);
            let t = g.u8()?;
            let w = match t {
                0 => CoroutineWitness::NeedsCapturePlaces,
                1 => CoroutineWitness::NeedsSavedLocals,
                2 => CoroutineWitness::Complete,
                _ => return Err(g.bad(t)),
            };
            coroutine_witnesses.push((e, w));
            Ok(())
        })?;
        let mut awaited = Vec::try_with_capacity_in(u32_to_usize(self.rows(Col::Awaited)), alloc)
            .map_err(|cause| E::Allocation { column: Col::Awaited.name(), cause })?;
        self.each(Col::Awaited, |g| {
            let e = ExprId(g.u32()?);
            awaited.push((e, b.ty(g, u32::MAX)?));
            Ok(())
        })?;
        let mut selected: Vec<Projected, Alloc<'a>> = Vec::try_with_capacity_in(u32_to_usize(self.rows(Col::Selected)), alloc)
            .map_err(|cause| E::Allocation { column: Col::Selected.name(), cause })?;
        self.each(Col::Selected, |g| {
            let expr = ExprId(g.u32()?);
            let at = g.u32()?;
            let trait_ = g.key()?;
            let f = g.u8()?;
            let has_name = bool_of(g, f)?;
            // each checks expression order. Within a call, writeback numbers
            // rows from zero and selected_at relies on a named prefix.
            if let Some(prev) = selected.last().filter(|prev| prev.expr == expr) {
                if prev.at.checked_add(1) != Some(at) || (prev.name.is_none() && has_name) {
                    return Err(g.noncanonical());
                }
            } else if at != 0 {
                return Err(g.noncanonical());
            }
            let name = Name(g.u64()?);
            if !has_name && name != Name(0) {
                return Err(g.noncanonical());
            }
            let args = b.list(g)?;
            let f = g.u8()?;
            let global_env = bool_of(g, f)?;
            let t = g.u8()?;
            let sel = match t {
                0 => Selected::Impl { imp: g.key()?, args: b.list(g)? },
                1 => Selected::Generic,
                2 => Selected::NotImpl,
                3 => Selected::Unanswered,
                4 => Selected::ParamEnv { clause: g.u32()? },
                5 => Selected::OpaqueBound,
                6 => Selected::ObjectBound,
                7 => Selected::Builtin,
                _ => return Err(g.bad(t)),
            };
            selected.push(Projected { expr, at, trait_, name: has_name.then_some(name), args, global_env, selected: sel });
            Ok(())
        })?;
        let mut fru_fields = Soa::try_with_capacity_in(soa_for(Col::FruFields), alloc)
            .map_err(|cause| E::Allocation { column: Col::FruFields.name(), cause })?;
        self.each(Col::FruFields, |g| {
            let e = ExprId(g.u32()?);
            let i = g.u32()?;
            fru_fields.push((e, i, b.ty(g, u32::MAX)?));
            Ok(())
        })?;
        let mut default_fields = Soa::try_with_capacity_in(soa_for(Col::DefaultFields), alloc)
            .map_err(|cause| E::Allocation { column: Col::DefaultFields.name(), cause })?;
        self.each(Col::DefaultFields, |g| {
            default_fields.push((ExprId(g.u32()?), g.u32()?, g.key()?));
            Ok(())
        })?;
        let index_mut = exprs(Col::IndexMut)?;
        let bounds_elided = exprs(Col::BoundsElided)?;
        let mut call_using_args = Vec::try_with_capacity_in(u32_to_usize(self.rows(Col::CallUsingArgs)), alloc)
            .map_err(|cause| E::Allocation { column: Col::CallUsingArgs.name(), cause })?;
        self.each(Col::CallUsingArgs, |g| {
            let call = ExprId(g.u32()?);
            let ordinal = g.u32()?;
            let binding = PatId(g.u32()?);
            let tag = g.u8()?;
            let target_ty = b.ty(g, u32::MAX)?;
            let fn_key = g.key()?;
            if !matches!(tag, 5..=8) && fn_key != ItemKey(0) {
                return Err(g.noncanonical());
            }
            let pass = match tag {
                0 => UsingPassMode::CopyLocal,
                1 => UsingPassMode::Borrow { mutbl: Mutbl::Not },
                2 => UsingPassMode::Borrow { mutbl: Mutbl::Mut },
                3 => UsingPassMode::Reborrow { mutbl: Mutbl::Not },
                4 => UsingPassMode::Reborrow { mutbl: Mutbl::Mut },
                5 => UsingPassMode::Convert { fn_key, reborrow: false },
                6 => UsingPassMode::Convert { fn_key, reborrow: true },
                7 => UsingPassMode::CanonicalDefault { witness_adt: fn_key, by_ref: false },
                8 => UsingPassMode::CanonicalDefault { witness_adt: fn_key, by_ref: true },
                9 => UsingPassMode::Unsize { reborrow: false },
                10 => UsingPassMode::Unsize { reborrow: true },
                t => return Err(E::Tag { column: Col::CallUsingArgs.name(), row: g.n, tag: t }),
            };
            call_using_args.push(ResolvedUsingArg { call, ordinal, binding, pass, target_ty });
            Ok(())
        })?;
        let mut local_region_owners = Vec::try_with_capacity_in(u32_to_usize(self.rows(Col::LocalRegionOwners)), alloc)
            .map_err(|cause| E::Allocation { column: Col::LocalRegionOwners.name(), cause })?;
        self.each(Col::LocalRegionOwners, |g| {
            local_region_owners.push((PatId(g.u32()?), PatId(g.u32()?)));
            Ok(())
        })?;
        let needs_questions = questions(Col::NeedQuestions)?;
        let needs_missing = questions(Col::NeedMissing)?;
        let first = questions(Col::NeedFirst)?;
        Ok(Checked {
            types,
            expr_ty,
            pat_ty,
            local_ty,
            adjusts,
            callees,
            expr_defs,
            const_args,
            pat_const_args,
            pat_defs,
            union_pats,
            fields,
            captures,
            capture_places,
            capture_projs,
            closures,
            diags: Vec::new_in(alloc),
            why: Vec::new_in(alloc),
            reads: ReadList { rows: Soa::new_in(alloc) },
            needs: Needs { questions: needs_questions, missing: needs_missing, first: first.first().copied() },
            suggests: Suggests::new_in(alloc),
            hidden,
            promoted,
            stalled: Vec::new_in(alloc),
            coroutine_witnesses,
            awaited,
            selected,
            fru_fields,
            default_fields,
            index_mut,
            bounds_elided,
            call_using_args,
            local_region_owners,
            findings: Vec::new_in(alloc),
            undecided: Vec::new_in(alloc),
            inferred_output: None,
            suspends: false,
        })
    }
}

/// The owned [`Checked`] of the record `bytes`, in `alloc` ([`CheckedRecord::open`], then
/// [`CheckedRecord::checked_in`]).
pub fn decode<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Result<Checked<'a>, CheckedRecordError> {
    CheckedRecord::open(bytes)?.checked_in(alloc)
}
