//! Impl selection by need: `World::impls_of(trait, shape)` and `World::inherent(shape, name)`
//! lower only the impls that can answer them.
//!
//! [`Buckets::new_in`] reads every impl header of the program's [`Index`] as written, lowering
//! none: the header is parsed, its trait path and the outermost constructor of its self type
//! are resolved through the names library, and the impl is filed under (trait, [`Shape`]).
//! An impl whose self type's head is no constructor read here (a parameter: a blanket impl; an
//! qualified path, `dyn`, a fn pointer, a path that names nothing; an alias is followed to its
//! type) is filed under its trait's "any" list; one whose trait path does not resolve to a
//! trait under "unread" by its self type's shape (or unread "any"), and one whose header does
//! not parse under unread "blind". A trait question's candidates are its trait's and shape's
//! list, the trait's "any" list, unread at its shape, unread "any" and blind; an inherent
//! question's take blind only: a superset of the impls that can apply, so filing never
//! leaves an impl out. An impl whose self type is written as a path read to no constructor (a
//! path that names nothing: its header is refused) is in an "any" list but, by the coherence
//! rules, a candidate only where the asked self type can be its crate's local type
//! ([`PathSelf`], [`Homes::local`]). The check loop lowers the candidates' headers,
//! then [`Buckets::answer`] keeps those whose lowered header matches, and the answer is kept.

use core::cell::{OnceCell, Ref, RefCell, RefMut};
use std::alloc::Global;
use std::boxed::Box;
use std::format;
use std::string::{String, ToString};
use std::vec::Vec;

use blaze_hash::{HashMap, HashSet, cap::{Map, Set}};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::Covariant;
use blaze_id::ItemKey as LibKey;
use blaze_zir::body::machine::sig;
use blaze_zir::body::{ZirBodyView, form as lf, head};
use blaze_scope::items_record::{ImplRow, SelfHead};
use blaze_scope::resolve::Names;
use blaze_surface::{FloatWidth, ImplFlags, IntWidth, UintWidth};
#[cfg(test)]
use blaze_ty::{ImplId, SelfShapeKey, TraitId};
use blaze_typeck::{AssocItem, AssocKind, FloatTy, IntTy, ItemKey, Mutbl, Name, PNode, PTy, PTys, Shape, UintTy};

use super::heads::{CoherenceMarks, HeadError, Store, Want, with_lowered};
use super::tables::view::BodyHeadFacts;
use super::index::Index;
use super::keys::{Keys, checker_of};
use super::linked::{Linked, RootsError};
use super::rows::Rows;
use super::source::NamesSource;
use super::types::{PRIMS, children_into, path_texts};
use crate::resolve::{Kind, Ns, ResolveError};

mod asked;
mod by_trait;
mod records;
#[path = "scoped_traits.rs"]
pub mod scoped_traits;

use scoped_traits::{DisciplinePlan, ScopedWitnessTable, TraitDiscipline, WitnessResolution, check_canonical_impl_ownership};

pub use asked::{Ask, BucketRead, INCOHERENT_FACT, UNFILED_LIST};
pub use records::{
    BucketReadUnion, SharedAnyFilter, SharedPages,
    AdmitError, BucketSource, ImplChunk, ImplQuestionError, ImplShelf, ImplShelfOpts, ImplTables, ImplTablesDone, ImplTablesFailed, ItemsIndex, NoTables, ShelfError, ShelfSource, ShelvedTwice, TRAIT_HELD, TableSet, TablesError, TablesReadError, bucket_cell, cell_read, check_framed, cells_of, file_impl_rows_chunk, finish_impl_tables, framed,
    impl_tables_name, impl_tables_out, impl_tables_task, row_answers, row_digest, rows_key, trait_cell, write_impl_tables,
};

/// A candidate impl whose header the store does not hold when the answer is made, or an
/// inherent impl's fn whose signature it does not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unfilled {
    Impl(LibKey),
    Fn(ItemKey),
    /// The crates a checked body sees could not be told ([`Unseen`]): its trait questions are
    /// not answered, never answered over the whole program.
    Sight(Unseen),
}

/// Whose impls a trait question's answer is made from: the key's third part (rule 21: the
/// crates seen are an input of the answer, so they are in its key).
///
/// The rule: a body of crate C is checked against the impls of C and of the crates C links
/// (its dependency closure, front2 linked.rs), never of a crate that depends on C. Coherence
/// makes that set complete for every goal C's text can write (the Reference, "Orphan rules":
/// an impl of a crate downstream of C names one of its OWN types or traits, which C's text
/// cannot name); seeing more only lets an inference variable of C's body meet an impl it
/// could never mean. rustc checks core's bodies seeing core's impls alone, so `v ==
/// (ErrorKind::NotFound as _)` in core's `from_prim!` infers `_ = u32` from `impl PartialEq for
/// u32`, the one impl of `u32: PartialEq<?T>`; a program that also links a crate with `impl
/// PartialEq<Mine> for u32` made that goal ambiguous in the walk and the cast E0282 (lane RF13,
/// 2026-11-18: the entry programs refused core's `<impl ErrorKind>::from_prim`).
///
/// A question at ground arguments after checking (an instance's resolution, a borrow check,
/// a test entry) sees the whole program: a downstream type may be there (`[Mine]::contains`
/// asks `Mine: PartialEq` in core's generic body), and no inference variable is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Seen {
    /// Every crate of the program: a question at ground arguments (`Reveal::All`).
    Program,
    /// The crate's and the crates it links: a body of that crate checked (`Reveal::InBody`).
    From(usize),
}

/// Why the crates a checked body sees were not told (rule 19: the crate or module named).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unseen {
    /// The body's module is of no crate of the names.
    NoCrate { module: LibKey },
    /// The names source did not answer the crate's links (records: a fact filed in its log).
    NotAnswered { krate: usize },
    /// The crate is no crate of the names.
    Roots(RootsError),
    /// A read list of a body of the crate holds an impl question's bucket rows, and no sight of
    /// the crate was made ([`Buckets::sight_made`]): the question was answered on a path that
    /// did not ask [`Buckets::sight`].
    NotMade { krate: usize },
}

impl Seen {
    /// What a body checked in `module` sees (`Reveal::InBody`, front2 world_items.rs): its
    /// crate's, by the module key's prefix (no record is read).
    pub fn of_checked_body<'n, S: NamesSource<'n>>(names: S, module: LibKey) -> Result<Seen, Unseen> {
        names.crate_of(module).map(Seen::From).ok_or(Unseen::NoCrate { module })
    }
}

impl core::fmt::Display for Unseen {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unseen::NoCrate { module } => write!(f, "the checked body's module {module:x} is of no crate, so the impls it sees (its crate's dependency closure) are not known"),
            Unseen::NotAnswered { krate } => write!(f, "the crates crate {krate} links were not answered by the names source, so the impls its bodies see are not known"),
            Unseen::Roots(e) => write!(f, "the impls a checked body sees: {e}"),
            Unseen::NotMade { krate } => write!(f, "a read list of a body of crate {krate} holds impl bucket rows, and no sight of the crate was made (front2 buckets.rs `Buckets::sight_made`)"),
        }
    }
}

/// The crates one trait question's answer may hold impls of ([`Seen`]): every crate, or a
/// crate's dependency closure.
#[derive(Clone, Copy)]
pub struct Sight<'l> {
    pub seen: Seen,
    /// `None`: every crate of the source.
    row: Option<&'l SightRow>,
}

/// One crate's sight, made once a [`Buckets`] ([`Buckets::sight`]).
///
/// WHERE IT COMES FROM, so that it adds no read (rule 77; lane RF13, 2026-11-18): the crates a
/// body sees are a function of the crate list (the unit graph), never of a names record.
/// - Over records, crate 0 is the crate whose check scope the records ARE (blaze-world
///   check_scope.rs, the one rule of which crates a body sees: blaze-cli engine_bodies.rs
///   `scope_of` puts the member at 0 and its scope after it; a program's records put the
///   program at 0 and the crates it links after it): it sees every crate of them, which the
///   crate list alone says. Before, the sight was asked of the names source's link closure
///   (`NamesSource::linked`), which over the read-only view (front2 tables/view.rs) records
///   every crate's names and items WHOLE: every body that asked a trait question read every
///   crate's `CrateScope` whole, so any names edit entered it (blaze-cli
///   engine_edit_rows_tests.rs R6, R8, R10, R11; engine_scope_reads_tests.rs, four cases).
/// - Over the solved names, the link closure (front2 linked.rs `Linked`, the names path's
///   reading of the same rule over the in-memory crate graph): no record, so no read.
/// - Over records, a crate other than 0 (a dependency's body checked over a program's records:
///   tests only; the engine checks members, each over its own scope): the link closure, which
///   reads names whole (owed, stated: the end form is the unit graph's edges handed to the
///   records, blaze-world crate_list.rs `CrateGraph::deps`).
struct SightRow {
    /// `None`: every crate of the records.
    closure: Option<Linked<'static>>,
    /// The first 16 bytes of each seen crate's key, sorted: what a read-list row names a crate
    /// by (buckets/asked.rs [`BucketRead::krate`]). Empty when `closure` is `None`.
    ids: Covariant<'static, CapVec<u128>>,
}

/// The first 16 bytes of a crate's key, big-endian: [`BucketRead::krate`]'s form.
fn crate_id(key: blaze_id::CrateItemKey) -> u128 {
    let mut first = [0u8; 16];
    for (byte, src) in first.iter_mut().zip(key.0.0.iter()) {
        *byte = *src;
    }
    u128::from_be_bytes(first)
}

impl SightRow {
    /// Crate `krate`'s sight over `names` (the type's docs); the closure in `alloc`.
    fn of<'n, S: NamesSource<'n>>(names: S, krate: usize, alloc: blaze_own::Alloc<'static>) -> Result<SightRow, Unseen> {
        if krate >= names.crate_count() {
            return Err(Unseen::NotAnswered { krate });
        }
        let mut ids = Covariant::new(CapVec::new(), alloc);
        if names.solved().is_none() && krate == 0 {
            return Ok(SightRow { closure: None, ids });
        }
        let linked = match names.linked(&[krate], alloc) {
            None => return Err(Unseen::NotAnswered { krate }),
            Some(Err(e)) => return Err(Unseen::Roots(e)),
            Some(Ok(linked)) => linked,
        };
        // The crate graph: no record is read (`NamesSource::crate_key`).
        for c in linked.crates() {
            let Some(key) = names.crate_key(c) else { return Err(Unseen::NotAnswered { krate: c }) };
            with alloc = alloc {
                ids.push(crate_id(key));
            }
        }
        ids.sort_unstable();
        Ok(SightRow { closure: Some(linked), ids })
    }
}

impl Sight<'_> {
    /// The whole program's.
    pub const PROGRAM: Sight<'static> = Sight { seen: Seen::Program, row: None };

    /// Whether an impl written in `krate` may answer: an impl of no known crate stays, as
    /// [`BucketIndex::trait_candidates`]'s home keeps it (the wide side: a refusal, if any,
    /// never a dropped impl).
    pub fn sees(&self, krate: Option<usize>) -> bool {
        match (self.row.and_then(|row| row.closure.as_ref()), krate) {
            (Some(linked), Some(c)) => linked.links(c),
            (None, _) | (Some(_), None) => true,
        }
    }

    /// Whether a read-list row of an impl question belongs to this sight's answer: a fact of
    /// the whole graph (`krate` 0: the incoherent crates) always; a crate's bucket only when the
    /// crate is seen. A bucket of a crate the body does not see cannot move its answer
    /// ([`Buckets::answer`] takes none of its impls), so it is no read of the body.
    pub fn sees_read(&self, read: &BucketRead) -> bool {
        match self.row {
            Some(SightRow { closure: Some(_), ids }) => read.krate == 0 || ids.binary_search(&read.krate).is_ok(),
            None | Some(SightRow { closure: None, .. }) => true,
        }
    }
}

impl core::fmt::Display for Unfilled {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unfilled::Impl(k) => write!(f, "the candidate impl {k:x} has no header in the store when its question is answered"),
            Unfilled::Fn(k) => write!(f, "the inherent impl fn {k:?} has no `self` flag in its impl's head when its question is answered"),
            Unfilled::Sight(why) => write!(f, "{why}"),
        }
    }
}

/// A concrete fixed-width primitive self-type head shared by `buckets/asked.rs` and
/// `buckets/records.rs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PrimShape {
    Bool,
    Char,
    Str,
    Int(IntWidth),
    Uint(UintWidth),
    Float(FloatWidth),
}

impl PrimShape {
    /// Every fixed-width signed and unsigned integer primitive (`Shape::AnyInt`).
    pub(super) const ALL_INTS: [PrimShape; 12] = [
        PrimShape::Int(IntWidth::Isize),
        PrimShape::Int(IntWidth::I8),
        PrimShape::Int(IntWidth::I16),
        PrimShape::Int(IntWidth::I32),
        PrimShape::Int(IntWidth::I64),
        PrimShape::Int(IntWidth::I128),
        PrimShape::Uint(UintWidth::Usize),
        PrimShape::Uint(UintWidth::U8),
        PrimShape::Uint(UintWidth::U16),
        PrimShape::Uint(UintWidth::U32),
        PrimShape::Uint(UintWidth::U64),
        PrimShape::Uint(UintWidth::U128),
    ];

    /// Every fixed-width floating-point primitive (`Shape::AnyFloat`).
    pub(super) const ALL_FLOATS: [PrimShape; 4] = [
        PrimShape::Float(FloatWidth::F16),
        PrimShape::Float(FloatWidth::F32),
        PrimShape::Float(FloatWidth::F64),
        PrimShape::Float(FloatWidth::F128),
    ];

    /// The builtin type name looked up in `blaze_scope::builtin_type`.
    pub(super) const fn builtin_name(self) -> &'static str {
        match self {
            PrimShape::Bool => "bool",
            PrimShape::Char => "char",
            PrimShape::Str => "str",
            PrimShape::Int(w) => match w {
                IntWidth::Isize => "isize",
                IntWidth::I8 => "i8",
                IntWidth::I16 => "i16",
                IntWidth::I32 => "i32",
                IntWidth::I64 => "i64",
                IntWidth::I128 => "i128",
            },
            PrimShape::Uint(w) => match w {
                UintWidth::Usize => "usize",
                UintWidth::U8 => "u8",
                UintWidth::U16 => "u16",
                UintWidth::U32 => "u32",
                UintWidth::U64 => "u64",
                UintWidth::U128 => "u128",
            },
            PrimShape::Float(w) => match w {
                FloatWidth::F16 => "f16",
                FloatWidth::F32 => "f32",
                FloatWidth::F64 => "f64",
                FloatWidth::F128 => "f128",
            },
        }
    }

    /// The checker [`Shape`] for this primitive.
    pub(super) const fn checker_shape(self) -> Shape {
        match self {
            PrimShape::Bool => Shape::Bool,
            PrimShape::Char => Shape::Char,
            PrimShape::Str => Shape::Str,
            PrimShape::Int(w) => Shape::Int(match w {
                IntWidth::Isize => IntTy::Isize,
                IntWidth::I8 => IntTy::I8,
                IntWidth::I16 => IntTy::I16,
                IntWidth::I32 => IntTy::I32,
                IntWidth::I64 => IntTy::I64,
                IntWidth::I128 => IntTy::I128,
            }),
            PrimShape::Uint(w) => Shape::Uint(match w {
                UintWidth::Usize => UintTy::Usize,
                UintWidth::U8 => UintTy::U8,
                UintWidth::U16 => UintTy::U16,
                UintWidth::U32 => UintTy::U32,
                UintWidth::U64 => UintTy::U64,
                UintWidth::U128 => UintTy::U128,
            }),
            PrimShape::Float(w) => Shape::Float(match w {
                FloatWidth::F16 => FloatTy::F16,
                FloatWidth::F32 => FloatTy::F32,
                FloatWidth::F64 => FloatTy::F64,
                FloatWidth::F128 => FloatTy::F128,
            }),
        }
    }

    /// The impl-table [`blaze_surface::Shape`] for this primitive.
    pub(super) const fn surface_shape(self) -> blaze_surface::Shape {
        match self {
            PrimShape::Bool => blaze_surface::Shape::Bool,
            PrimShape::Char => blaze_surface::Shape::Char,
            PrimShape::Str => blaze_surface::Shape::Str,
            PrimShape::Int(w) => blaze_surface::Shape::Int(w),
            PrimShape::Uint(w) => blaze_surface::Shape::Uint(w),
            PrimShape::Float(w) => blaze_surface::Shape::Float(w),
        }
    }
}

/// Extra integer widths shared by both indexes. The standard widths already have named heads.
fn arbitrary_widths() -> impl Iterator<Item = core::num::NonZeroU8> {
    (1..=127).filter(|&bits| IntTy::is_arbitrary_width(bits)).filter_map(core::num::NonZeroU8::new)
}

/// Non-nominal shapes with a dedicated impl-table bucket. Arbitrary integers also have
/// items-record builtin keys; the other shapes use `Head::Any` and unfiled rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TableOnlyShape {
    IntBits(core::num::NonZeroU8),
    UintBits(core::num::NonZeroU8),
    Pat,
    FnPtr(u32),
    Closure,
    DynMarker,
}

impl TableOnlyShape {
    pub(super) const fn surface_shape(self) -> blaze_surface::Shape {
        match self {
            TableOnlyShape::IntBits(w) => blaze_surface::Shape::IntBits(w),
            TableOnlyShape::UintBits(w) => blaze_surface::Shape::UintBits(w),
            TableOnlyShape::Pat => blaze_surface::Shape::Pat,
            TableOnlyShape::FnPtr(n) => blaze_surface::Shape::FnPtr(n),
            TableOnlyShape::Closure => blaze_surface::Shape::Closure,
            TableOnlyShape::DynMarker => blaze_surface::Shape::DynMarker,
        }
    }
}

/// Canonical exhaustive head classification of a checker [`Shape`] shared by both
/// `buckets/asked.rs` (items-record bucket lookup) and `buckets/records.rs` (impl-table writing
/// and lookup) so the two paths can never drift.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ShapeHead {
    /// A concrete fixed-width primitive (`bool`, `char`, `str`, `i*`, `u*`, `f*`).
    Primitive(PrimShape),
    /// `{integer}`: expands to [`PrimShape::ALL_INTS`] and both signs of [`arbitrary_widths`].
    AnyInt,
    /// `{float}`: expands to [`PrimShape::ALL_FLOATS`].
    AnyFloat,
    /// `!`.
    Never,
    /// `(T0, ..., Tn-1)`.
    Tuple(u32),
    /// `&T` / `&mut T`.
    Ref(Mutbl),
    /// `*const T` / `*mut T`.
    Ptr(Mutbl),
    /// `[T; N]`.
    Array,
    /// `[T]`.
    Slice,
    /// A definition-headed shape keyed by its item's library key: nominal ADTs (`Shape::Adt`),
    /// extern types (`Shape::Foreign`), and principal trait objects (`Shape::Dynamic(Some)`).
    Def(ItemKey),
    /// A concrete shape with an impl-table bucket outside the fixed primitive list.
    TableOnly(TableOnlyShape),
    /// A shape with no dedicated bucket in either index (`FnDef`, `Param`, `Opaque`, structural
    /// `Record`/`Union`, or `OutRef`).
    Placeholder,
}

/// Exhaustively classifies a checker [`Shape`] into its canonical [`ShapeHead`].
/// New variants must be handled here so `asked.rs` and `records.rs` stay in lockstep.
pub(super) fn classify_shape_head(shape: &Shape) -> ShapeHead {
    match *shape {
        Shape::Bool => ShapeHead::Primitive(PrimShape::Bool),
        Shape::Char => ShapeHead::Primitive(PrimShape::Char),
        Shape::Str => ShapeHead::Primitive(PrimShape::Str),
        Shape::Int(i) => match i {
            IntTy::Isize => ShapeHead::Primitive(PrimShape::Int(IntWidth::Isize)),
            IntTy::I8 => ShapeHead::Primitive(PrimShape::Int(IntWidth::I8)),
            IntTy::I16 => ShapeHead::Primitive(PrimShape::Int(IntWidth::I16)),
            IntTy::I32 => ShapeHead::Primitive(PrimShape::Int(IntWidth::I32)),
            IntTy::I64 => ShapeHead::Primitive(PrimShape::Int(IntWidth::I64)),
            IntTy::I128 => ShapeHead::Primitive(PrimShape::Int(IntWidth::I128)),
            IntTy::Bits(w) => ShapeHead::TableOnly(TableOnlyShape::IntBits(w)),
        },
        Shape::Uint(u) => match u {
            UintTy::Usize => ShapeHead::Primitive(PrimShape::Uint(UintWidth::Usize)),
            UintTy::U8 => ShapeHead::Primitive(PrimShape::Uint(UintWidth::U8)),
            UintTy::U16 => ShapeHead::Primitive(PrimShape::Uint(UintWidth::U16)),
            UintTy::U32 => ShapeHead::Primitive(PrimShape::Uint(UintWidth::U32)),
            UintTy::U64 => ShapeHead::Primitive(PrimShape::Uint(UintWidth::U64)),
            UintTy::U128 => ShapeHead::Primitive(PrimShape::Uint(UintWidth::U128)),
            UintTy::Bits(w) => ShapeHead::TableOnly(TableOnlyShape::UintBits(w)),
        },
        Shape::Float(f) => ShapeHead::Primitive(PrimShape::Float(match f {
            FloatTy::F16 => FloatWidth::F16,
            FloatTy::F32 => FloatWidth::F32,
            FloatTy::F64 => FloatWidth::F64,
            FloatTy::F128 => FloatWidth::F128,
        })),
        Shape::AnyInt => ShapeHead::AnyInt,
        Shape::AnyFloat => ShapeHead::AnyFloat,
        Shape::Never => ShapeHead::Never,
        Shape::Tuple(n) => ShapeHead::Tuple(n),
        Shape::Ref(m) => ShapeHead::Ref(m),
        Shape::Ptr(m) => ShapeHead::Ptr(m),
        Shape::Array => ShapeHead::Array,
        Shape::Slice => ShapeHead::Slice,
        Shape::Adt(k) | Shape::Foreign(k) | Shape::Dynamic(Some(k)) => ShapeHead::Def(k),
        Shape::Pat => ShapeHead::TableOnly(TableOnlyShape::Pat),
        Shape::FnPtr(n) => ShapeHead::TableOnly(TableOnlyShape::FnPtr(n)),
        Shape::Closure => ShapeHead::TableOnly(TableOnlyShape::Closure),
        Shape::Dynamic(None) => ShapeHead::TableOnly(TableOnlyShape::DynMarker),
        Shape::FnDef(_)
        | Shape::Param
        | Shape::Opaque(_)
        | Shape::Record(..)
        | Shape::Union(_)
        | Shape::OutRef => ShapeHead::Placeholder,
    }
}

/// The shape a lowered self type is matched by; `None` for a parameter (a blanket impl).
pub(crate) fn shape_of(t: PTys<'_>, p: PTy) -> Option<Shape> {
    Some(match *t.get(p)? {
        PNode::Bool => Shape::Bool,
        PNode::Char => Shape::Char,
        PNode::Int(i) => Shape::Int(i),
        PNode::Uint(u) => Shape::Uint(u),
        PNode::Float(f) => Shape::Float(f),
        PNode::Str => Shape::Str,
        PNode::Never => Shape::Never,
        PNode::Tuple(l) => Shape::Tuple(l.len),
        PNode::Record(s, l) => Shape::Record(s.0, l.len),
        PNode::Union(l) => Shape::Union(l.len),
        PNode::Ref(m, _) => Shape::Ref(m),
        PNode::OutRef(_) => Shape::OutRef,
        PNode::Ptr(m, _) => Shape::Ptr(m),
        PNode::Array(..) => Shape::Array,
        PNode::Slice(_) => Shape::Slice,
        PNode::Pat(..) => Shape::Pat,
        PNode::Adt(k, _) => Shape::Adt(k),
        PNode::Foreign(k) => Shape::Foreign(k),
        PNode::FnDef(k, _) => Shape::FnDef(k),
        PNode::FnPtr(l, _) => Shape::FnPtr(l.len.saturating_sub(1)),
        PNode::Opaque(k, _) => Shape::Opaque(k),
        PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } => Shape::Closure,
        // A const generic's value is no type: never an impl's self type.
        PNode::Param(_) | PNode::Alias { .. } | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_) => return None,
        PNode::Dynamic(l) => Shape::Dynamic(blaze_typeck::object_principal(t, l)),
        PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => return None,
    })
}

/// The extra query answered by each concrete numeric head, before and after lowering.
fn numeric_group(shape: Shape) -> Option<Shape> {
    if matches!(shape, Shape::Int(_) | Shape::Uint(_)) {
        Some(Shape::AnyInt)
    } else if matches!(shape, Shape::Float(_)) {
        Some(Shape::AnyFloat)
    } else {
        None
    }
}

/// A blanket answers every query. Concrete heads must match in full or by numeric family.
fn fits(of: Option<Shape>, asked: Shape) -> bool {
    of.map_or(true, |head| head == asked || numeric_group(head) == Some(asked))
}

/// The shape of a primitive type's name.
fn prim_shape(name: &str) -> Option<Shape> {
    let (_, n) = PRIMS.iter().find(|(p, _)| *p == name)?;
    Some(match *n {
        PNode::Bool => Shape::Bool,
        PNode::Char => Shape::Char,
        PNode::Int(i) => Shape::Int(i),
        PNode::Uint(u) => Shape::Uint(u),
        PNode::Float(f) => Shape::Float(f),
        PNode::Str => Shape::Str,
        PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..)
        | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
        | PNode::Adt(..) | PNode::Foreign(_) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Opaque(..)
        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
        | PNode::Alias { .. } | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
        | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
        | PNode::ExAuto(_) => return None,
    })
}

/// Where a header as written files its impl.
enum Filed {
    /// Its trait, its self type's shape, and whether the trait is written with no arguments.
    Trait(ItemKey, Option<Shape>, bool),
    Inherent(Option<Shape>),
    /// Unread, with its self type's constructor where that was read: a trait impl whose trait
    /// path fails is still only a candidate at its self type's shape.
    Unread(Unread, Option<Shape>),
    /// Its self type is a builtin the checker has no type for (blaze's `i80`): no question
    /// the checker asks is at it, so it is filed nowhere (counted).
    NoCheckerType,
    /// A negative impl `impl !Trait for T` (the trait's key): never a candidate of a goal
    /// `T: Trait`, which no impl can then meet (coherence keeps a positive impl from
    /// overlapping it); for an auto trait it decides that the auto rule does not apply, which
    /// the checker does not read yet: the caller makes it a gap of such a question. With its
    /// self type's shape where that was read (an impl table files it there: records.rs).
    Negative(ItemKey, Option<Shape>),
}

/// Why an impl's header could not be filed by its trait: each impl filed so is a candidate of
/// every question, so each class is a cost to remove at its home.
#[derive(Clone, Debug)]
pub enum Unread {
    /// The names library holds no text for the impl.
    NoText,
    /// The names library holds no text for the impl, and its row's tokens say it is a trait
    /// impl ([`textless`]).
    NoTextTrait,
    /// The header did not lower.
    Unlowered,
    /// Its generic parameters were refused (`generic_names`).
    Generics,
    /// The trait as written is no path.
    TraitNotAPath,
    /// The trait path's segments could not be read.
    PathUnread,
    /// The names library's answer for the trait path, in the impl's module.
    Resolve { path: Box<str>, why: ResolveError },
    /// The path named something other than a trait, or named only a prefix.
    NotATrait { path: Box<str>, kind: Kind, consumed: u32, written: u32 },
    /// Where the trait path's tokens are read could not be told (their marks were lost, or
    /// the mark names a site this build does not hold): `why` says which (item_site.rs).
    Site { path: Box<str>, why: Box<str> },
    /// Read back from an impl table (records.rs): a row holds whether it is a trait impl and
    /// its class ([`Unread::why_byte`]), not the path or the refusal.
    Indexed { trait_impl: bool, class: u8 },
}

impl Unread {
    /// Whether the impl is known to be a trait impl (its trait path was written; only the
    /// path failed).
    fn is_trait_impl(&self) -> bool {
        matches!(self, Unread::NoTextTrait | Unread::TraitNotAPath | Unread::PathUnread | Unread::Resolve { .. } | Unread::NotATrait { .. } | Unread::Site { .. } | Unread::Indexed { trait_impl: true, .. })
    }

    /// The class as an impl row's why byte ([`blaze_surface::ImplFlags::why`]): never 0.
    fn why_byte(&self) -> u8 {
        match self {
            Unread::NoText => 1,
            Unread::NoTextTrait => 2,
            Unread::Unlowered => 3,
            Unread::Generics => 4,
            Unread::TraitNotAPath => 5,
            Unread::PathUnread => 6,
            Unread::Resolve { .. } => 7,
            Unread::NotATrait { .. } => 8,
            Unread::Site { .. } => 9,
            Unread::Indexed { class, .. } => *class,
        }
    }

    /// The class, for counting: the variant's name, and for a library refusal its reason.
    pub fn class(&self) -> String {
        match self {
            Unread::Resolve { why: ResolveError::Path(e), .. } => format!("Resolve({:?})", e.why),
            Unread::Resolve { why: ResolveError::NoText { .. }, .. } => "Resolve(NoText)".to_string(),
            Unread::NotATrait { kind, consumed, written, .. } if consumed == written => format!("NotATrait({kind:?})"),
            Unread::NotATrait { .. } => "NotATrait(a prefix only)".to_string(),
            Unread::NoText | Unread::NoTextTrait | Unread::Unlowered | Unread::Generics
            | Unread::TraitNotAPath | Unread::PathUnread | Unread::Site { .. }
            | Unread::Indexed { .. } => format!("{self:?}"),
        }
    }
}

/// The outermost constructor of the written type `t`, read without lowering it: `None` where
/// it is no constructor read here (the impl is then a candidate for every shape).
/// A type alias names the aliased type (the Reference, "Type aliases"), so an impl on one is
/// filed by the aliased type's constructor.
/// `Err` where it is a builtin the checker has no type for (blaze's `i80`): no question the
/// checker asks is at that type.
fn written_shape<'n, S: NamesSource<'n>>(names: S, module: LibKey, params: &[(Name, u32)], v: &ZirBodyView<'_>, t: lf::TypeId, alloc: blaze_own::Alloc<'_>) -> Result<Option<Shape>, NoCheckerType> {
    match shape_step(names, module, params, v, t) {
        None => Ok(None),
        Some(Written::Shape(s)) => Ok(Some(s)),
        Some(Written::NoCheckerType) => Err(NoCheckerType),
        Some(Written::Alias(k)) => alias_shape(names, k, alloc),
    }
}

/// A self type that is a builtin the checker has no type for.
#[derive(Clone, Copy)]
struct NoCheckerType;

/// Cache of resolved type-alias shapes (`LibKey -> Shape`), shared across all crates and rows
/// filed in one [`BucketIndex`] so shared aliases like `U256`/`B256` are lowered at most once.
type AliasShapes = Covariant<'static, Map<LibKey, Result<Option<Shape>, NoCheckerType>>>;

/// The most aliases one chain is followed through (`type A = B; type B = C;`); past it the
/// impl is filed for every shape, which is never a wrong answer.
const MOST_ALIAS_HOPS: u32 = 64;

/// The constructor of the type alias `alias` stands for, following aliases of aliases as a
/// loop; `None` where the aliased type is no constructor read here (a parameter, `dyn`).
fn alias_shape<'n, S: NamesSource<'n>>(names: S, mut alias: LibKey, alloc: blaze_own::Alloc<'_>) -> Result<Option<Shape>, NoCheckerType> {
    for _ in 0..MOST_ALIAS_HOPS {
        let Some(step) = alias_step(names, alias, alloc) else { return Ok(None) };
        match step {
            Written::Shape(s) => return Ok(Some(s)),
            Written::NoCheckerType => return Err(NoCheckerType),
            Written::Alias(k) => alias = k,
        }
    }
    Ok(None)
}

/// [`alias_shape`] backed by a reusable cache across rows and crates.
fn alias_shape_cached<'n, S: NamesSource<'n>>(names: S, alias: LibKey, cache: &mut AliasShapes, alloc: blaze_own::Alloc<'_>) -> Result<Option<Shape>, NoCheckerType> {
    if let Some(&hit) = cache.get().0.get(&alias) {
        return hit;
    }
    let got = alias_shape(names, alias, alloc);
    with alloc = cache.get().1 {
        cache.insert(alias, got);
    }
    got
}

/// What the type alias `alias` stands for, one step.
fn alias_step<'n, S: NamesSource<'n>>(names: S, alias: LibKey, alloc: blaze_own::Alloc<'_>) -> Option<Written> {
    let text = names.signature_text_of(alias)?.text;
    let module = names.home_of(alias)?;
    with_lowered(names, alias, text, |v| {
        let mut params = blaze_own::Vec::new_in(alloc);
        super::heads::param_names(v, 0, &mut params, super::heads::Consts::Skip).ok()?;
        let t = v.head_opt(head::TY)?;
        shape_step(names, module, &params, v, lf::TypeId(t))
    })
    .ok()
    .flatten()
}

/// What one written type is: a constructor, a path to a type alias to read next, or a builtin
/// the checker has no type for.
enum Written {
    Shape(Shape),
    Alias(LibKey),
    NoCheckerType,
}

fn shape_step<'n, S: NamesSource<'n>>(names: S, module: LibKey, params: &[(Name, u32)], v: &ZirBodyView<'_>, mut t: lf::TypeId) -> Option<Written> {
    for _ in 0..16 {
        if let Ok(lf::TypeRef::InRegion { ty: inner, .. } | lf::TypeRef::Refined { base: inner, .. }) = v.ty(t) {
            t = inner;
        } else {
            break;
        }
    }
    let shape = match v.ty(t).ok()? {
        lf::TypeRef::Ref { mutbl, .. } => Some(Shape::Ref(mutbl)),
        lf::TypeRef::OutRef { .. } => Some(Shape::OutRef),
        lf::TypeRef::Ptr { mutbl, .. } => Some(Shape::Ptr(mutbl)),
        lf::TypeRef::Slice(_) => Some(Shape::Slice),
        lf::TypeRef::Array { .. } => Some(Shape::Array),
        lf::TypeRef::Never => Some(Shape::Never),
        lf::TypeRef::Tuple(_) => {
            let mut count = 0u32;
            children_into(v, t, &mut |_| count = count.saturating_add(1)).ok()?;
            Some(Shape::Tuple(count))
        }
        lf::TypeRef::Path(p) => {
            let (abs, texts, segs, _) = path_texts(v, p).ok()?;
            if segs.first()?.kind == lf::SegKind::Anchor {
                return None;
            }
            if !abs && matches!(&*texts, [one] if params.iter().any(|(n, _)| *n == Name::of(*one))) {
                return None;
            }
            match (crate::resolve::Paths { names }).path(module, abs, &texts, Ns::Type) {
                Ok(f) if usize::try_from(f.consumed).ok() == Some(texts.len()) => match f.kind {
                    Kind::Struct | Kind::Enum | Kind::Union => Some(Shape::Adt(checker_of(f.key))),
                    Kind::Builtin(name) => prim_shape(name),
                    Kind::TypeAlias => return Some(Written::Alias(f.key)),
                    Kind::WideInt { signed: true, bits } => blaze_typeck::IntTy::bits(bits).map(Shape::Int),
                    Kind::WideInt { signed: false, bits } => blaze_typeck::UintTy::bits(bits).map(Shape::Uint),
                    Kind::Module | Kind::Fn | Kind::Const | Kind::Static | Kind::Trait
                    | Kind::TraitAlias | Kind::Variant { .. } | Kind::Macro | Kind::Other(_) => None,
                },
                Ok(_) => None,
                // Legitimate best-effort (FALLBACK-RULES 6): a self path the names library
                // cannot read here (NotRead, Refused, ..) files the impl under NO shape, a
                // candidate of every question of its trait, so no answer loses it; the impl's
                // head, made when a question selects it (heads.rs `impl_`), resolves the same
                // path and refuses it there by name. Filing it `Unread` instead would make it a
                // candidate of every TRAIT's questions as well, losing nothing but costing more.
                Err(_) => None,
            }
        }
        lf::TypeRef::FnPtr { .. } | lf::TypeRef::Dyn(_) | lf::TypeRef::Impl(_) | lf::TypeRef::Infer
        | lf::TypeRef::Macro(_) | lf::TypeRef::For { .. } | lf::TypeRef::Pat { .. }
        | lf::TypeRef::Record(_) | lf::TypeRef::Union(_) | lf::TypeRef::InRegion { .. }
        | lf::TypeRef::Refined { .. } | lf::TypeRef::Error => None,
    };
    shape.map(Written::Shape)
}

/// Files an impl by its header's text, with what bounds it when its self type is a path that
/// was read to no constructor ([`PathSelf`]; `None` for any other impl).
fn file<'n, S: NamesSource<'n>>(names: S, key: LibKey, module: LibKey, alloc: blaze_own::Alloc<'_>) -> (Filed, Option<PathSelf>) {
    let Some(it) = names.signature_text_of(key) else { return (Filed::Unread(Unread::NoText, None), None) };
    match with_lowered(names, key, it.text, |v| {
        let mut params = blaze_own::Vec::new_in(alloc);
        if super::heads::param_names(v, 0, &mut params, super::heads::Consts::Skip).is_err() {
            return (Filed::Unread(Unread::Generics, None), None);
        }
        let (Some(&self_ty), Some(&flags)) = (v.head.get(head::SELF_TY), v.head.get(head::FLAGS)) else {
            return (Filed::Unread(Unread::Unlowered, None), None);
        };
        let self_ty = lf::TypeId(self_ty);
        let Ok(self_shape) = written_shape(names, module, &params, v, self_ty, alloc) else { return (Filed::NoCheckerType, None) };
        let path_self = self_shape.is_none() && is_named_path(&params, v, self_ty);
        let Some(t) = v.head_opt(head::TRAIT) else { return (Filed::Inherent(self_shape), path_self.then_some(PathSelf::Inherent)) };
        let Ok(lf::TypeRef::Path(p)) = v.ty(lf::TypeId(t)) else { return (Filed::Unread(Unread::TraitNotAPath, self_shape), None) };
        let Ok((abs, texts, _, at)) = path_texts(v, p) else { return (Filed::Unread(Unread::PathUnread, self_shape), None) };
        let path: Box<str> = format!("{}{}", if abs { "::" } else { "" }, texts.join("::")).into_boxed_str();
        // Its trait written with no type or const argument ([`Homes::bare`]).
        let bare = written_args(v, p).is_ok_and(|n| n == 0);
        // The trait path is read where its first token's mark says (front2 item_site.rs,
        // token-mark-F1), as the impl's head reads it (heads.rs `impl_`): a macro's
        // `$crate::Tr` (written `crate::Tr` in the expansion, with the macro crate's mark) and a
        // def-site `Tr` of a `macro` name the macro's trait, not a path of the impl's module. Read
        // at the module, such an impl was filed unread: a candidate of EVERY trait question at its
        // shape, so each question made its whole head, associated types' values included
        // (primefield's `ByteSize` rounds the modulus bit count up to whole bytes),
        // and a constant's own evaluation that asked any trait of the type met that head needing
        // the constant itself (`ConstFail::Nested`, tempo census r20: 1,402 fns of p256).
        let marks = match super::item_site::item_marks(names, key, it.text) {
            Ok(m) => m,
            Err(lost) => return (Filed::Unread(Unread::Site { path, why: format!("{lost}").into_boxed_str() }, self_shape), None),
        };
        match super::item_site::resolve_written(&crate::resolve::Paths { names }, marks, module, v, p, abs, &texts, Ns::Type, at) {
            Ok(f) if f.kind == Kind::Trait && f.consumed as usize == texts.len() && flags & sig::NEGATIVE != 0 => (Filed::Negative(checker_of(f.key), self_shape), None),
            Ok(f) if f.kind == Kind::Trait && f.consumed as usize == texts.len() => {
                (Filed::Trait(checker_of(f.key), self_shape, bare), path_self.then(|| PathSelf::Trait { of: names.crate_of(f.key), bare }))
            }
            Ok(f) => (Filed::Unread(Unread::NotATrait { path, kind: f.kind, consumed: f.consumed, written: u32::try_from(texts.len()).unwrap_or(u32::MAX) }, self_shape), None),
            Err(super::types::Why::Resolve(why, _)) => (Filed::Unread(Unread::Resolve { path, why }, self_shape), None),
            Err(other) => (Filed::Unread(Unread::Site { path, why: format!("{other:?}").into_boxed_str() }, self_shape), None),
        }
    }) {
        Ok(got) => got,
        Err(_) => (Filed::Unread(Unread::Unlowered, None), None),
    }
}

/// How many type or const arguments the trait path `p` writes, over all its segments; a
/// lifetime and an associated item constraint are none ([`Homes::bare`]: an impl whose trait
/// takes each parameter's default). Every written argument counts, a plain name (`Rem<Big>`)
/// too: [`children`] passes over a plain name (a type or a constant, made once the scope is
/// known), so its empty list said `impl Rem<BigUint> for u64` was written bare, and a question
/// `u64: Rem<BigUint>` dropped that impl as one only core could write (tempo census
/// 2026-11-17: num-bigint's `u64 % BigUint`, `u16 - BigInt` and their forwarding impls).
fn written_args(v: &ZirBodyView<'_>, p: lf::PathIdx) -> Result<usize, super::types::Why> {
    let mut n = 0usize;
    for &s in v.segments(v.path(p)?)? {
        n += super::types::written_type_args(v, &lf::Segment::decode(s)?)?;
    }
    Ok(n)
}

/// Whether the written type `t` is a path that names an item (not one of the impl's own
/// generic parameters `params`, not a qualified path `<T as Tr>::X`): the form [`PathSelf`]
/// is about.
fn is_named_path(params: &[(Name, u32)], v: &ZirBodyView<'_>, t: lf::TypeId) -> bool {
    let Ok(lf::TypeRef::Path(p)) = v.ty(t) else { return false };
    let Ok((abs, texts, segs, _)) = path_texts(v, p) else { return false };
    if segs.first().map_or(true, |s| s.kind == lf::SegKind::Anchor) {
        return false;
    }
    abs || !matches!(&*texts, [one] if params.iter().any(|(n, _)| *n == Name::of(*one)))
}

/// An impl whose self type is written as a path that its filing read to no constructor (the
/// path names nothing in the impl's module, an alias of no constructor read here, a trait, a
/// module), so it is filed at every shape ("any"). What its header says that the coherence
/// rules bound it by ([`Buckets::bounded`]):
/// - an inherent impl: the Reference, "Inherent implementations": "An implementing type must
///   be defined within the same crate as the original type definition" (rustc E0116, E0390
///   for a primitive or a reference); only a crate that may write incoherent impls
///   ([`Home::Incoherent`]) is excepted;
/// - a trait impl of a trait of crate `of` written with no type or const argument (`bare`):
///   the Reference, "Orphan rules": "Given `impl<P1..=Pn> Trait<T1..=Tn> for T0`, an `impl` is
///   valid only if at least one of the following is true: `Trait` is a local trait; At least
///   one of the types `T0..=Tn` must be a local type." With no argument written each `Ti` is
///   its parameter's default, written in the trait's crate, which cannot name a type of the
///   impl's crate (that crate depends on the trait's) other than through `Self`; so for a trait
///   of another crate `T0` itself must be local: a nominal type or a trait object of the impl's
///   crate, or `&T`, `&mut T`, `Box<T>`, `Pin<T>` of one (fundamental). A trait written with
///   arguments (`impl Tr<Local> for Missing`) may be local by an argument, and a trait of the
///   impl's own crate may be implemented for any type: neither is bounded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PathSelf {
    Inherent,
    Trait { of: Option<usize>, bare: bool },
}

/// The trait an impl's header names BY ITS TOKENS ([`blaze_zir::impl_header`], the one
/// reader of a header's text): `Some` for `impl Tr<..> for X`, `None` for `impl X` and for a
/// header whose text does not read at all. An impl has this kind before anything of it is
/// lowered or resolved (the Reference, "Implementations": "Inherent implementations" are `impl`
/// followed by a type, "Trait implementations" are written `impl Trait for Type`), so a header
/// that is refused, not lowered, or lowered without its trait is still known to be a trait
/// impl, and a trait impl is never a candidate of an inherent question.
/// With it, whether the impl is a BLANKET trait impl: its self type as written is one name that
/// is one of its own generic parameters (`impl<T> Tr<..> for T`), read from the same tokens
/// ([`Homes::blanket`] says which questions such an impl can answer).
fn written_trait<'n, S: NamesSource<'n>>(names: S, at: &super::index::ImplAt<'n>, alloc: blaze_own::Alloc<'_>) -> (Option<&'n str>, bool) {
    // A crate with no edition (over records: no items record, filed by the source) reads as a
    // header that does not read.
    let Some(edition) = names.edition_of(at.krate) else { return (None, false) };
    let Ok(h) = (with alloc = alloc { blaze_zir::impl_header(at.header, edition) }) else { return (None, false) };
    let blanket = h.trait_.is_some() && h.params.iter().any(|p| *p == h.self_ty);
    (h.trait_, blanket)
}

/// Whether the trait path `trait_text` of a header is written with no type or const argument:
/// no argument list, or one of lifetimes only (`Deserialize<'de>`). Any other list, and one
/// this does not read (a bracket inside it), is not bare: the wide side.
fn bare_text(trait_text: &str) -> bool {
    let t = trait_text.trim();
    let Some(open) = t.find(['<', '(']) else { return true };
    let Some(inside) = t.get(open..).and_then(|s| s.strip_prefix('<')).and_then(|rest| rest.trim_end().strip_suffix('>')) else { return false };
    if inside.contains(['<', '(', '[', '{']) {
        return false;
    }
    // A lifetime starts with `'` and holds no second one (`'a'` is a `char` const argument).
    inside.split(',').all(|a| {
        let a = a.trim();
        a.is_empty() || a.strip_prefix('\'').is_some_and(|rest| !rest.contains('\''))
    })
}

/// Files a trait impl by the trait path of its header's TEXT (`trait_text`, as
/// [`written_trait`] gave it), for an impl whose lowered header did not say which trait it is
/// of: under that trait's "any" list when the names library resolves the path to a trait in the
/// impl's module, else unread with why (a trait impl, so a candidate of trait questions only).
/// Its self type's shape is not read here (`None`: a candidate at every shape of its trait).
fn file_by_text<'n, S: NamesSource<'n>>(names: S, module: LibKey, trait_text: &str, alloc: blaze_own::Alloc<'_>) -> Filed {
    let whole = trait_text.trim();
    // The path before its generic arguments (`Tr<..>`) or its parenthesized ones (`Fn(..)`).
    let head = whole.split(['<', '(']).next().unwrap_or("").trim();
    let (abs, rest) = match head.strip_prefix("::") {
        Some(rest) => (true, rest),
        None => (false, head),
    };
    let mut texts = Covariant::new(CapVec::new(), alloc);
    for s in rest.split("::") {
        let s = s.trim();
        let ident = s.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_') && s.chars().all(|c| c.is_alphanumeric() || c == '_');
        if !ident {
            return Filed::Unread(Unread::PathUnread, None);
        }
        with alloc = alloc {
            texts.push(s);
        }
    }
    let bare = head.len() == whole.len();
    let path: Box<str> = Box::from(head);
    match (crate::resolve::Paths { names }).path(module, abs, &texts, Ns::Type) {
        Ok(f) if f.kind == Kind::Trait && usize::try_from(f.consumed).ok() == Some(texts.len()) => Filed::Trait(checker_of(f.key), None, bare),
        Ok(f) => Filed::Unread(Unread::NotATrait { path, kind: f.kind, consumed: f.consumed, written: u32::try_from(texts.len()).unwrap_or(u32::MAX) }, None),
        Err(why) => Filed::Unread(Unread::Resolve { path, why }, None),
    }
}

/// A path as an impl row holds it (`a::b`, `::a::b`: written, without arguments): fills `out`
/// with its segments and returns whether it is global. `None` for a segment that is no plain
/// identifier (`r#a`, a macro's `$crate`): such an impl is filed from its header's text, where
/// the lowering spells the segment.
fn row_path_into<'p>(path: &'p str, out: &mut CapVec<&'p str>) -> Option<bool> using alloc: blaze_own::Alloc<'_> {
    out.clear();
    let (abs, rest) = match path.strip_prefix("::") {
        Some(rest) => (true, rest),
        None => (false, path),
    };
    for s in rest.split("::") {
        // An expansion's text writes a path's tokens apart (`:: core :: clone :: Clone`, a
        // derive's impl): the row keeps the path as written.
        let s = s.trim();
        let ident = s.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_') && s.chars().all(|c| c.is_alphanumeric() || c == '_');
        if !ident {
            return None;
        }
        out.push(s);
    }
    Some(abs)
}

/// What a self type's head path names, as [`file_row`] keeps it per (module, path).
#[derive(Clone, Copy)]
enum SelfAt {
    Shape(Option<Shape>),
    /// A path read to no constructor (names nothing, an alias of no constructor read here, a
    /// trait, a module): filed at every shape, bounded by [`PathSelf`].
    Unread,
    NoCheckerType,
    /// A segment that is no plain identifier: the header's text is read.
    Text,
}

/// What one crate's rows resolved so far ([`file_row`]): the trait of the current run of rows
/// (the rows are sorted by trait path, then module, so each run of equal (trait path, module)
/// is resolved once) and each self path met, by the module it is written in. One per crate
/// filed; dropped when its rows are.
struct RowNames<'n, 'm, 'a> {
    /// The run's trait path, its module, the crate the path's root names (token-mark-2 R2: two
    /// rows of one text and module may name two crates' `crate`), and the trait it names
    /// (`None`: not a trait as written: each impl of the run is filed from its header's text,
    /// which says why). `selves` is keyed by the self path's root the same way.
    /// The trait is kept with the crate it is defined in ([`PathSelf::Trait`]).
    run: Option<(&'n str, LibKey, Option<blaze_id::CrateItemKey>, Result<(ItemKey, Option<usize>), RowMiss>)>,
    selves: Covariant<'a, Map<(LibKey, &'n str, Option<blaze_id::CrateItemKey>), SelfAt>>,
    path_buf: Covariant<'a, CapVec<&'n str>>,
    aliases: Option<&'m mut AliasShapes>,
    alloc: blaze_own::Alloc<'a>,
}

/// Files an impl by its ROW of the items record ([`ImplRow`]: its trait's path and its self
/// type's head as its header writes them, read from the header's tokens when its crate was
/// solved), so no text is opened to file it: [`file`]'s twin over a row, with whether the impl
/// is a blanket trait impl ([`written_trait`]'s second answer).
///
/// `None`: the row does not hold what files this impl (its header or its trait did not read
/// as written; its self type is a form the row does not name, [`SelfHead::Other`]; a path
/// with a segment that is no plain identifier; a trait path the names do not resolve to a
/// trait). The caller then reads that impl's header text and files it by [`file`], which
/// says why.
///
/// Where a row files an impl differently from [`file`], it is by a fact of the header as
/// written, on the side that fact decides:
/// - the shape is the written self type's head even for a header that does not lower
///   (`file` then files the impl at every shape of its trait: a wider candidate list);
/// - `bare` is "the trait is written with no argument list": a trait written with lifetimes
///   only (`Tr<'a>`) is not bare here, and may be for `file`. Not bare is the wide side
///   (judged by `Homes::all`): no impl is dropped that `file` keeps.
///
/// The third answer is what bounds an impl whose self path was read to no constructor
/// ([`PathSelf`], as `file` gives it).
fn file_row<'n, S: NamesSource<'n>>(names: S, row: &ImplRow<'n>, kept: &mut RowNames<'n, '_, '_>) -> Result<(Filed, bool, Option<PathSelf>), RowMiss> {
    if row.header_unread {
        return Err(RowMiss::HeaderUnread);
    }
    if row.trait_unread || row.has_trait != row.trait_path.is_some() {
        return Err(RowMiss::TraitUnread);
    }
    let (shape, path_self) = match row_self(names, row, kept)? {
        RowSelf::Shape(shape, path_self) => (shape, path_self),
        // Before the trait is read, as `file` decides it.
        RowSelf::NoCheckerType => return Ok((Filed::NoCheckerType, false, None)),
    };
    let paths = crate::resolve::Paths { names };
    let Some(trait_path) = row.trait_path else { return Ok((Filed::Inherent(shape), false, path_self.then_some(PathSelf::Inherent))) };
    let trait_ = match kept.run {
        Some((path, module, root, trait_)) if path == trait_path && module == row.module && root == row.trait_root => trait_,
        None | Some(_) => {
            let trait_ = match (with alloc = kept.alloc { row_path_into(trait_path, &mut kept.path_buf) }) {
                None => Err(RowMiss::TraitPath),
                Some(abs) => match paths.path_with(row.module, row.trait_root, abs, &kept.path_buf, Ns::Type) {
                    Ok(f) if f.kind == Kind::Trait && usize::try_from(f.consumed).ok() == Some(kept.path_buf.len()) => Ok((checker_of(f.key), names.crate_of(f.key))),
                    Ok(_) | Err(_) => Err(RowMiss::NoTrait),
                },
            };
            kept.run = Some((trait_path, row.module, row.trait_root, trait_));
            trait_
        }
    };
    let (trait_, of) = trait_?;
    let blanket = row.head == SelfHead::Param;
    let negative = row.flags.bits() & ImplFlags::NEGATIVE.bits() != 0;
    if negative {
        return Ok((Filed::Negative(trait_, shape), blanket, None));
    }
    Ok((Filed::Trait(trait_, shape, row.bare), blanket, path_self.then_some(PathSelf::Trait { of, bare: row.bare })))
}

/// An impl's self type's head as its row reads it ([`row_self`]).
enum RowSelf {
    /// The outermost constructor (`None`: none, the impl is at every shape), and whether that
    /// is a path read to no constructor ([`PathSelf`]).
    Shape(Option<Shape>, bool),
    /// A builtin the checker has no type for.
    NoCheckerType,
}

/// The self type's head of the impl `row` as the row writes it, resolved in the impl's module:
/// `Err` where the row does not name it ([`SelfHead::Other`], a path segment that is no plain
/// identifier). [`file_row`]'s first step, and what files an impl whose text did not read by
/// the head its row read ([`textless`]).
fn row_self<'n, S: NamesSource<'n>>(names: S, row: &ImplRow<'n>, kept: &mut RowNames<'n, '_, '_>) -> Result<RowSelf, RowMiss> {
    let paths = crate::resolve::Paths { names };
    let mut path_self = false;
    let shape = match row.head {
        SelfHead::Other => return Err(RowMiss::SelfOther),
        // `impl<T> Tr for T`: no constructor (as `shape_step` reads a parameter's name).
        SelfHead::Param => None,
        SelfHead::Ref => Some(Shape::Ref(Mutbl::Not)),
        SelfHead::RefMut => Some(Shape::Ref(Mutbl::Mut)),
        SelfHead::PtrConst => Some(Shape::Ptr(Mutbl::Not)),
        SelfHead::PtrMut => Some(Shape::Ptr(Mutbl::Mut)),
        SelfHead::Slice => Some(Shape::Slice),
        SelfHead::Array => Some(Shape::Array),
        SelfHead::Never => Some(Shape::Never),
        SelfHead::Tuple(n) => Some(Shape::Tuple(u32::from(n))),
        SelfHead::Path => {
            let written = row.self_path.ok_or(RowMiss::SelfPath)?;
            let at = match kept.selves.get().0.get(&(row.module, written, row.self_root)).copied() {
                Some(at) => at,
                None => {
                    // The arms of `shape_step`'s path case, over the row's path.
                    let at = match (with alloc = kept.alloc { row_path_into(written, &mut kept.path_buf) }) {
                        None => SelfAt::Text,
                        Some(abs) => match paths.path_with(row.module, row.self_root, abs, &kept.path_buf, Ns::Type) {
                            Ok(f) if usize::try_from(f.consumed).ok() == Some(kept.path_buf.len()) => match f.kind {
                                Kind::Struct | Kind::Enum | Kind::Union => SelfAt::Shape(Some(Shape::Adt(checker_of(f.key)))),
                                Kind::Builtin(name) => SelfAt::Shape(prim_shape(name)),
                                Kind::TypeAlias => {
                                    let resolved = match kept.aliases.as_deref_mut() {
                                        Some(cache) => alias_shape_cached(names, f.key, cache, kept.alloc),
                                        None => alias_shape(names, f.key, kept.alloc),
                                    };
                                    match resolved {
                                        Ok(Some(shape)) => SelfAt::Shape(Some(shape)),
                                        Ok(None) => SelfAt::Unread,
                                        Err(NoCheckerType) => SelfAt::NoCheckerType,
                                    }
                                }
                                Kind::WideInt { signed: true, bits } => match blaze_typeck::IntTy::bits(bits) {
                                    Some(i) => SelfAt::Shape(Some(Shape::Int(i))),
                                    None => SelfAt::NoCheckerType,
                                },
                                Kind::WideInt { signed: false, bits } => match blaze_typeck::UintTy::bits(bits) {
                                    Some(u) => SelfAt::Shape(Some(Shape::Uint(u))),
                                    None => SelfAt::NoCheckerType,
                                },
                                Kind::Module | Kind::Fn | Kind::Const | Kind::Static | Kind::Trait
                                | Kind::TraitAlias | Kind::Variant { .. } | Kind::Macro | Kind::Other(_) => SelfAt::Unread,
                            },
                            Ok(_) | Err(_) => SelfAt::Unread,
                        },
                    };
                    with alloc = kept.alloc {
                        kept.selves.insert((row.module, written, row.self_root), at);
                    }
                    at
                }
            };
            match at {
                SelfAt::Shape(shape) => shape,
                SelfAt::Unread => {
                    path_self = true;
                    None
                }
                SelfAt::NoCheckerType => return Ok(RowSelf::NoCheckerType),
                SelfAt::Text => return Err(RowMiss::SelfPath),
            }
        }
    };
    Ok(RowSelf::Shape(shape, path_self))
}

/// Why a row did not file its impl ([`file_row`]): the impl's header text is then read. Each
/// class is counted ([`Buckets::row_misses`], indexed by the class as `usize`): a text opened
/// that a fuller row would not open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowMiss {
    /// The header's tokens did not read when the crate was solved.
    HeaderUnread = 0,
    /// A trait impl whose trait is not a plain path as written.
    TraitUnread = 1,
    /// A self type the row names no head for (`SelfHead::Other`: `dyn Tr`, `fn(A) -> B`,
    /// `<T as Tr>::Out`, `(T)`, a macro call).
    SelfOther = 2,
    /// A self type's path with a segment that is no plain identifier (`$crate`, `r#a`).
    SelfPath = 3,
    /// A trait's path with such a segment.
    TraitPath = 4,
    /// A trait path the names do not resolve to a trait in the impl's module.
    NoTrait = 5,
}

impl RowMiss {
    const fn index(self) -> usize {
        match self {
            RowMiss::HeaderUnread => 0,
            RowMiss::TraitUnread => 1,
            RowMiss::SelfOther => 2,
            RowMiss::SelfPath => 3,
            RowMiss::TraitPath => 4,
            RowMiss::NoTrait => 5,
        }
    }
}

/// The classes of [`RowMiss`], in the order of [`Buckets::row_misses`].
pub const ROW_MISSES: [&str; 6] = ["header unread", "trait unread", "self type other", "self path not plain", "trait path not plain", "trait not resolved"];

/// One impl as its crate's rows and the names file it: where ([`Filed`]) and the facts its
/// header gave that judge it as a candidate. What [`Buckets::take`] files in a job's index and
/// what an impl table's row is written from (records.rs): one reading of a header, two homes
/// of the result until the impl tables replace the index.
pub(crate) struct Filing {
    pub(crate) key: LibKey,
    filed: Filed,
    /// A blanket trait impl by its header's tokens ([`written_trait`], [`Homes::blanket`]).
    blanket: bool,
    /// Filed by its header text's trait because the lowered header named none
    /// ([`file_by_text`]).
    by_text: bool,
    /// For an unread trait impl: its trait is written with no type or const argument.
    unread_bare: bool,
    /// What bounds it when its self path was read to no constructor ([`PathSelf`]).
    path_self: Option<PathSelf>,
}

/// What one [`file_rows`] call filed from rows and from text, and why each row missed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FileCounts {
    pub from_rows: u32,
    pub from_text: u32,
    /// By [`RowMiss`] as `usize`.
    pub row_misses: [u32; 6],
}

/// Files every impl of `rows` (crate `krate`'s rows of its items record), handing each to
/// `each` once: by its row ([`file_row`]); where the row does not file it, by its header's
/// text ([`file_text`]); where that text did not read, by what its row read ([`textless`]).
/// A function of the rows and the names: in the record's order (trait path, module, key)
/// `file_row` resolves each run of equal (trait path, module) once, and the impls read from
/// text are filed by key. Every impl of `rows` is handed over exactly once.
/// `alloc` holds the filing's scratch (each run's resolved self types and path segments).
pub(crate) fn file_rows<'n, S: NamesSource<'n>>(names: S, krate: usize, rows: &[ImplRow<'n>], each: &mut dyn FnMut(Filing), alloc: blaze_own::Alloc<'_>) -> FileCounts {
    file_rows_in(names, krate, rows, None, alloc, each)
}

/// As [`file_rows`] with the alias cache; the scratch is in the cache's allocator where there
/// is a cache, else in `alloc` (the index's).
fn file_rows_with_aliases<'n, S: NamesSource<'n>>(
    names: S,
    krate: usize,
    rows: &[ImplRow<'n>],
    aliases: Option<&mut AliasShapes>,
    alloc: blaze_own::Alloc<'static>,
    each: &mut dyn FnMut(Filing),
) -> FileCounts {
    let alloc = aliases.as_ref().map_or(alloc, |cache| cache.get().1);
    file_rows_in(names, krate, rows, aliases, alloc, each)
}

fn file_rows_in<'n, S: NamesSource<'n>>(
    names: S,
    krate: usize,
    rows: &[ImplRow<'n>],
    aliases: Option<&mut AliasShapes>,
    alloc: blaze_own::Alloc<'_>,
    each: &mut dyn FnMut(Filing),
) -> FileCounts {
    let mut counts = FileCounts::default();
    let mut kept = RowNames {
        run: None,
        selves: Covariant::new(Map::new(), alloc),
        path_buf: Covariant::new(CapVec::new(), alloc),
        aliases,
        alloc,
    };
    let mut impls = Covariant::new(CapVec::new(), alloc);
    for row in rows.iter() {
        // A refused derive's gap (D193 point 5, blaze-scope `ImplRow::refused_call`): no impl
        // item, so no text to read; filed by what its row reads (`textless`: a trait impl of an
        // unread trait at its self type's shape), its header the gap that names the refusal
        // (check.rs `lower_heads`).
        if row.refused_call {
            each(textless(names, row, &mut kept));
            continue;
        }
        match file_row(names, row, &mut kept) {
            Ok((filed, blanket, path_self)) => {
                counts.from_rows += 1;
                each(Filing { key: row.key, filed, blanket, by_text: false, unread_bare: false, path_self });
            }
            Err(miss) => {
                if let Some(slot) = counts.row_misses.get_mut(miss.index()) {
                    *slot += 1;
                }
                match names.impl_with_header(krate, row.key, row.module) {
                    Some(at) => with alloc = alloc { impls.push(at) },
                    // Its text did not read (the source filed why): unread, filed by what its
                    // row read.
                    None => each(textless(names, row, &mut kept)),
                }
            }
        }
    }
    // By key: the order impls are filed in is a function of the records.
    impls.sort_by_key(|at| at.key);
    counts.from_text = u32::try_from(impls.len()).unwrap_or(u32::MAX);
    for at in impls.iter() {
        each(file_text(names, at, alloc));
    }
    counts
}

/// Files the impl `at` by its header as written. The kind as written decides first: an impl
/// whose text names a trait is filed as that trait's even when its lowered header holds no
/// trait (`Filed::Inherent`) or did not lower (`NoText`, `Unlowered`, `Generics`): it is then
/// never a candidate of an inherent question. Only an impl whose header text does not read
/// stays blind.
fn file_text<'n, S: NamesSource<'n>>(names: S, at: &super::index::ImplAt<'n>, alloc: blaze_own::Alloc<'_>) -> Filing {
    let (written, blanket) = written_trait(names, at, alloc);
    let (filed, path_self, by_text) = match (file(names, at.key, at.module, alloc), written) {
        // Filed by its text's trait, its self type not read: not bounded.
        ((Filed::Inherent(_), _), Some(t)) => (file_by_text(names, at.module, t, alloc), None, true),
        ((Filed::Unread(why, _), _), Some(t)) if !why.is_trait_impl() => (file_by_text(names, at.module, t, alloc), None, true),
        ((f, path_self), _) => (f, path_self, false),
    };
    Filing { key: at.key, filed, blanket, by_text, unread_bare: written.is_some_and(bare_text), path_self }
}

/// Files the impl of `row` whose row did not file it ([`file_row`]) and whose header text did
/// not read: unread, by what its row read. A row whose header's tokens read says whether the
/// impl is a trait impl (the Reference, "Implementations": `impl Trait for Type` against
/// `impl Type`) and writes its self type's head: a trait impl whose head the row resolves to a
/// constructor is a candidate of every trait question AT THAT SHAPE only, since a self type
/// whose outermost constructor is `C` unifies with no type whose outermost constructor is
/// another (an `impl Tr for Exit` answers nothing of `u8`). Only where the row read that
/// constructor: a header whose tokens did not read, an inherent impl, and a self head the row
/// does not name (`SelfHead::Other`, a path of no plain identifiers) stay candidates of every
/// question, as `file` files an impl with no text.
fn textless<'n, S: NamesSource<'n>>(names: S, row: &ImplRow<'n>, kept: &mut RowNames<'n, '_, '_>) -> Filing {
    let filing = |filed: Filed, unread_bare: bool| Filing { key: row.key, filed, blanket: false, by_text: false, unread_bare, path_self: None };
    if row.header_unread || !row.has_trait {
        return filing(Filed::Unread(Unread::NoText, None), false);
    }
    match row_self(names, row, kept) {
        Ok(RowSelf::Shape(shape, _)) => filing(Filed::Unread(Unread::NoTextTrait, shape), row.bare),
        // No question the checker asks is at a type it has none for.
        Ok(RowSelf::NoCheckerType) => filing(Filed::NoCheckerType, false),
        Err(_) => filing(Filed::Unread(Unread::NoTextTrait, None), row.bare),
    }
}

/// The crates an impl must be written in to answer one question, by the coherence rules of the
/// Reference, "Implementations"; `Any` where they do not narrow it. An impl is filed with its
/// crate without reading its header, so this narrows unread and refused impls too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Home {
    Any,
    /// The trait's crate (or, for an inherent question, the type's), and the crate of the
    /// one local type the goal's self type can be, if any.
    In(usize, Option<usize>),
    /// The crates that may write an inherent impl of a type they do not define (a built-in
    /// type's, `impl u32`): only those whose root turns on `rustc_attrs`
    /// ([`Buckets::may_write_incoherent`]).
    Incoherent,
    /// No global impls. Only explicitly bound witnesses can answer.
    Scoped,
}

/// Where the impls answering one trait question can be written: `all` for any impl, `bare`
/// for an impl whose trait path is written with no arguments, its trait's parameters all
/// defaulting to `Self` (`impl PartialEq for A`: `Rhs = Self`, so `T1` is `T0` and only `T0`
/// can be the local type).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Homes {
    pub all: Home,
    pub bare: Home,
    /// For a BLANKET impl, whose self type is one of its own type parameters (`impl<T>
    /// Tr<A, B> for T`): the Reference, "Orphan rules": "Given `impl<P1..=Pn> Trait<T1..=Tn>
    /// for T0`, an `impl` is valid only if at least one of the following is true: `Trait` is a
    /// local trait; At least one of the types `T0..=Tn` must be a local type. Let `Ti` be the
    /// first such type. No uncovered type parameters `P1..=Pn` may appear in `T0..Ti`
    /// (excluding `Ti`)". Its `T0` is an uncovered type parameter: `T0` is no local type, and
    /// before any later local `Ti` stands `T0`, uncovered. So only "`Trait` is a local trait"
    /// is left: the impl is written in its trait's crate, whatever the goal's self type and
    /// whatever arguments the trait takes. Narrowed by the trait's crate alone.
    pub blanket: Home,
    /// Which crate's local types the question's self type can be: judges the impls whose self
    /// path was read to no constructor ([`PathSelf`], [`Buckets::bounded`]), which the
    /// coherence rules let apply only at their own crate's local types.
    pub local: Local,
}

/// Which crate's local types the self type of a question can be, read from its shape alone
/// ([`trait_local`], [`inherent_local`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Local {
    /// Any crate's (a reference or a fundamental wrapper of a type not seen in the shape, a
    /// nominal type whose crate or marks were not read): no bounded impl is dropped.
    Any,
    /// This crate's only: a nominal type, an extern type or a trait object of a trait defined
    /// there.
    In(usize),
    /// No crate's: a primitive, a tuple, an array, a slice, a pointer, a fn pointer or item,
    /// a closure, a parameter, an opaque type, a pattern type, `dyn` of auto traits only.
    Nowhere,
    /// Canonical impls require a known defining crate, even for unread candidates.
    Owned(usize),
}

impl Homes {
    pub const ANY: Homes = Homes { all: Home::Any, bare: Home::Any, blanket: Home::Any, local: Local::Any };

    /// An inherent question's: no inherent impl is a blanket impl (`impl<T> T` is refused by
    /// the language, E0118), so a blanket trait impl is judged as any other impl there.
    fn one(h: Home) -> Homes {
        Homes { all: h, bare: h, blanket: h, local: Local::Any }
    }
}

/// The crate of the nominal type, extern type or trait `k` names, `None` where it is not read.
fn crate_of_checker<'s, 'n, S: NamesSource<'n>>(facts: BodyHeadFacts<'_, 's, S>, keys: &Keys, k: ItemKey) -> Option<usize> {
    facts.crate_of(facts.library(keys, k)?)
}

/// [`Homes::local`] of a trait question at `shape`: a local type is a nominal type (or a trait
/// object) of a crate, or `&T`, `&mut T`, `Box<T>`, `Pin<T>` of one (the Reference, "Orphan
/// rules", fundamental types), so a reference or a `#[fundamental]` type may be any crate's.
fn trait_local<'s, 'n, S: NamesSource<'n>>(facts: BodyHeadFacts<'_, 's, S>, keys: &Keys, shape: Shape, marks: Option<CoherenceMarks>) -> Local {
    match shape {
        Shape::Adt(k) => {
            match (marks, crate_of_checker(facts, keys, k)) {
                (Some(m), Some(c)) if !m.fundamental => Local::In(c),
                (None, _) | (Some(_), None) | (Some(_), Some(_)) => Local::Any,
            }
        }
        Shape::Foreign(k) | Shape::Dynamic(Some(k)) => crate_of_checker(facts, keys, k).map_or(Local::Any, Local::In),
        Shape::Ref(_) | Shape::OutRef => Local::Any,
        Shape::Bool
        | Shape::Char
        | Shape::Int(_)
        | Shape::Uint(_)
        | Shape::Float(_)
        | Shape::AnyInt
        | Shape::AnyFloat
        | Shape::Str
        | Shape::Never
        | Shape::Tuple(_)
        | Shape::Record(..)
        | Shape::Union(_)
        | Shape::Slice
        | Shape::Array
        | Shape::Ptr(_)
        | Shape::FnPtr(_)
        | Shape::FnDef(_)
        | Shape::Closure
        | Shape::Param
        | Shape::Opaque(_)
        | Shape::Pat
        | Shape::Dynamic(None) => Local::Nowhere,
    }
}

/// [`Homes::local`] of an inherent question at `shape`: an inherent impl outside the crates that
/// may write incoherent ones is of a type its crate defines, never of a reference or a
/// primitive (E0116, E0390), and `Box<T>` is alloc's type whatever `T` is.
fn inherent_local<'s, 'n, S: NamesSource<'n>>(facts: BodyHeadFacts<'_, 's, S>, keys: &Keys, shape: Shape) -> Local {
    match shape {
        Shape::Adt(k) | Shape::Foreign(k) | Shape::Dynamic(Some(k)) => crate_of_checker(facts, keys, k).map_or(Local::Any, Local::In),
        Shape::Bool
        | Shape::Char
        | Shape::Int(_)
        | Shape::Uint(_)
        | Shape::Float(_)
        | Shape::AnyInt
        | Shape::AnyFloat
        | Shape::Str
        | Shape::Never
        | Shape::Tuple(_)
        | Shape::Record(..)
        | Shape::Union(_)
        | Shape::Slice
        | Shape::Array
        | Shape::Ref(_)
        | Shape::OutRef
        | Shape::Ptr(_)
        | Shape::FnPtr(_)
        | Shape::FnDef(_)
        | Shape::Closure
        | Shape::Param
        | Shape::Opaque(_)
        | Shape::Pat
        | Shape::Dynamic(None) => Local::Nowhere,
    }
}

/// Only declaration attributes participate. The text check avoids parsing
/// unmarked signatures on the usual Rust path.
fn discipline<'n, S: NamesSource<'n>>(names: S, key: LibKey) -> Result<TraitDiscipline, HeadError> {
    use super::types::Why;
    let Some(item) = names.signature_text_of(key) else {
        // Synthetic traits without source have no explicit opt-in.
        return Ok(TraitDiscipline::GlobalRust);
    };
    if !item.text.contains("canonical") && !item.text.contains("scoped") {
        return Ok(TraitDiscipline::GlobalRust);
    }
    with_lowered(names, key, item.text, |v| -> Result<_, Why> {
        let mut mode = TraitDiscipline::GlobalRust;
        for &row in v.rows(v.list(head::ATTRS))? {
            let attr = v.attr(row)?;
            if attr.inner || attr.meta != lf::AttrMeta::Path {
                continue;
            }
            let path = attr.path;
            mode = match mode.attribute(v.text_at(path)?) {
                Ok(next) => next,
                Err(conflict) => return Err(Why::Program(Box::from(conflict.message(item.name)), v.site(path)?)),
            };
        }
        Ok(mode)
    })?.map_err(|why| HeadError::item(key, why))
}

fn coherence_wants<'s, 'n, S: NamesSource<'n>>(
    names: S, facts: BodyHeadFacts<'_, 's, S>, keys: &Keys, ask: Ask,
) -> Result<DisciplinePlan, HeadError> {
    let (trait_, shape) = match ask {
        Ask::Trait(t, shape) => (facts.library(keys, t), shape),
        Ask::Inherent(shape) => (None, shape),
    };
    if let Some(lib) = trait_ {
        match discipline(names, lib)? {
            TraitDiscipline::GlobalRust => {}
            TraitDiscipline::ScopedWitness => return Ok(DisciplinePlan::ScopedWitness),
            TraitDiscipline::CanonicalTypeOwned => {
                // A fundamental wrapper is owned by its own declaration here.
                let Local::In(owner) = inherent_local(facts, keys, shape) else {
                    return Err(HeadError::item(lib, super::types::Why::Program(
                        Box::from("a canonical trait requires a self type with a defining crate"), blaze_surface::Range::new(0, 0),
                    )));
                };
                return Ok(DisciplinePlan::CanonicalTypeOwned(owner));
            }
        }
    }
    Ok(DisciplinePlan::GlobalRust([trait_.map(Want::Head), nominal_want(facts, keys, ask)]))
}

// An ADT's field length can itself name one of its associated constants.
// The declaration supplies its marks before those fields have types.
fn nominal_want<'s, 'n, S: NamesSource<'n>>(facts: BodyHeadFacts<'_, 's, S>, keys: &Keys, ask: Ask) -> Option<Want> {
    if let Ask::Trait(_, Shape::Adt(k)) | Ask::Inherent(Shape::Adt(k) | Shape::Dynamic(Some(k))) = ask {
        facts.library(keys, k).map(Want::Head)
    } else {
        None
    }
}

pub(super) fn prepare_coherence<'n, S: NamesSource<'n>, H: super::check::ImplHeads<'n>>(
    names: S, heads: &mut H, ask: Ask,
) -> Result<super::check::Made<H::Later>, HeadError> {
    use super::check::Made;
    let wants = match coherence_wants(names, BodyHeadFacts::new(heads.store(), names), heads.keys(), ask)? {
        DisciplinePlan::GlobalRust(wants) => wants,
        DisciplinePlan::CanonicalTypeOwned(_) | DisciplinePlan::ScopedWitness => return Ok(Made::Made),
    };
    for want in wants.into_iter().flatten() {
        if let Made::Later(why) = heads.make(want)? {
            return Ok(Made::Later(why));
        }
    }
    Ok(Made::Made)
}

/// Prepare a standalone index question over its chosen store. A body uses the same
/// wants through its head importer before asking for the home.
pub fn prepare_home<'n, S: NamesSource<'n>>(names: S, keys: &mut Keys, store: &mut Store<'n>, ask: Ask) -> Result<(), HeadError> {
    let mut heads = super::check::Lowering { names, keys, store };
    match prepare_coherence(names, &mut heads, ask)? {
        super::check::Made::Made => Ok(()),
        super::check::Made::Later(never) => match never {},
    }
}

fn adt_marks<'s, 'n, S: NamesSource<'n>>(facts: BodyHeadFacts<'_, 's, S>, want: Want, shape: Shape) -> Result<CoherenceMarks, HeadError> {
    use super::head_record::HeadAt;
    let lib = want.key();
    let at = if matches!(shape, Shape::Adt(_)) { HeadAt::Adt(lib) } else { HeadAt::Trait(lib) };
    facts.marks(lib).ok_or_else(|| HeadError::filed(want, at, "the coherence marks are missing"))
}

/// Where an impl answering `trait_` at `shape` can be written. The Reference, "Trait
/// implementation coherence", "Orphan rules": "Given `impl<P1..=Pn> Trait<T1..=Tn> for T0`, an
/// `impl` is valid only if at least one of the following is true: `Trait` is a local trait; At
/// least one of the types `T0..=Tn` must be a local type. Let `Ti` be the first such type. No
/// uncovered type parameters `P1..=Pn` may appear in `T0..Ti` (excluding `Ti`)" (`&Local`,
/// `&mut Local`, `Box<Local>`, `Pin<Local>` are local too: fundamental). Only the necessary
/// half is used (the uncovered clause narrows further and is not read). So
/// for a trait with no type or const parameter but `Self` (or an impl writing none of them, each
/// defaulting to `Self`: [`Homes::bare`]), an impl in crate C answers `T0: Trait` only if C
/// defines `Trait`, or `T0` is a nominal type of C (or a trait object of a trait of C).
/// Anything else read here (a trait with parameters an impl writes, a reference, a fundamental
/// wrapper, an opaque type, a closure) is `Any`: the conservative side.
/// These rules govern unmarked traits. Canonical traits admit only the
/// defining crate of the nominal self type. Scoped traits admit no global crate.
pub fn trait_home<'s, 'n, S: NamesSource<'n>>(names: S, keys: &Keys, store: &Store<'s>, trait_: ItemKey, shape: Shape) -> Result<Homes, HeadError> {
    let facts = BodyHeadFacts::new(store, names);
    let [trait_want, nominal] = match coherence_wants(names, facts, keys, Ask::Trait(trait_, shape))? {
        DisciplinePlan::GlobalRust(wants) => wants,
        DisciplinePlan::CanonicalTypeOwned(owner) => {
            return Ok(Homes { local: Local::Owned(owner), ..Homes::one(Home::In(owner, None)) });
        }
        DisciplinePlan::ScopedWitness => return Ok(Homes::one(Home::Scoped)),
    };
    let marks = nominal.map(|w| adt_marks(facts, w, shape)).transpose()?;
    let local = trait_local(facts, keys, shape, marks);
    let Some(want) = trait_want else { return Ok(Homes { local, ..Homes::ANY }) };
    let lib = want.key();
    let parameters = facts.trait_parameters(lib).ok_or_else(|| HeadError::filed(want, super::head_record::HeadAt::Trait(lib), "the trait's generic parameters are missing"))?;
    Ok(Homes { local, ..trait_crates(facts.crate_of(lib), shape, local, parameters) })
}

/// [`trait_home`]'s crates (`all`, `bare`, `blanket`).
fn trait_crates(home: Option<usize>, shape: Shape, local_type: Local, parameters: (u32, bool)) -> Homes {
    let Some(home) = home else { return Homes::ANY };
    // A blanket impl is written in its trait's crate whatever the goal's self type is
    // ([`Homes::blanket`]): the one narrowing that needs nothing but the trait's crate.
    let wide = Homes { blanket: Home::In(home, None), ..Homes::ANY };
    let local = match shape {
        Shape::Adt(_) | Shape::Foreign(_) | Shape::Dynamic(Some(_)) => {
            let Local::In(c) = local_type else { return wide };
            Some(c)
        }
        // Never a local type of any crate (no fundamental type is built in but references).
        // Matches `trait_local`: unnameable and placeholder shapes (`Param`, `Closure`, `FnDef`,
        // `Opaque`, `Pat`, `Dynamic(None)`) are also never local to any downstream crate, so a
        // 1-parameter trait narrows to `home` alone instead of scanning every linked crate.
        Shape::Bool
        | Shape::Char
        | Shape::Int(_)
        | Shape::Uint(_)
        | Shape::Float(_)
        | Shape::AnyInt
        | Shape::AnyFloat
        | Shape::Str
        | Shape::Never
        | Shape::Tuple(_)
        | Shape::Record(..)
        | Shape::Union(_)
        | Shape::Slice
        | Shape::Array
        | Shape::Ptr(_)
        | Shape::FnPtr(_)
        | Shape::FnDef(_)
        | Shape::Closure
        | Shape::Param
        | Shape::Opaque(_)
        | Shape::Pat
        | Shape::Dynamic(None) => None,
        Shape::Ref(_) | Shape::OutRef => return wide,
    };
    let by_self = Home::In(home, local);
    match parameters {
        (1, _) => Homes { all: by_self, bare: by_self, ..wide },
        (_, true) => Homes { bare: by_self, ..wide },
        (_, false) => wide,
    }
}

/// Where an inherent impl of `shape` can be written. The Reference, "Implementations",
/// "Inherent implementations": "An implementing type must be defined within the same crate as
/// the original type definition." rustc's E0116: "An inherent implementation was defined for a
/// type outside the current crate"; E0390: "A method or constant was implemented on a primitive
/// type". The exceptions are the standard library's: core's `#![rustc_coherence_is_core]` and
/// alloc's and std's `#[rustc_allow_incoherent_impl]` (on a built-in type, or a type or trait
/// marked `#[rustc_has_incoherent_inherent_impls]`): each is an internal attribute a crate can
/// write only with `#![feature(rustc_attrs)]` at its root ([`Home::Incoherent`]).
/// [`Homes::local`] is the shape's alone ([`inherent_local`]).
pub fn inherent_home<'s, 'n, S: NamesSource<'n>>(names: S, keys: &Keys, store: &Store<'s>, shape: Shape) -> Result<Homes, HeadError> {
    let facts = BodyHeadFacts::new(store, names);
    let nominal = nominal_want(facts, keys, Ask::Inherent(shape));
    let marks = nominal.map(|w| adt_marks(facts, w, shape)).transpose()?;
    Ok(Homes { local: inherent_local(facts, keys, shape), ..inherent_crates(facts, keys, shape, marks) })
}

/// [`inherent_home`]'s crates.
fn inherent_crates<'s, 'n, S: NamesSource<'n>>(facts: BodyHeadFacts<'_, 's, S>, keys: &Keys, shape: Shape, marks: Option<CoherenceMarks>) -> Homes {
    let nominal = match shape {
        Shape::Adt(k) | Shape::Dynamic(Some(k)) => k,
        Shape::Bool | Shape::Char | Shape::Int(_) | Shape::Uint(_) | Shape::Float(_) | Shape::AnyInt | Shape::AnyFloat | Shape::Str | Shape::Never | Shape::Tuple(_) | Shape::Record(..) | Shape::Union(_) | Shape::Slice | Shape::Array | Shape::Ptr(_) | Shape::Ref(_) | Shape::FnPtr(_) => {
            return Homes::one(Home::Incoherent);
        }
        Shape::OutRef | Shape::FnDef(_) | Shape::Closure | Shape::Param | Shape::Opaque(_)
        | Shape::Pat | Shape::Foreign(_) | Shape::Dynamic(None) => return Homes::ANY,
    };
    let Some(lib) = facts.library(keys, nominal) else { return Homes::ANY };
    match marks {
        Some(m) if !m.incoherent => {}
        Some(_) => return Homes::one(Home::Incoherent),
        None => return Homes::ANY,
    }
    match facts.crate_of(lib) {
        Some(c) => Homes::one(Home::In(c, None)),
        None => Homes::ANY,
    }
}

fn push<K: core::hash::Hash + Eq, V>(m: &mut Covariant<'static, Map<K, Covariant<'static, CapVec<V>>>>, k: K, v: V) {
    let owner = m.get().1;
    with alloc = owner {
        m.entry(k).or_insert_with(|| Covariant::new(CapVec::new(), owner)).push(v);
    }
}

/// The impls filed by their headers as written, and the answers made so far.
///
/// FILING IS CONSTANT TIME PER IMPL, and nothing filed is ever sorted again (lane BK,
/// 2026-11-17). Each set an impl is looked up in by key (its crate, unread, bare, blanket,
/// bounded, by text, inherent "any") is a hash set or map, so filing one more impl inserts one
/// entry and a lookup is one probe. Before, these were vectors kept sorted for a binary search,
/// and every [`Buckets::admit_asked`] that filed anything sorted ALL of them again: a body job's
/// N questions cost N sorts of lists that grow with the job's impls, quadratic in its questions
/// (tempo's cold `blaze check`, sample of g082400 at 08:50: `quicksort<(ItemKey, usize)>` under
/// `admit_asked` 855 samples, `quicksort<ItemKey>` under `sort_filed` 400, of one busy worker's
/// 2,361). What a question reads in order is made per question and sorted there, once: its
/// candidate list ([`Buckets::trait_candidates`], [`Buckets::inherent_candidates`]) and its
/// read list; a set's iteration order reaches nothing but such a list, so no answer depends on
/// the order impls were filed in ([`Buckets::bucket_lookups`] and the test
/// tests/front2_buckets_order.rs).
///
/// FILLED THROUGH `&self` (lane RA1, plan row A1): a seeded body's world answers an impl
/// question on the spot (world_items.rs `BodyWorld::impl_question`) while the check holds
/// answers borrowed from here (`World::impls_of` hands out `&[ItemKey]`, `World::inherent`
/// `&[AssocItem]`). So the four answer tables are [`Rows`] (a row filed never moves; a reader's
/// slice stays), and every other field is in ONE [`BucketIndex`] behind one `RefCell`, borrowed
/// only through [`Buckets::index_mut`] (its comment says what may not be called inside the
/// borrow) or [`Buckets::index`], and never across a return to the world. The lowering path
/// (between rounds, `&mut Buckets`) reaches the index through [`Buckets::index_get_mut`], which
/// takes no runtime borrow. No `unsafe`.
pub struct Buckets {
    alloc: blaze_own::Alloc<'static>,
    /// Each trait question's answer, by the trait, the shape and whose impls it may hold
    /// ([`Seen`]).
    answers: Rows<(ItemKey, Shape, Seen), blaze_own::Vec<ItemKey, blaze_own::Alloc<'static>>, blaze_own::Alloc<'static>>,
    /// Compact 16-byte SIMD prefilter fingerprints (`blaze_solve::prefilter::Fingerprint`),
    /// aligned 1:1 with [`Buckets::answers`] so wide trait buckets carry precomputed
    /// fingerprints without re-reading impl headers or predicates.
    answer_fps: Rows<(ItemKey, Shape, Seen), blaze_own::Vec<blaze_solve::prefilter::Fingerprint, blaze_own::Alloc<'static>>, blaze_own::Alloc<'static>>,
    /// Per answered trait question, the least-keyed candidate whose header failed: the
    /// question's gap. Only a question that HAS such a candidate is a gap of the body asking it,
    /// so a body's outcome never depends on which other bodies or rounds lowered what first.
    answer_failed: Rows<(ItemKey, Shape, Seen), LibKey, blaze_own::Alloc<'static>>,
    /// Trait questions whose answer read a provisional impl header during constant evaluation
    /// (`Store::provisional_impls`): cleared once the waited-on constant finishes so the final
    /// `ImplHead` is lowered and cached.
    provisional_answers: OnceCell<RefCell<Covariant<'static, CapVec<(ItemKey, Shape, Seen)>>>>,
    /// Each crate's sight ([`SightRow`]), made once at its first checked body's first trait
    /// question ([`Buckets::sight`]) in the store's allocator, which that question names.
    sights: OnceCell<Rows<usize, SightRow, blaze_own::Alloc<'static>>>,
    /// A test's removed cause ([`Buckets::plant_whole_program_sight`]): every question sees
    /// every crate's impls, as before answers were keyed by what they see.
    whole_program_sight: bool,
    inherent: Rows<(Shape, Name), blaze_own::Vec<AssocItem, blaze_own::Alloc<'static>>, blaze_own::Alloc<'static>>,
    /// The answered inherent questions (a shape and a name), each with its least-keyed failed
    /// candidate, if any: only an impl that declares a member of the name is a candidate.
    inherent_done: Rows<(Shape, Name), Option<LibKey>, blaze_own::Alloc<'static>>,
    // Lexical bindings and their answers must never enter a stretch-reused index.
    witnesses: ScopedWitnessTable,
    scoped_answers: RefCell<Covariant<'static, Set<(ItemKey, Shape, Seen)>>>,
    index: RefCell<BucketIndex>,
}

/// Per-crate cached facts on [`BucketIndex`].
#[derive(Clone, Copy)]
pub(super) struct CrateState {
    /// Whether the crate's root turns on `rustc_attrs` ([`Home::Incoherent`]).
    pub(super) incoherent: bool,
    /// Cached `linked::links_unit(krate == 0, names.proc_macro(krate) == Some(true))` so
    /// repeated impl questions do not re-query `names.proc_macro(krate)` on every crate.
    pub(super) linked: Option<bool>,
}

/// Per-body read-replay deduplication state attached to a stretch-reused [`BucketIndex`] for
/// the duration of one body check (`alloc` = `BODY_SCRATCH`).
///
/// Tracks which crate-graph and `NoImplsOf` reads have already been emitted into THIS body's
/// `Recorder` so cache hits in `admit_tables` replay the exact same reads as a fresh `Buckets`
/// without leaking any per-body allocation into `HEADS_STRETCH_FRAME` (rules 11, 21).
pub(super) struct BodyReplay {
    pub(super) alloc: blaze_own::Alloc<'static>,
    pub(super) incoherent_recorded: bool,
    pub(super) all_roots_recorded: bool,
    pub(super) unread_recorded: bool,
    pub(super) roots_mask: u64,
    pub(super) roots_extra: HashSet<usize, blaze_own::Alloc<'static>>,
    pub(super) any_traits_recorded: HashSet<ItemKey, blaze_own::Alloc<'static>>,
}

impl BodyReplay {
    fn new(alloc: blaze_own::Alloc<'static>) -> Self {
        Self {
            alloc,
            incoherent_recorded: false,
            all_roots_recorded: false,
            unread_recorded: false,
            roots_mask: 0,
            roots_extra: HashSet::new_in(alloc),
            any_traits_recorded: HashSet::new_in(alloc),
        }
    }

    /// Marks crate `krate`'s `NameCell::Root` (`proc_macro(krate)`) as recorded for this body.
    /// Returns `true` iff this is the first time this body has observed `krate`.
    pub(super) fn mark_root(&mut self, krate: usize) -> bool {
        if self.all_roots_recorded {
            return false;
        }
        if krate < 64 {
            let bit = 1u64 << krate;
            if self.roots_mask & bit != 0 {
                return false;
            }
            self.roots_mask |= bit;
            true
        } else {
            self.roots_extra.insert(krate)
        }
    }
}

/// What [`Buckets`] files impls in and counts: every field but the answers, mutated through
/// one `RefCell` ([`Buckets`]'s docs).
pub struct BucketIndex {
    alloc: blaze_own::Alloc<'static>,
    by_shape: Covariant<'static, Map<(ItemKey, Shape), Covariant<'static, CapVec<LibKey>>>>,
    any: Covariant<'static, Map<ItemKey, Covariant<'static, CapVec<LibKey>>>>,
    /// Every unread impl ([`Buckets::is_unread`]).
    unread: Covariant<'static, Set<LibKey>>,
    /// Trait impls whose trait path failed, by their self type's shape where it was read
    /// (then also under `AnyInt`/`AnyFloat`), else in `unread_any`: candidates of trait
    /// questions at that shape only, never of inherent ones.
    unread_by_shape: Covariant<'static, Map<Shape, Covariant<'static, CapVec<LibKey>>>>,
    unread_any: Covariant<'static, CapVec<LibKey>>,
    /// Impls not read far enough to tell trait from inherent (no text, not lowered, generics
    /// refused): candidates of every question.
    unread_blind: Covariant<'static, CapVec<LibKey>>,
    inherent_by_shape: Covariant<'static, Map<Shape, Covariant<'static, CapVec<LibKey>>>>,
    /// Inherent impls whose self type's shape was not read ([`Buckets::is_unsure`]).
    inherent_any: Covariant<'static, Set<LibKey>>,
    /// How many impl headers the questions made the store lower.
    pub lowered: u32,
    /// Impls on a self type the checker has no type for (blaze's `i80`), filed nowhere.
    pub no_checker_type: u32,
    /// The unread candidates whose header failed, with why (sorted by key): left out of the
    /// answers; a gap of each body that asks a question they are candidates of.
    pub failed: blaze_own::Vec<(LibKey, Box<str>), blaze_own::Alloc<'static>>,
    /// Why each unread impl's trait path was not filed (in filing order).
    pub unread_why: blaze_own::Vec<(LibKey, Unread), blaze_own::Alloc<'static>>,
    /// The negative impls, by trait ([`Filed::Negative`]), each with its self type's shape
    /// (`None`: any), in filing order: no trait question's candidates.
    negative: Covariant<'static, Map<ItemKey, Covariant<'static, CapVec<(LibKey, Option<Shape>)>>>>,
    /// Each impl's crate, by key: known without reading its header.
    krates: Covariant<'static, Map<LibKey, usize>>,
    /// The home each answered trait question was narrowed to ([`trait_home`]).
    homes: Covariant<'static, Map<(ItemKey, Shape), Homes>>,
    /// The trait impls whose trait path is written with no generic arguments.
    bare: Covariant<'static, Set<LibKey>>,
    /// Per crate: whether its root turns on `rustc_attrs` ([`Home::Incoherent`]) and whether
    /// it is a linked (non-proc-macro or root) unit.
    crate_state: Covariant<'static, CapVec<CrateState>>,
    /// The trait impls filed by their header's text ([`file_by_text`]) because the lowered
    /// header did not name their trait: each is a defect of the lowering or of the block's
    /// module to remove at its home, counted here so it is seen. A set: [`Buckets::answer`]
    /// asks it of each candidate (it was a vector searched by halves that, over
    /// [`Buckets::lazy_in`], was never sorted across crates, so a search could miss a member).
    pub by_text: HashSet<LibKey, blaze_own::Alloc<'static>>,
    /// The blanket trait impls (`impl<T> Tr<..> for T`, by their header's tokens:
    /// [`written_trait`]), read or unread: each is judged by [`Homes::blanket`], so an
    /// unread one is a candidate only of questions about a trait of its own crate.
    blanket: Covariant<'static, Set<LibKey>>,
    /// The impls whose self path was read to no constructor that the coherence rules bound
    /// to their crate's local types ([`PathSelf`]), each with its crate: filed at every
    /// shape, but a candidate only of a question whose [`Homes::local`] may be that crate's,
    /// so a refused one is no gap of a question at a primitive, a parameter or a type of
    /// another crate.
    bounded: Covariant<'static, Map<LibKey, usize>>,
    /// Over [`Buckets::lazy_in`]: per crate, whether its impls were filed ([`Buckets::admit`]).
    /// Empty over [`Buckets::new_in`], which files every crate's.
    lazy_filed: Covariant<'static, CapVec<bool>>,
    /// Over [`Buckets::lazy_in`]: how many impls [`Buckets::admit`] filed from their rows of the
    /// items record, no text opened ([`file_row`]).
    pub filed_from_rows: u32,
    /// Over [`Buckets::lazy_in`]: how many impls [`Buckets::admit`] filed from their header's
    /// text (every impl of a source with no impl rows; else those a row does not file).
    pub filed_from_text: u32,
    /// Why each impl a row did not file was read from text, counted by class ([`RowMiss`] as
    /// `usize`; [`ROW_MISSES`] names the classes).
    pub row_misses: [u32; 6],
    /// A test's removed cause ([`Buckets::plant_no_rows`]): every impl is filed from its
    /// header's text, as before impls were filed from rows.
    no_rows: bool,
    /// Over a source with a bucket index: which buckets are filed and what each question read
    /// ([`Buckets::admit_asked`]).
    indexed: asked::Indexed,
    /// The cells already offered to this body, allocated in `work_alloc` on the first lookup
    /// and cleared in `end_body_reuse`.
    table_reads: Option<BucketReadUnion<blaze_own::Alloc<'static>>>,
    /// Per-body read-replay state when this index is reused across a `StretchStore` stretch,
    /// bound to `work_alloc` in `begin_body_reuse` and cleared to `None` in `end_body_reuse`.
    body_replay: Option<BodyReplay>,
    /// Cached `Home::Any` `NoImplsOf` precheck results per trait, allocated in `self.alloc`
    /// (`HEADS_STRETCH_FRAME` under stretch reuse) on the first `Home::Any` trait lookup.
    tables_cache: Option<records::TablesCache>,
    /// Resolved type-alias shapes reused across all crates filed in this index.
    alias_shapes: Option<AliasShapes>,
}

impl Buckets {
    /// No impl filed, no crate known, no question answered.
    fn of(index: BucketIndex) -> Buckets {
        let alloc = index.alloc;
        Buckets::from_index_in(index, alloc)
    }

    /// Wraps an already-populated [`BucketIndex`] with fresh empty per-store answer tables
    /// backed by `index.alloc`.
    pub(crate) fn from_index(index: BucketIndex) -> Buckets {
        Buckets::of(index)
    }

    /// Wraps a stretch-reused [`BucketIndex`] (whose persistent filing tables live in
    /// `index.alloc` = `HEADS_STRETCH_FRAME`) with fresh per-body answer tables backed by
    /// `body_alloc` (`BODY_SCRATCH`), leaving `index.alloc` untouched.
    pub(crate) fn from_index_in(index: BucketIndex, body_alloc: blaze_own::Alloc<'static>) -> Buckets {
        Buckets {
            alloc: body_alloc,
            answers: Rows::new_in(body_alloc),
            answer_fps: Rows::new_in(body_alloc),
            answer_failed: Rows::new_in(body_alloc),
            provisional_answers: OnceCell::new(),
            sights: OnceCell::new(),
            whole_program_sight: false,
            inherent: Rows::new_in(body_alloc),
            inherent_done: Rows::new_in(body_alloc),
            witnesses: ScopedWitnessTable::new_in(body_alloc),
            scoped_answers: RefCell::new(Covariant::new(Set::new(), body_alloc)),
            index: RefCell::new(index),
        }
    }

    /// Consumes these buckets and returns the underlying [`BucketIndex`] so its crate-level
    /// impl filing work can be reused across stores over the same [`NamesSource`].
    pub(crate) fn into_index(self) -> BucketIndex {
        self.index.into_inner()
    }

    /// The impl index the names source `names` is answered from: over the solved names every
    /// impl filed now ([`Buckets::new_in`]), over records none ([`Buckets::lazy_in`]). The one
    /// maker both paths call: check.rs `make_once` on the first impl fill, and `check_rounds_as`
    /// before round 0 of a seeded body. The bucket tables and answers are backed in `alloc`.
    pub fn for_source_in<'n, S: NamesSource<'n>>(names: S, index: &Index<'_>, alloc: blaze_own::Alloc<'static>) -> Buckets {
        match names.solved() {
            Some(solved) => Buckets::new_in(solved, index, alloc),
            None => Buckets::lazy_in(names, alloc),
        }
    }

    /// The backing allocator used for this table's admitted rows and sight caches.
    pub(super) fn alloc(&self) -> blaze_own::Alloc<'static> {
        self.alloc
    }

    /// Files every impl of `index` by its header as written, backing the bucket tables and
    /// answers in `alloc`.
    pub fn new_in(names: &Names<'_>, index: &Index<'_>, alloc: blaze_own::Alloc<'static>) -> Buckets {
        let mut b = BucketIndex::empty_in(alloc);
        with alloc = alloc {
            for at in index.impls.iter() {
                b.krates.insert(at.key, at.krate);
            }
        }
        // `#![feature(rustc_attrs)]` is an inner attribute of the crate root, the first file
        // read; a mention anywhere in that text keeps the crate on the wide side.
        with alloc = alloc {
            b.crate_state.extend_from_iter(names.crates().iter().map(|c| CrateState {
                incoherent: blaze_scope::items_record::root_may_write_incoherent(c),
                linked: None,
            }));
        }
        b.file_all(names, &index.impls);
        // Each refused derive's gap (D193 point 5), as the items record writes it: the solve's
        // values give the same rows (blaze-scope `each_refused_impl_row`, the one home).
        for (krate, c) in names.crates().iter().enumerate() {
            let mut gaps = Covariant::new(CapVec::new(), alloc);
            blaze_scope::items_record::each_refused_impl_row(c, &mut |row| with alloc = alloc { gaps.push(row) });
            if gaps.is_empty() {
                continue;
            }
            // By key: the order impls are filed in is a function of the names.
            gaps.sort_unstable_by_key(|row| row.key);
            let counts = file_rows_in(names, krate, &gaps, None, alloc, &mut |f| b.take(names, krate, f));
            b.count(counts);
        }
        Buckets::of(b)
    }

    /// The front end over records: no impl is filed when this is made. Before each question,
    /// [`Buckets::admit`] files the impls of the crates the question's home admits, from the
    /// source's impl rows ([`NamesSource::each_impl`]); a crate is filed once. The bucket tables
    /// and answers are backed in `alloc`.
    pub fn lazy_in<'n, S: NamesSource<'n>>(names: S, alloc: blaze_own::Alloc<'static>) -> Buckets {
        Buckets::of(BucketIndex::lazy_in(names, alloc))
    }

    /// The index, read: a shared borrow of the one cell, held by the caller only while it
    /// reads (never across a call that files: that would be [`Buckets::index_mut`] inside it,
    /// a panic by `RefCell`'s rule, which no path here takes).
    pub fn index(&self) -> Ref<'_, BucketIndex> {
        self.index.borrow()
    }

    /// The index, to file in, through a shared borrow of the buckets: THE ONE MUTABLE BORROW of
    /// the cell. Each caller holds it over straight-line code that files or counts and calls
    /// only the index's own methods, the names source (`NamesSource`: the task's recorder and
    /// the records, which never reach a body's buckets) and the impl tables' lookups; NEVER the
    /// world (a `World` method), the store's seeding (`HeadSeed::seed`) or any other method of
    /// these buckets, any of which could ask for the cell again and panic. No caller returns the
    /// guard or holds it across a head being made.
    fn index_mut(&self) -> RefMut<'_, BucketIndex> {
        self.index.borrow_mut()
    }

    /// The index through `&mut self`: no runtime borrow (the lowering path between rounds, and
    /// tests that file by hand).
    pub fn index_get_mut(&mut self) -> &mut BucketIndex {
        self.index.get_mut()
    }

    /// THE CAUSE REMOVED, for tests/front2_records.rs only ([`BucketIndex::plant_no_rows`]).
    #[doc(hidden)]
    pub fn plant_no_rows(&mut self) {
        self.index_get_mut().plant_no_rows();
    }

    /// [`BucketIndex::admit`], through `&mut self`.
    pub fn admit<'n, S: NamesSource<'n>>(&mut self, names: S, home: Homes) -> usize {
        self.index_get_mut().admit(names, home)
    }

    /// [`BucketIndex::admit_asked`], through `&mut self`.
    pub fn admit_asked<'n, S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, home: Homes, ask: Ask) -> Result<usize, AdmitError> {
        if home.all == Home::Scoped {
            return Ok(0);
        }
        self.index_get_mut().admit_asked(names, keys, home, ask)
    }

    /// [`BucketIndex::admit_tables`], through `&mut self`.
    pub fn admit_tables<'n, S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, home: Homes, ask: Ask, tables: &TableSet<'_>, alloc: blaze_own::Alloc<'static>) -> Result<usize, AdmitError> {
        if home.all == Home::Scoped {
            return Ok(0);
        }
        self.index_get_mut().admit_tables(names, keys, home, ask, tables, alloc)
    }

    /// Files what `ask` at `home` is answered from, through `&self` (the on-the-spot path and
    /// the lowering path both; check.rs `trait_question`, `inherent_question`): from the impl tables when the names
    /// source holds them (buckets/records.rs), else whole crates by their rows and the items
    /// records' bucket section. One borrow of the index ([`Buckets::index_mut`]) over the
    /// admit: inside it only the names source and the tables are called. The bucket cells read
    /// are recorded inside `admit_tables` (`names.impls_read`), on either path.
    pub fn admit_shared<'n, S: NamesSource<'n>>(&self, names: S, keys: &Keys, home: Homes, ask: Ask, alloc: blaze_own::Alloc<'static>) -> Result<usize, AdmitError> {
        if home.all == Home::Scoped {
            return Ok(0);
        }
        let mut ix = self.index_mut();
        match names.impl_tables() {
            Some(tables) => ix.admit_tables(names, keys, home, ask, tables, alloc),
            None => {
                ix.ensure_alias_cache();
                let whole = ix.admit(names, home);
                Ok(whole + ix.admit_asked(names, keys, home, ask)?)
            }
        }
    }

    pub fn is_lazy(&self) -> bool {
        self.index().is_lazy()
    }

    pub fn trait_candidates(&self, trait_: ItemKey, shape: Shape, home: Homes) -> blaze_own::Vec<LibKey, blaze_own::Alloc<'static>> {
        if home.all == Home::Scoped {
            let mut out = blaze_own::Vec::new_in(self.alloc);
            match self.witnesses.resolve(trait_, shape) {
                WitnessResolution::Resolved(key) => out.push(key),
                // The gap reports both keys. Never ask the solver to break a tie.
                WitnessResolution::Ambiguous(..) | WitnessResolution::Missing => {}
            }
            return out;
        }
        self.index().trait_candidates(trait_, shape, home)
    }

    /// Invalidate only lexical answers. Rust and canonical answers remain valid.
    pub fn witnesses_mut(&mut self) -> &mut ScopedWitnessTable {
        let scoped = self.scoped_answers.get_mut();
        for asked in scoped.iter() {
            self.answers.remove(asked);
            self.answer_fps.remove(asked);
            self.answer_failed.remove(asked);
        }
        scoped.clear();
        &mut self.witnesses
    }

    /// A named `with` checks its body only on unique selection. The body
    /// borrows the buckets immutably so it cannot remove the enclosing scope.
    pub fn with_named_witness<R>(
        &mut self, trait_: ItemKey, shape: Shape, name: Name, body: impl FnOnce(&Buckets) -> R,
    ) -> Result<R, WitnessResolution> {
        let key = match self.witnesses.resolve_named(trait_, shape, name) {
            WitnessResolution::Resolved(key) => key,
            WitnessResolution::Missing => return Err(WitnessResolution::Missing),
            WitnessResolution::Ambiguous(a, b) => return Err(WitnessResolution::Ambiguous(a, b)),
        };
        struct Restore<'a>(&'a mut Buckets);
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                assert!(self.0.witnesses_mut().pop_scope());
            }
        }
        self.witnesses_mut().with_override(trait_, shape, Some(name), key);
        let scope = Restore(self);
        Ok(body(scope.0))
    }

    pub fn negative_of(&self, trait_: ItemKey, shape: Shape, home: Homes) -> blaze_own::Vec<LibKey, blaze_own::Alloc<'static>> {
        self.index().negative_of(trait_, shape, home)
    }

    pub fn inherent_candidates(&self, shape: Shape, home: Homes) -> blaze_own::Vec<LibKey, blaze_own::Alloc<'static>> {
        self.index().inherent_candidates(shape, home)
    }

    pub fn admits(&self, home: Home, krate: usize) -> bool {
        self.index().admits(home, krate)
    }

    pub fn krate(&self, k: LibKey) -> Option<usize> {
        self.index().krate(k)
    }

    pub fn home_of(&self, trait_: ItemKey, shape: Shape) -> Homes {
        self.index().home_of(trait_, shape)
    }

    pub fn is_unread(&self, k: LibKey) -> bool {
        self.index().is_unread(k)
    }

    pub fn is_unsure(&self, k: LibKey) -> bool {
        self.index().is_unsure(k)
    }

    pub fn has_failed(&self, k: LibKey) -> bool {
        self.index().has_failed(k)
    }

    /// Records an unread candidate whose header failed ([`BucketIndex::fail`]).
    pub fn fail(&self, k: LibKey, why: Box<str>) {
        self.index_mut().fail(k, why);
    }

    /// Counts one impl header a question made the store lower (or import).
    pub fn count_lowered(&self) {
        self.index_mut().lowered += 1;
    }

    pub fn filed(&self) -> [usize; 5] {
        self.index().filed()
    }

    pub(crate) fn trait_buckets(&self) -> usize {
        self.index().trait_buckets()
    }

    /// [`BucketIndex::each_trait_bucket`]; `each` must not reach these buckets' filing (the
    /// index is borrowed while it runs).
    pub(crate) fn each_trait_bucket(&self, each: impl FnMut(ItemKey, Shape)) {
        self.index().each_trait_bucket(each);
    }

    pub(crate) fn each_unread_shape(&self, each: impl FnMut(Shape)) {
        self.index().each_unread_shape(each);
    }

    /// The unread impls filed at no shape ([`BucketIndex::shapeless_unread`]), in filing order.
    pub(crate) fn shapeless_unread(&self) -> blaze_own::Vec<LibKey, blaze_own::Alloc<'static>> {
        let mut out = blaze_own::Vec::new_in(self.alloc);
        out.extend(self.index().shapeless_unread());
        out
    }

    pub fn trait_reads(&self, trait_: ItemKey, shape: Shape) -> blaze_own::Vec<BucketRead, blaze_own::Alloc<'static>> {
        self.index().trait_reads(trait_, shape)
    }

    pub(super) fn with_trait_reads<R>(&self, trait_: ItemKey, shape: Shape, f: impl FnOnce(&[BucketRead], Option<(&[BucketRead], &[BucketRead])>) -> R) -> R {
        self.index().with_trait_reads(trait_, shape, f)
    }

    pub fn inherent_reads(&self, shape: Shape) -> Ref<'_, [BucketRead]> {
        Ref::map(self.index(), |ix| ix.inherent_reads(shape))
    }

    pub fn asked(&self) -> Vec<Ask, Global> {
        self.index().asked()
    }

    pub fn filed_from_index(&self) -> u32 {
        self.index().filed_from_index()
    }

    pub fn bucket_lookups(&self) -> u32 {
        self.index().bucket_lookups()
    }

    pub fn bucket_asks(&self) -> u32 {
        self.index().bucket_asks()
    }

    pub fn crates_asked(&self) -> usize {
        self.index().crates_asked()
    }

    pub fn crates_asked_sorted(&self) -> blaze_own::Vec<usize, blaze_own::Alloc<'static>> {
        self.index().crates_asked_sorted()
    }

    pub fn not_filed(&self) -> [(&'static str, u32); blaze_scope::items_record::buckets::NOT_FILED.len()] {
        self.index().not_filed()
    }
}

impl BucketIndex {
    /// No impl filed, no crate known, backed by `alloc`.
    fn empty_in(alloc: blaze_own::Alloc<'static>) -> BucketIndex {
        BucketIndex {
            alloc,
            by_shape: Covariant::new(Map::new(), alloc),
            any: Covariant::new(Map::new(), alloc),
            unread: Covariant::new(Set::new(), alloc),
            unread_by_shape: Covariant::new(Map::new(), alloc),
            unread_any: Covariant::new(CapVec::new(), alloc),
            unread_blind: Covariant::new(CapVec::new(), alloc),
            inherent_by_shape: Covariant::new(Map::new(), alloc),
            inherent_any: Covariant::new(Set::new(), alloc),
            lowered: 0,
            no_checker_type: 0,
            failed: blaze_own::Vec::new_in(alloc),
            unread_why: blaze_own::Vec::new_in(alloc),
            negative: Covariant::new(Map::new(), alloc),
            krates: Covariant::new(Map::new(), alloc),
            homes: Covariant::new(Map::new(), alloc),
            bare: Covariant::new(Set::new(), alloc),
            crate_state: Covariant::new(CapVec::new(), alloc),
            by_text: HashSet::new_in(alloc),
            blanket: Covariant::new(Set::new(), alloc),
            bounded: Covariant::new(Map::new(), alloc),
            lazy_filed: Covariant::new(CapVec::new(), alloc),
            filed_from_rows: 0,
            filed_from_text: 0,
            row_misses: [0; 6],
            no_rows: false,
            table_reads: None,
            body_replay: None,
            tables_cache: None,
            indexed: asked::Indexed::new(alloc),
            alias_shapes: None,
        }
    }

    /// Creates an empty lazy [`BucketIndex`] backed by `alloc` (`HEADS_STRETCH_FRAME` under
    /// stretch reuse).
    pub(crate) fn lazy_in<'n, S: NamesSource<'n>>(names: S, alloc: blaze_own::Alloc<'static>) -> BucketIndex {
        let mut b = BucketIndex::empty_in(alloc);
        let crates = names.crate_count();
        // Unknown until asked ([`Buckets::admit`]): the wide side, as `admits` reads a crate
        // with no row.
        with alloc = alloc {
            b.crate_state.resize(crates, CrateState { incoherent: true, linked: None });
            b.lazy_filed.resize(crates, false);
        }
        b
    }

    /// Binds per-body fields (`table_reads`, `failed`, `unread_why`, `body_replay`) to `work`
    /// (`BODY_SCRATCH`) before checking a body over a stretch-reused [`BucketIndex`], leaving
    /// persistent filing tables and `tables_cache` in `self.alloc` (`HEADS_STRETCH_FRAME`).
    /// Mirrors [`Store::begin_body_reuse`].
    pub(crate) fn begin_body_reuse(&mut self, work: blaze_own::Alloc<'static>) {
        self.lowered = 0;
        self.failed = blaze_own::Vec::new_in(work);
        self.unread_why = blaze_own::Vec::new_in(work);
        self.table_reads = None;
        self.body_replay = Some(BodyReplay::new(work));
    }

    /// Detaches every `work`-backed per-body field back to an empty zero-capacity shell in
    /// `heads_alloc` (`None` for options) BEFORE `BODY_SCRATCH` resets, guaranteeing zero
    /// dangling pointers into `work` and zero per-body bytes leaked into `HEADS_STRETCH_FRAME`.
    /// Mirrors [`Store::end_body_reuse`].
    pub(crate) fn end_body_reuse(&mut self, heads_alloc: blaze_own::Alloc<'static>) {
        self.lowered = 0;
        self.failed = blaze_own::Vec::new_in(heads_alloc);
        self.unread_why = blaze_own::Vec::new_in(heads_alloc);
        self.table_reads = None;
        self.body_replay = None;
    }

    /// Per-body scratch allocator for transient candidate lists: `BODY_SCRATCH` when reusing
    /// across a stretch, else `self.alloc`.
    #[inline]
    fn work_alloc(&self) -> blaze_own::Alloc<'static> {
        self.body_replay.as_ref().map_or(self.alloc, |r| r.alloc)
    }

    fn ensure_alias_cache(&mut self) {
        if self.alias_shapes.is_none() {
            self.alias_shapes = Some(Covariant::new(Map::new(), self.alloc));
        }
    }

    /// Resets per-store bookkeeping so this index can back a fresh [`Buckets`] over another
    /// [`Store`] while keeping all crate-level impl filings and bucket lookups intact.
    pub(crate) fn clear_for_store(&mut self) {
        self.failed.clear();
        self.lowered = 0;
        self.table_reads = None;
        self.body_replay = None;
    }

    /// Number of crates whose unfiled impl list has already been filed in this index.
    pub(crate) fn unfiled_crates_len(&self) -> usize {
        self.indexed.unfiled.len()
    }

    /// THE CAUSE REMOVED, for tests/front2_records.rs only (rule 23): from now on
    /// [`Buckets::admit`] files every impl from its header's text, never from its row, so the
    /// test can count the texts a candidates question opens without the rows.
    #[doc(hidden)]
    pub fn plant_no_rows(&mut self) {
        self.no_rows = true;
    }

    /// Whether this was made by [`Buckets::lazy_in`] (a caller then calls [`Buckets::admit`]
    /// before each question; over [`Buckets::new_in`] every impl is filed already).
    pub fn is_lazy(&self) -> bool {
        !self.lazy_filed.is_empty()
    }

    /// Files the impls of every crate `home` admits that is not filed yet (nothing over
    /// [`Buckets::new_in`]). The crates a question could involve are the ones its home names: the
    /// trait's crate and the self type's (`trait_home`), the type's (`inherent_home`); a home
    /// that does not narrow (`Home::Any`) files every crate, and `Home::Incoherent` first asks
    /// each crate whether it may write incoherent impls (its items record's header).
    /// Returns how many crates this call filed.
    pub fn admit<'n, S: NamesSource<'n>>(&mut self, names: S, home: Homes) -> usize {
        if home.all == Home::Scoped || !self.is_lazy() {
            return 0;
        }
        // Over a bucket index no crate is filed whole: the question's own buckets are filed
        // by `Buckets::admit_asked`, which the caller calls next with the question.
        if names.has_buckets() && !self.no_rows {
            return 0;
        }
        // Every field: a new kind of home is a compile error here, not a crate left unfiled.
        // Only canonical ownership also constrains the iteration range.
        let Homes { all, bare, blanket, local } = home;
        let mut filed = 0;
        let range = match local {
            Local::Owned(c) => c..c.saturating_add(1).min(self.lazy_filed.len()),
            Local::In(_) | Local::Any | Local::Nowhere => 0..self.lazy_filed.len(),
        };
        for krate in range {
            if self.lazy_filed.as_slice().get(krate) != Some(&false) {
                continue;
            }
            if [all, bare, blanket].contains(&Home::Incoherent) {
                // Not answered (no record: the source filed it): the wide side.
                if let Some(state) = self.crate_state.as_mut_slice().get_mut(krate) {
                    state.incoherent = names.may_write_incoherent(krate).unwrap_or(true);
                }
            }
            if !(self.admits(all, krate) || self.admits(bare, krate) || self.admits(blanket, krate)) {
                continue;
            }
            let Some(slot) = self.lazy_filed.as_mut_slice().get_mut(krate) else { break };
            *slot = true;
            filed += 1;
            // A proc-macro unit the program reaches answers none of its questions; the
            // program's own crate (0) does, a proc macro's too (linked.rs `links_unit`).
            if !self.crate_linked(names, krate) {
                continue;
            }
            let mut rows = Covariant::new(CapVec::new(), self.alloc);
            if !self.no_rows && names.each_impl_row(krate, &mut |row| with alloc = self.alloc { rows.push(row) }) {
                let mut aliases = self.alias_shapes.take();
                let alloc = self.alloc;
                let counts = file_rows_in(names, krate, &rows, aliases.as_mut(), alloc, &mut |f| self.take(names, krate, f));
                self.alias_shapes = aliases;
                self.count(counts);
            } else {
                // Every impl of a source with no impl rows is read from its header's text.
                let mut impls = Covariant::new(CapVec::new(), self.alloc);
                names.each_impl(krate, &mut |at| with alloc = self.alloc { impls.push(at) });
                // By key: the order impls are filed in is a function of the records.
                impls.sort_by_key(|at| at.key);
                self.filed_from_text = self.filed_from_text.saturating_add(u32::try_from(impls.len()).unwrap_or(u32::MAX));
                self.file_all(names, &impls);
            }
        }
        filed
    }

    /// Files each impl of `impls` by its header as written.
    fn file_all<'n, S: NamesSource<'n>>(&mut self, names: S, impls: &[super::index::ImplAt<'n>]) {
        let alloc = self.alloc;
        for at in impls.iter() {
            let f = file_text(names, at, alloc);
            self.take(names, at.krate, f);
        }
    }

    /// Files one impl of crate `krate` as [`file_rows`] or [`file_text`] read it: the one
    /// place a [`Filing`] lands in this index.
    fn take<'n, S: NamesSource<'n>>(&mut self, names: S, krate: usize, f: Filing) {
        with alloc = self.alloc { self.krates.insert(f.key, krate); }
        if f.blanket {
            with alloc = self.alloc { self.blanket.insert(f.key); }
        }
        if f.by_text {
            self.by_text.insert(f.key);
        }
        self.put(f.key, f.filed, f.unread_bare);
        self.bound(names, f.key, krate, f.path_self);
    }

    /// Adds what one [`file_rows`] call filed to the counts.
    fn count(&mut self, counts: FileCounts) {
        self.filed_from_rows += counts.from_rows;
        self.filed_from_text += counts.from_text;
        for (total, n) in self.row_misses.iter_mut().zip(counts.row_misses) {
            *total += n;
        }
    }

    /// Keeps `key` (an impl of crate `krate` just filed at every shape) in [`Buckets::bounded`]
    /// when what its header says (`path_self`) bounds it by the coherence rules: an inherent
    /// impl of a crate that may not write incoherent impls (as the source says; not said is
    /// the wide side), or a trait impl of another crate's trait written with no argument.
    fn bound<'n, S: NamesSource<'n>>(&mut self, names: S, key: LibKey, krate: usize, path_self: Option<PathSelf>) {
        let bounded = match path_self {
            None => false,
            Some(PathSelf::Inherent) => names.may_write_incoherent(krate) == Some(false),
            Some(PathSelf::Trait { of, bare }) => bare && of.is_some_and(|c| c != krate),
        };
        if bounded {
            with alloc = self.alloc { self.bounded.insert(key, krate); }
        }
    }

    /// Whether the impl `k` may answer a question whose self type can be local to `local`'s
    /// crates: always, unless `k` is bounded ([`Buckets::bounded`]) to a crate `local` excludes.
    fn may_be_local(&self, k: LibKey, local: Local) -> bool {
        let Some(&krate) = self.bounded.get().0.get(&k) else { return true };
        match local {
            Local::Any => true,
            Local::In(c) | Local::Owned(c) => c == krate,
            Local::Nowhere => false,
        }
    }

    /// Puts the impl `key` in the lists `filed` names: the one place an impl is filed, from
    /// its header's text ([`Buckets::file_all`]) or from its row ([`file_row`]).
    /// `unread_bare`: for an unread trait impl, whether its trait is written with no type or
    /// const argument ([`bare_text`]).
    fn put(&mut self, key: LibKey, filed: Filed, unread_bare: bool) {
        let b = self;
        with alloc = b.alloc {
            if let Filed::Trait(_, _, true) = filed {
                b.bare.insert(key);
            }
            match filed {
                Filed::Trait(tr, Some(s), _) => {
                    push(&mut b.by_shape, (tr, s), key);
                    if let Some(group) = numeric_group(s) {
                        push(&mut b.by_shape, (tr, group), key);
                    }
                }
                Filed::Trait(tr, None, _) => push(&mut b.any, tr, key),
                Filed::Inherent(Some(s)) => push(&mut b.inherent_by_shape, s, key),
                Filed::Inherent(None) => {
                    b.inherent_any.insert(key);
                }
                Filed::NoCheckerType => b.no_checker_type += 1,
                Filed::Negative(tr, shape) => push(&mut b.negative, tr, (key, shape)),
                Filed::Unread(why, shape) => {
                    b.unread.insert(key);
                    // An unread trait impl written with no type or const argument on its trait
                    // is judged by `Homes::bare` as a read one is: if it is of the asked trait
                    // at all, that trait's parameters are at their defaults, so where those
                    // are `Self` only its self type can be its crate's local type.
                    if why.is_trait_impl() && unread_bare {
                        b.bare.insert(key);
                    }
                    match (why.is_trait_impl(), shape) {
                        (false, _) => b.unread_blind.push(key),
                        (true, None) => b.unread_any.push(key),
                        (true, Some(s)) => {
                            push(&mut b.unread_by_shape, s, key);
                            if let Some(group) = numeric_group(s) {
                                push(&mut b.unread_by_shape, group, key);
                            }
                        }
                    }
                    b.unread_why.push((key, why));
                }
            }
        }
    }

    /// The candidates for `trait_` at `shape`, each once.
    pub fn trait_candidates(&self, trait_: ItemKey, shape: Shape, home: Homes) -> blaze_own::Vec<LibKey, blaze_own::Alloc<'static>> {
        let mut out = blaze_own::Vec::new_in(self.work_alloc());
        if home.all == Home::Scoped {
            return out;
        }
        out.extend_from_slice(self.by_shape.get().0.get(&(trait_, shape)).map_or(&[], |v| v.as_slice()));
        out.extend_from_slice(self.any.get().0.get(&trait_).map_or(&[], |v| v.as_slice()));
        out.extend_from_slice(self.unread_by_shape.get().0.get(&shape).map_or(&[], |v| v.as_slice()));
        out.extend_from_slice(&self.unread_any);
        out.extend_from_slice(&self.unread_blind);
        self.keep_home(&mut out, home);
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Drops the impls written outside `home` (an impl of no known crate stays; a bare trait
    /// impl is judged by `home.bare`, any other by `home.all`). A blanket impl is judged by
    /// `home.blanket` first: its trait's crate alone, the narrowest of the three. A bounded
    /// impl ([`Buckets::bounded`]) is also judged by `home.local`.
    fn keep_home(&self, out: &mut blaze_own::Vec<LibKey, blaze_own::Alloc<'static>>, home: Homes) {
        if home == Homes::ANY {
            return;
        }
        out.retain(|k| {
            if let Local::Owned(owner) = home.local {
                return check_canonical_impl_ownership(owner, self.krate(*k)).is_ok() && !self.blanket.contains(k);
            }
            let h = if self.blanket.contains(k) {
                home.blanket
            } else if self.bare.contains(k) {
                home.bare
            } else {
                home.all
            };
            self.krate(*k).map_or(true, |c| self.admits(h, c)) && self.may_be_local(*k, home.local)
        });
    }

    /// Whether `krate` is linked for impl lookup (root or non-proc-macro), memoized once per
    /// crate on this [`BucketIndex`] so repeated impl questions do not re-query `names.proc_macro`
    /// and re-offer `NameCell::Root` on every crate. When stretch-reused (`body_replay` is
    /// `Some`), replays `names.proc_macro(krate)` once per body/crate so every body records the
    /// exact `NameCell::Root` reads of a fresh index (rule 21).
    pub(super) fn crate_linked<'n, S: NamesSource<'n>>(&mut self, names: S, krate: usize) -> bool {
        if let Some(linked) = self.crate_state.as_slice().get(krate).and_then(|s| s.linked) {
            if self.body_replay.as_mut().is_some_and(|r| r.mark_root(krate)) {
                let _ = names.proc_macro(krate);
            }
            return linked;
        }
        if let Some(r) = self.body_replay.as_mut() {
            r.mark_root(krate);
        }
        let linked = super::linked::links_unit(krate == 0, names.proc_macro(krate) == Some(true));
        if let Some(slot) = self.crate_state.as_mut_slice().get_mut(krate) {
            slot.linked = Some(linked);
        }
        linked
    }

    /// Whether an impl written in crate `krate` can be in `home`.
    pub fn admits(&self, home: Home, krate: usize) -> bool {
        match home {
            Home::Scoped => false,
            Home::Any => true,
            Home::In(a, b) => krate == a || b == Some(krate),
            // A crate the names library has no row for stays on the wide side.
            Home::Incoherent => self.crate_state.as_slice().get(krate).map_or(true, |s| s.incoherent),
        }
    }

    /// The crate impl `k` is written in.
    pub fn krate(&self, k: LibKey) -> Option<usize> {
        self.krates.get().0.get(&k).copied()
    }

    /// The home the answered trait question was narrowed to.
    pub fn home_of(&self, trait_: ItemKey, shape: Shape) -> Homes {
        self.homes.get().0.get(&(trait_, shape)).copied().unwrap_or(Homes::ANY)
    }

    /// The negative impls of `trait_` (any self type) written where `home` admits (the orphan
    /// rules bound a negative impl as they bound a positive one), sorted by key. Narrowed by
    /// the home like the candidates: before, every negative impl of the trait filed so far was
    /// one, so a question about `Bee` asked after one about `A` held `a`'s `impl !Tr for
    /// NotTr` (its crate filed by the first question) and asked first did not: its candidates,
    /// the headers lowered for it and so its gap depended on what the job asked before it
    /// (rule 21; tests/front2_buckets_order.rs found it).
    ///
    /// And narrowed by the shape, as the positive candidates are: only a negative impl whose
    /// self type can be `shape` (a blanket one, or one filed at `shape`; every integer width
    /// for `{integer}`). Over the impl tables a question reads only its shape's buckets, so
    /// the trait's other negatives are filed only by other questions; read whole, the answer
    /// depended on what was asked before (rule 21; tests/front2_buckets_order.rs found it).
    pub fn negative_of(&self, trait_: ItemKey, shape: Shape, home: Homes) -> blaze_own::Vec<LibKey, blaze_own::Alloc<'static>> {
        let mut out = blaze_own::Vec::new_in(self.work_alloc());
        if home.all == Home::Scoped {
            return out;
        }
        let filed = self.negative.get().0.get(&trait_).map_or(&[] as &[_], |v| v.as_slice());
        out.extend(filed.iter().filter(|(_, at)| fits(*at, shape)).map(|(k, _)| *k));
        self.keep_home(&mut out, home);
        out.sort_unstable();
        out
    }

    /// The candidates for an inherent fn of `shape`, each once.
    pub fn inherent_candidates(&self, shape: Shape, home: Homes) -> blaze_own::Vec<LibKey, blaze_own::Alloc<'static>> {
        let mut out = blaze_own::Vec::new_in(self.work_alloc());
        out.extend_from_slice(self.inherent_by_shape.get().0.get(&shape).map_or(&[], |v| v.as_slice()));
        out.extend(self.inherent_any.iter().copied());
        // A trait impl (its trait written in its header's text, though unread, refused or
        // lost by the lowering: `written_trait`) is never an inherent candidate; `unread_blind`
        // holds only impls whose header text does not read as an impl at all.
        out.extend_from_slice(&self.unread_blind);
        self.keep_home(&mut out, home);
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Whether `k` was filed as unread (its trait path names nothing as written).
    pub fn is_unread(&self, k: LibKey) -> bool {
        self.unread.contains(&k)
    }

    /// Whether `k` is a candidate of questions it may not answer: unread, or an inherent impl
    /// whose self type's shape was not read as written (an alias, a qualified path). Such a
    /// candidate's failed header is a listed gap of the body, not the end of its check.
    pub fn is_unsure(&self, k: LibKey) -> bool {
        self.is_unread(k) || self.inherent_any.contains(&k)
    }

    /// Records an unread candidate whose header failed.
    pub fn fail(&mut self, k: LibKey, why: Box<str>) {
        if let Err(at) = self.failed.binary_search_by_key(&k, |f| f.0) {
            self.failed.insert_shift(at, (k, why));
        }
    }

    pub fn has_failed(&self, k: LibKey) -> bool {
        self.failed.binary_search_by_key(&k, |f| f.0).is_ok()
    }

    /// How the impls were filed: (under a trait and a shape, under a trait's "any", inherent
    /// by shape, inherent "any", unread).
    pub fn filed(&self) -> [usize; 5] {
        let shaped = self.by_shape.iter().filter(|((_, s), _)| !matches!(s, Shape::AnyInt | Shape::AnyFloat)).map(|(_, v)| v.len()).sum();
        let any = self.any.values().map(|v| v.len()).sum();
        let inherent = self.inherent_by_shape.values().map(|v| v.len()).sum();
        [shaped, any, inherent, self.inherent_any.len(), self.unread.len()]
    }

    /// The failed candidate `k` with why (owned: the list it is in grows through `&self` of
    /// the buckets, so no borrow of it leaves the index).
    fn failed_why(&self, k: LibKey) -> Option<(LibKey, Box<str>)> {
        let at = self.failed.binary_search_by_key(&k, |f| f.0).ok()?;
        Some((k, self.failed.get(at)?.1.clone()))
    }
}

impl Buckets {
    /// Answers `trait_` at `shape` from its candidates' headers, which `store` must hold. A
    /// question is answered once a run, as [`Buckets::answer_inherent`] is: every body that
    /// reads it reads the first answer, its home and its gap (rule 21: one key, one answer).
    /// Through `&self`: the answer is a new row ([`Rows`]), so a slice an earlier answer handed
    /// out stays where it is.
    ///
    /// Only the impls of the crates `sight` sees are candidates ([`Seen`]): the answer is
    /// filed under its `seen`, so a body of core and a body of a crate downstream of it read
    /// two answers of `u32: PartialEq<_>`, each its own crate's, whichever is asked first.
    pub fn answer(&self, store: &Store<'_>, trait_: ItemKey, shape: Shape, home: Homes, sight: Sight<'_>) -> Result<(), Unfilled> {
        let asked = (trait_, shape, sight.seen);
        if self.answers.contains_key(&asked) {
            return Ok(());
        }
        let candidates = {
            // The negative impls are candidates too: the solver reads their polarity (a negative
            // impl decides an auto trait's structural rule and never meets a positive goal).
            let mut candidates = self.trait_candidates(trait_, shape, home);
            let ix = self.index();
            candidates.extend_from_slice(&ix.negative_of(trait_, shape, home));
            candidates.retain(|k| sight.sees(ix.krate(*k)));
            candidates.sort_unstable();
            candidates.dedup();
            candidates
        };
        self.answer_candidates(store, trait_, shape, home, sight, &candidates)
    }

    /// [`Buckets::answer`] reusing the caller's already assembled, sight-filtered, sorted, and
    /// deduplicated candidate list (`check::trait_question`).
    pub(crate) fn answer_candidates(&self, store: &Store<'_>, trait_: ItemKey, shape: Shape, home: Homes, sight: Sight<'_>, candidates: &[LibKey]) -> Result<(), Unfilled> {
        let asked = (trait_, shape, sight.seen);
        if self.answers.contains_key(&asked) {
            return Ok(());
        }
        let view = store.tys.view();
        let work_alloc = store.work_alloc();
        let mut rows = Covariant::new(CapVec::new(), work_alloc);
        // Both callers supply sorted unique library keys. Filtering this one question in
        // place keeps exact and blanket impls interleaved in checker-key order.
        let mut first_failed = None;
        let mut used_provisional = false;
        {
            // The index borrowed once (`Buckets::index_mut`): inside, only the index's own
            // methods and reads of `store`'s rows.
            let mut ix = self.index_mut();
            with alloc = ix.alloc { ix.homes.insert((trait_, shape), home); }
            for &k in candidates {
                if ix.has_failed(k) {
                    first_failed = first_failed.or(Some(k));
                    continue;
                }
                let key = checker_of(k);
                let (h, provisional) = store.impl_or_provisional(key).ok_or(Unfilled::Impl(k))?;
                if provisional {
                    used_provisional = true;
                }
                // A header built WITHOUT the trait its text names answers nothing: it is the
                // question's gap, never an impl left out of the answer unseen.
                if h.trait_.is_none() && ix.by_text.contains(&k) {
                    ix.fail(k, Box::from("its header's text names a trait; the header as lowered holds none"));
                    first_failed = first_failed.or(Some(k));
                    continue;
                }
                if h.trait_ == Some(trait_) {
                    let head = shape_of(view, h.self_ty);
                    if let Local::Owned(owner) = home.local {
                        if let Err(error) = check_canonical_impl_ownership(owner, ix.krate(k)) {
                            ix.fail(k, format!("invalid canonical impl ownership: {error:?}").into_boxed_str());
                            first_failed = first_failed.or(Some(k));
                            continue;
                        }
                        // A blanket cannot own the nominal type of the query.
                        if head != Some(shape) {
                            continue;
                        }
                    }
                    if fits(head, shape) {
                        with alloc = work_alloc { rows.push((key, h)); }
                    }
                }
            }
        }
        let mut got = blaze_own::Vec::with_capacity_in(rows.len(), self.alloc);
        let mut fps = blaze_own::Vec::with_capacity_in(rows.len(), self.alloc);
        for &(key, h) in rows.iter() {
            got.push(key);
            fps.push(blaze_typeck::infer::fingerprint_portable_impl(view, h.self_ty, h.trait_args.list()));
        }
        // The gap and fingerprints first: a reader asks `trait_gap` / `impl_fingerprints`
        // once `answers` is populated.
        if let Some(k) = first_failed {
            self.answer_failed.insert(asked, k);
        }
        if home.all == Home::Scoped {
            with alloc = self.alloc {
                self.scoped_answers.borrow_mut().insert(asked);
            }
        }
        self.answer_fps.insert(asked, fps);
        self.answers.insert(asked, got);
        if used_provisional {
            let list = self.provisional_answers.get_or_init(|| RefCell::new(Covariant::new(CapVec::new(), self.alloc)));
            let mut list = list.borrow_mut();
            if !list.iter().any(|&a| a == asked) {
                with alloc = self.alloc { list.push(asked); }
            }
        }
        Ok(())
    }

    /// Removes trait question answers that depended on provisional impl headers so subsequent
    /// checks lower and cache the complete `ImplHead`.
    pub(super) fn clear_provisional(&self) {
        let Some(list) = self.provisional_answers.get() else { return };
        let mut list = list.borrow_mut();
        for &asked in list.iter() {
            self.answers.remove(&asked);
            self.answer_fps.remove(&asked);
            self.answer_failed.remove(&asked);
        }
        list.clear();
    }

    /// A test's removed cause (rule 23): every trait question, a checked body's too, takes the
    /// impls of every crate of the program (the answer is still filed under its [`Seen`]).
    pub fn plant_whole_program_sight(&mut self) {
        self.whole_program_sight = true;
    }

    /// The crates a trait question asked for `seen` may take impls of: the program's, or
    /// crate `c`'s dependency closure ([`SightRow`]: from the crate list, no read, over the
    /// records' crate 0 and over the solved names), made once per crate in `alloc` (the
    /// store's: [`Store::tys`]). Not told is a typed refusal, never the whole program in its
    /// place (rule 3).
    pub fn sight<'n, S: NamesSource<'n>>(&self, names: S, seen: Seen, alloc: blaze_own::Alloc<'static>) -> Result<Sight<'_>, Unseen> {
        let Seen::From(krate) = seen else { return Ok(Sight::PROGRAM) };
        if self.whole_program_sight {
            return Ok(Sight { seen, row: None });
        }
        let rows = self.sights.get_or_init(|| Rows::new_in(alloc));
        if let Some(row) = rows.get(&krate) {
            return Ok(Sight { seen, row: Some(row) });
        }
        match rows.insert_absent(krate, SightRow::of(names, krate, alloc)?) {
            Some(row) => Ok(Sight { seen, row: Some(row) }),
            // `insert_absent` returns the live row it just filed.
            None => Err(Unseen::NotAnswered { krate }),
        }
    }

    /// The sight [`Buckets::sight`] made for `seen`, asked again with no names source: what a
    /// body's read list keeps of its impl questions' bucket rows (front2 reads.rs
    /// `facts_with_buckets`). A crate whose bodies asked no trait question has none made:
    /// refused by name ([`Unseen::NotMade`]), never the whole program's in its place.
    pub fn sight_made(&self, seen: Seen) -> Result<Sight<'_>, Unseen> {
        let Seen::From(krate) = seen else { return Ok(Sight::PROGRAM) };
        if self.whole_program_sight {
            return Ok(Sight { seen, row: None });
        }
        match self.sights.get().and_then(|rows| rows.get(&krate)) {
            Some(row) => Ok(Sight { seen, row: Some(row) }),
            None => Err(Unseen::NotMade { krate }),
        }
    }

    /// Answers the inherent items of `shape` named `name` from the headers of `candidates`
    /// alone (sorted by key; the inherent candidates of the shape that declare a member of the
    /// name, `check::make_once`'s filter by `member_names::may_declare`), which `store` must
    /// hold: no fn's signature is made or read (brief 14). An impl that declares no member of
    /// the name is no candidate, so its header (and the anonymous constants in it) is never
    /// needed for the answer, nor its refusal a gap of it.
    pub fn answer_inherent(&self, store: &Store<'_>, shape: Shape, name: Name, candidates: &[LibKey]) -> Result<(), Unfilled> {
        if self.inherent_done.contains_key(&(shape, name)) {
            return Ok(());
        }
        let view = store.tys.view();
        let mut first_failed = None;
        let mut got = blaze_own::Vec::new_in(self.alloc);
        for &k in candidates {
            if self.has_failed(k) {
                first_failed = first_failed.or(Some(k));
                continue;
            }
            let ck = checker_of(k);
            let h = store.impls.get(&ck).ok_or(Unfilled::Impl(k))?;
            if h.trait_.is_some() || shape_of(view, h.self_ty) != Some(shape) {
                continue;
            }
            for (at, &(n, f)) in h.fns.iter().enumerate() {
                if n != name {
                    continue;
                }
                // A name is answered from the impl's member list and each fn's `self` read
                // from its text (`ImplHead::fn_self`), never from a made signature: a fn's
                // signature is its own want (heads.rs `Want::MemberFn`), made when the fn is
                // used, and one refused then is the gap of that fn alone (`Gap::FnHead`, from
                // `fn_sig`). So the answer is the impls' text's, whatever was made before it.
                let self_param = *h.fn_self.get(at).ok_or(Unfilled::Fn(f))?;
                got.push(AssocItem { container: ck, item: f, kind: AssocKind::Fn { self_param } });
            }
            for &(n, c) in h.consts.iter() {
                if n == name {
                    got.push(AssocItem { container: ck, item: c, kind: AssocKind::Const });
                }
            }
        }
        got.sort_unstable_by_key(|a| a.item);
        // The items before the question is marked answered: a reader asks `inherent` only
        // of an answered question.
        self.inherent.insert((shape, name), got);
        self.inherent_done.insert((shape, name), first_failed);
        Ok(())
    }

    /// Every trait question answered so far, with its answer, in a stable order (for a work
    /// list naming what selection was asked and what it found).
    pub fn answered(&self) -> Vec<(ItemKey, Shape, &[ItemKey]), blaze_own::Alloc<'static>> {
        let mut out = Vec::new_in(self.alloc);
        // One row per question and sight ([`Seen`]): two rows of one question differ in their
        // impls, which order them too (equal rows print the same, in whichever order).
        out.extend(self.answers.iter().map(|(&(t, s, _), v)| (t, s, v.as_slice())));
        out.sort_unstable_by(|a, b| (a.0, format!("{:?}", a.1), a.2).cmp(&(b.0, format!("{:?}", b.1), b.2)));
        out
    }

    /// The whole program's answer for `trait_` at `shape`, once made ([`Seen::Program`]).
    pub fn impls_of(&self, trait_: ItemKey, shape: Shape) -> Option<&[ItemKey]> {
        self.impls_seen(trait_, shape, Seen::Program)
    }

    /// The answer for `trait_` at `shape` from the impls `seen` names, once made.
    pub fn impls_seen(&self, trait_: ItemKey, shape: Shape, seen: Seen) -> Option<&[ItemKey]> {
        self.answers.get(&(trait_, shape, seen)).map(|v| v.as_slice())
    }

    /// Precomputed 16-byte SIMD fingerprints aligned 1:1 with [`Buckets::impls_of`].
    pub fn impl_fingerprints(&self, trait_: ItemKey, shape: Shape) -> Option<&[blaze_solve::prefilter::Fingerprint]> {
        self.impl_fingerprints_seen(trait_, shape, Seen::Program)
    }

    /// Precomputed 16-byte SIMD fingerprints aligned 1:1 with [`Buckets::impls_seen`].
    pub fn impl_fingerprints_seen(&self, trait_: ItemKey, shape: Shape, seen: Seen) -> Option<&[blaze_solve::prefilter::Fingerprint]> {
        self.answer_fps.get(&(trait_, shape, seen)).map(|v| v.as_slice())
    }

    /// The failed candidate (the least key, with why) of the answered trait question, if any:
    /// its answer may miss that impl, so asking it is a gap, never an answer. The whole
    /// program's question ([`Seen::Program`]).
    pub fn trait_gap(&self, trait_: ItemKey, shape: Shape) -> Option<(LibKey, Box<str>)> {
        self.trait_gap_seen(trait_, shape, Seen::Program)
    }

    /// [`Buckets::trait_gap`] of the question asked for `seen`.
    pub fn trait_gap_seen(&self, trait_: ItemKey, shape: Shape, seen: Seen) -> Option<(LibKey, Box<str>)> {
        if self.scoped_answers.borrow().contains(&(trait_, shape, seen)) && self.answers.contains_key(&(trait_, shape, seen)) {
            if let WitnessResolution::Ambiguous(first, second) = self.witnesses.resolve(trait_, shape) {
                return Some((first, format!("ambiguous scoped witnesses {first:x} and {second:x}").into_boxed_str()));
            }
        }
        let k = *self.answer_failed.get(&(trait_, shape, seen))?;
        self.index().failed_why(k)
    }

    /// The failed candidate (the least key, with why) of the answered inherent question
    /// (`shape`, `name`), if any: a refused impl that declares no member of the name is none.
    pub fn inherent_gap(&self, shape: Shape, name: Name) -> Option<(LibKey, Box<str>)> {
        let k = self.inherent_done.get(&(shape, name)).copied().flatten()?;
        self.index().failed_why(k)
    }

    /// The inherent items of `shape` named `name`, once that question is answered.
    pub fn inherent(&self, shape: Shape, name: Name) -> Option<&[AssocItem]> {
        if !self.inherent_done.contains_key(&(shape, name)) {
            return None;
        }
        Some(self.inherent.get(&(shape, name)).map_or(&[], |v| v.as_slice()))
    }
}

#[cfg(test)]
mod trait_crates_tests {
    use super::{Home, Homes, ItemKey, Local, Mutbl, Shape, trait_crates};

    #[test]
    fn unnameable_and_foreign_shapes_narrow_trait_homes_by_orphan_rules() {
        let home = Some(3);
        let one_param = (1, false);
        let defaulted_two = (2, true);
        let multi_param = (2, false);
        let only_home = Home::In(3, None);

        for shape in [
            Shape::Param,
            Shape::Closure,
            Shape::FnDef(ItemKey(7)),
            Shape::Opaque(ItemKey(8)),
            Shape::Pat,
            Shape::Dynamic(None),
        ] {
            let h1 = trait_crates(home, shape, Local::Nowhere, one_param);
            assert_eq!(h1, Homes { all: only_home, bare: only_home, blanket: only_home, local: Local::Any }, "1-param at {shape:?}");

            let h2 = trait_crates(home, shape, Local::Nowhere, defaulted_two);
            assert_eq!(h2, Homes { all: Home::Any, bare: only_home, blanket: only_home, local: Local::Any }, "defaulted 2-param at {shape:?}");

            let h3 = trait_crates(home, shape, Local::Nowhere, multi_param);
            assert_eq!(h3, Homes { all: Home::Any, bare: Home::Any, blanket: only_home, local: Local::Any }, "multi-param at {shape:?}");
        }

        // Foreign types are local to their defining crate (just like non-fundamental ADTs).
        let foreign = trait_crates(home, Shape::Foreign(ItemKey(9)), Local::In(5), one_param);
        assert_eq!(foreign, Homes { all: Home::In(3, Some(5)), bare: Home::In(3, Some(5)), blanket: only_home, local: Local::Any });

        // References remain fundamental -> wide (`Home::Any`) for `all` and `bare`.
        let rf = trait_crates(home, Shape::Ref(Mutbl::Not), Local::Any, one_param);
        assert_eq!(rf, Homes { all: Home::Any, bare: Home::Any, blanket: only_home, local: Local::Any });
    }

    #[test]
    fn classify_shape_head_handles_foreign_and_dynamic_identically_in_asked_and_records() {
        use blaze_id::{ContentId, ItemKey as LibKey};
        use blaze_scope::items_record::buckets::Head;
        use blaze_surface::{SelfShape, Shape as S};

        use super::{ShapeHead, TableOnlyShape, asked, classify_shape_head, records};

        let alloc = blaze_own::testing::heap().alloc();
        let k = ItemKey(42);
        let lib_key = LibKey(ContentId([0xAB; 32]));
        let lookup = |q: ItemKey| (q == k).then_some(lib_key);

        // `Adt(k)`, `Foreign(k)`, and `Dynamic(Some(k))` MUST classify identically as `Def(k)`
        // and produce matching definition heads/shapes in BOTH `asked.rs` and `records.rs`.
        for shape in [Shape::Adt(k), Shape::Foreign(k), Shape::Dynamic(Some(k))] {
            assert_eq!(classify_shape_head(&shape), ShapeHead::Def(k), "{shape:?}");

            let asked_heads = asked::heads_of_with_lib(shape, &lookup, alloc)
                .expect("asked heads_of must resolve Def(k)");
            assert_eq!(
                asked_heads.as_slice(),
                &[(Head::Named(lib_key), shape)],
                "asked.rs must emit Head::Named(lib) for {shape:?}"
            );

            let rec_shape = records::self_shape(shape, &lookup)
                .expect("records self_shape must resolve Def(k)");
            assert_eq!(rec_shape, SelfShape::new(S::Def(lib_key)).unwrap(), "{shape:?}");

            let rec_asked = records::asked_shapes_with_lib(shape, &lookup, alloc)
                .expect("records asked_shapes must resolve Def(k)");
            assert_eq!(rec_asked.as_slice(), &[rec_shape], "{shape:?}");
        }

        // Marker-only `Dynamic(None)` classifies as `TableOnly(DynMarker)`: empty in `asked.rs`
        // (covered by `Head::Any` + unfiled), `S::DynMarker` in `records.rs`.
        assert_eq!(classify_shape_head(&Shape::Dynamic(None)), ShapeHead::TableOnly(TableOnlyShape::DynMarker));
        let dyn_none_asked = asked::heads_of_with_lib(Shape::Dynamic(None), &lookup, alloc).unwrap();
        assert!(dyn_none_asked.is_empty());
        let dyn_none_rec = records::asked_shapes_with_lib(Shape::Dynamic(None), &lookup, alloc).unwrap();
        assert_eq!(dyn_none_rec.as_slice(), &[SelfShape::new(S::DynMarker).unwrap()]);

        // Placeholder shapes (`OutRef`, `Union`, `Record`, `Param`, `FnDef`, `Opaque`) agree too.
        for placeholder in [
            Shape::OutRef,
            Shape::Union(2),
            Shape::Record(1, 2),
            Shape::Param,
            Shape::FnDef(k),
            Shape::Opaque(k),
        ] {
            assert_eq!(classify_shape_head(&placeholder), ShapeHead::Placeholder, "{placeholder:?}");
            let a = asked::heads_of_with_lib(placeholder, &lookup, alloc).unwrap();
            assert!(a.is_empty(), "{placeholder:?}");
            let r = records::asked_shapes_with_lib(placeholder, &lookup, alloc).unwrap();
            assert_eq!(r.as_slice(), &[SelfShape::PLACEHOLDER], "{placeholder:?}");
        }
    }
}

#[cfg(test)]
mod discipline_bucket_tests {
    use super::*;
    use crate::front2::tables::head_tests::{Src, a, world_of};
    use blaze_id::ContentId;

    fn item(names: Src, name: &str) -> LibKey {
        let mut found = None;
        names.each_item(0, &mut |key, _module| {
            if names.name_of(key) == Some(name) {
                assert!(found.is_none(), "duplicate fixture declaration {name}");
                found = Some(key);
            }
        });
        found.expect("fixture declaration")
    }

    #[test]
    fn queued_fills_reuse_empty_answers_before_loading_coherence_heads() {
        use crate::front2::check::{BuildOrder, Records, make_for};
        use crate::front2::world_items::Fill;

        let (names, sized, frame) = world_of("#![no_std] pub trait Mark {} pub struct Data;");
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        let index = Index::from_source_in(names, &[0, 1], a()).unwrap();
        let mark = item(names, "Mark");
        let data = item(names, "Data");
        let t = checker_of(mark);
        let s = Shape::Adt(checker_of(data));
        let n = Name::of("read");
        let b = Buckets::lazy_in(names, a());
        b.answer_candidates(&store, t, s, Homes::ANY, Sight::PROGRAM, &[]).unwrap();
        b.answer_inherent(&store, s, n, &[]).unwrap();
        assert!(b.impls_seen(t, s, Seen::From(0)).is_none());
        let mut buckets = Some(b);
        let mut r = Records {
            names, keys: &mut keys, index: &index, store: &mut store, buckets: &mut buckets,
            order: BuildOrder::AsAsked, consts: None,
        };
        for fill in [Fill::Impls(t, s, Seen::Program), Fill::Inherent(s, n)] {
            make_for(&mut r, fill, t).unwrap();
        }
        assert!(!store.made(Want::Head(mark)));
        assert!(!store.made(Want::Head(data)));
    }

    #[test]
    fn one_shape_keeps_blanket_and_numeric_candidates_in_key_order() {
        let (names, sized, frame) = world_of("#![no_std]
            pub trait Mark<A> {}
            impl<T> Mark<bool> for T {}
            impl Mark<u8> for u8 {}
            impl Mark<u8> for u16 {}
            impl Mark<u8> for f32 {}");
        let mut keys = Keys::new_in(a());
        let mut store = Store::new(sized, frame, a());
        let t = checker_of(item(names, "Mark"));
        let mut candidates = blaze_own::Vec::new_in(a());
        names.each_impl(0, &mut |at| candidates.push(at.key));
        candidates.sort_unstable();
        assert_eq!(candidates.len(), 4);
        for &key in candidates.iter() {
            store.ensure(names, &mut keys, Want::Impl(key)).unwrap();
        }
        let b = Buckets::lazy_in(names, a());
        for (shape, count) in [(Shape::Param, 1), (Shape::Uint(UintTy::U8), 2), (Shape::AnyInt, 3), (Shape::AnyFloat, 2)] {
            b.answer_candidates(&store, t, shape, Homes::ANY, Sight::PROGRAM, &candidates).unwrap();
            let ids = b.impls_of(t, shape).unwrap();
            let fps = b.impl_fingerprints(t, shape).unwrap();
            assert_eq!(ids.len(), count);
            assert_eq!(fps.len(), count);
            assert!(ids.windows(2).all(|pair| pair[0] < pair[1]));
            let view = store.tys.view();
            for (id, fp) in ids.iter().zip(fps) {
                let h = store.impls.get(id).unwrap();
                assert!(fits(shape_of(view, h.self_ty), shape));
                assert_eq!(*fp, blaze_typeck::infer::fingerprint_portable_impl(view, h.self_ty, h.trait_args.list()));
            }
        }
    }

    #[test]
    fn declarations_drive_preparation_and_bucket_reads() {
        let (names, sized, frame) = world_of(r#"#![no_std]
            #[blaze::canonical] pub trait Law {}
            #[blaze::scoped] pub trait Codec {}
            #[blaze::canonical] #[blaze::scoped] pub trait Conflict {}
            /// #[blaze::scoped]
            #[blaze::scoped(extra)]
            #[blaze::canonical = "no"]
            pub trait Ord {}
            #[blaze::reflect] pub struct Value;
            impl Law for Value {}
        "#);
        let mut store = Store::new(sized, frame, a());
        let mut keys = Keys::new_in(a());
        let law = checker_of(item(names, "Law"));
        let codec = checker_of(item(names, "Codec"));
        let conflict = checker_of(item(names, "Conflict"));
        let ord = checker_of(item(names, "Ord"));
        let value = Shape::Adt(checker_of(item(names, "Value")));
        let external = Shape::Dynamic(Some(checker_of(sized.expect("core Sized"))));

        assert!(matches!(prepare_home(names, &mut keys, &mut store, Ask::Trait(conflict, value)), Err(HeadError::Item(..))));
        prepare_home(names, &mut keys, &mut store, Ask::Trait(ord, value)).unwrap();
        let rust = trait_home(names, &keys, &store, ord, value).unwrap();
        assert_eq!(rust, Homes { local: Local::In(0), ..trait_crates(Some(0), value, Local::In(0), (1, false)) });

        let mut buckets = Buckets::lazy_in(names, a());
        let scoped = Ask::Trait(codec, external);
        prepare_home(names, &mut keys, &mut store, scoped).unwrap();
        let lexical = trait_home(names, &keys, &store, codec, external).unwrap();
        assert_eq!(lexical, Homes::one(Home::Scoped));
        assert_eq!(buckets.admit_shared(names, &keys, lexical, scoped, a()).unwrap(), 0);
        assert_eq!(buckets.admit(names, lexical), 0);
        assert_eq!(buckets.admit_asked(names, &keys, lexical, scoped).unwrap(), 0);
        assert_eq!(buckets.crates_asked(), 0);
        assert_eq!(buckets.bucket_asks(), 0);

        let ask = Ask::Trait(law, external);
        prepare_home(names, &mut keys, &mut store, ask).unwrap();
        let home = trait_home(names, &keys, &store, law, external).unwrap();
        assert_eq!(home, Homes { local: Local::Owned(1), ..Homes::one(Home::In(1, None)) });
        buckets.admit_asked(names, &keys, home, ask).unwrap();
        assert_eq!(buckets.crates_asked_sorted().as_slice(), &[1]);
        assert!(trait_home(names, &keys, &store, law, Shape::Param).is_err());

        let local = trait_home(names, &keys, &store, law, value).unwrap();
        assert_eq!(local.local, Local::Owned(0));
        buckets.admit_shared(names, &keys, local, Ask::Trait(law, value), a()).unwrap();
        assert_eq!(buckets.trait_candidates(law, value, local).len(), 1);
    }

    #[test]
    fn lexical_answer_uses_a_real_impl_head_without_filing_global_buckets() {
        let (names, sized, frame) = world_of("#![no_std]
            #[blaze::scoped] pub trait Codec {}
            pub struct Data;
            impl Codec for Data {}");
        let mut keys = Keys::new_in(a());
        let mut store = Store::new(sized, frame, a());
        let t = checker_of(item(names, "Codec"));
        let s = Shape::Adt(checker_of(item(names, "Data")));
        let mut key = None;
        names.each_impl(0, &mut |at| key = Some(at.key));
        let key = key.expect("Codec impl");
        store.ensure(names, &mut keys, Want::Impl(key)).unwrap();
        let mut b = Buckets::lazy_in(names, a());
        let home = trait_home(names, &keys, &store, t, s).unwrap();
        b.answer(&store, t, s, home, Sight::PROGRAM).unwrap();
        assert!(b.impls_of(t, s).unwrap().is_empty());
        b.witnesses_mut().register(t, s, None, key);
        b.answer(&store, t, s, home, Sight::PROGRAM).unwrap();
        assert_eq!(b.impls_of(t, s).unwrap(), &[checker_of(key)]);
        assert_eq!(b.impl_fingerprints(t, s).unwrap().len(), 1);
        assert_eq!(b.crates_asked(), 0);
    }

    #[test]
    fn filed_remote_impls_never_answer_canonical_or_lexical_queries() {
        let t = ItemKey(13);
        let s = Shape::Foreign(ItemKey(17));
        let local = LibKey(ContentId([1; 32]));
        let remote = LibKey(ContentId([2; 32]));
        let unknown = LibKey(ContentId([3; 32]));
        let mut ix = BucketIndex::empty_in(a());
        with alloc = a() {
            ix.krates.insert(local, 1);
            ix.krates.insert(remote, 0);
        }
        for key in [local, remote, unknown] {
            ix.put(key, Filed::Trait(t, Some(s), true), false);
            ix.put(key, Filed::Negative(t, Some(s)), false);
        }
        let mut b = Buckets::of(ix);
        let rust = trait_crates(Some(0), s, Local::In(1), (1, false));
        assert_eq!(b.trait_candidates(t, s, rust).as_slice(), &[local, remote, unknown]);
        let law = Homes { local: Local::Owned(1), ..Homes::one(Home::In(1, None)) };
        assert_eq!(b.trait_candidates(t, s, law).as_slice(), &[local]);
        assert_eq!(b.negative_of(t, s, law).as_slice(), &[local]);

        let scoped = Homes::one(Home::Scoped);
        assert!(b.trait_candidates(t, s, scoped).is_empty());
        assert!(b.negative_of(t, s, scoped).is_empty());
        let json = Name::of("JsonSer");
        b.witnesses_mut().register(t, s, Some(json), remote);
        b.witnesses_mut().register(t, s, None, local);
        let (_, sized, frame) = world_of("#![no_std]");
        let store = Store::new(sized, frame, a());
        b.answer(&store, t, s, scoped, Sight::PROGRAM).unwrap();
        assert!(b.trait_gap(t, s).unwrap().1.contains("ambiguous scoped witnesses"));
        b.with_named_witness(t, s, json, |inner| {
            assert!(inner.impls_of(t, s).is_none());
            assert!(inner.impl_fingerprints(t, s).is_none());
            assert_eq!(inner.trait_candidates(t, s, scoped).as_slice(), &[remote]);
            assert_eq!(inner.answer(&store, t, s, scoped, Sight::PROGRAM), Err(Unfilled::Impl(remote)));
            assert!(inner.scoped_answers.borrow().is_empty());
        }).unwrap();
        assert!(b.trait_candidates(t, s, scoped).is_empty());
    }
}
