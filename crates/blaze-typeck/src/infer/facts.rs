//! blaze-solve's `Facts` over typeck's `Reads`: the solver's questions answered from the
//! body's own read seam, so a body's read list holds every fact its goals read.
//!
//! `Facts` answers from `&self` and may only say `Missing`; reading the world needs
//! `&mut Reads`. So the adapter is a cache the context owns: the solver runs against it, and a
//! question it lacks is pulled (infer/mod.rs `Pull`): between two solver steps
//! [`FactCache::fill`] reads that question through `Reads` (entering the read list, or
//! stopping the body with typeck's own `Need`), converts the answer to the solver's portable
//! form and keeps it, and the step that asked runs again. Nothing here depends on the order
//! questions come in: the cache is a function of the answers read, and a fresh run fills it
//! the same way.
//!
//! Associated types: typeck names one by its trait and name; the solver by a def. The def is
//! [`assoc_def`]`(trait, name)`, a 128-bit hash, used for every alias, every trait's associated
//! type and every impl's binding alike, so they agree without asking for the item's key; the
//! cache maps it back for `Facts::assoc` and for `TypeCtx::view`.

use core::cell::{Cell, OnceCell, RefCell};

use blaze_hash::{FixedState, HashMap, HashSet, Map, MapOpts};
use blaze_own::{Alloc, Vec};
use blaze_solve::facts::{
    AdtDef, AdtFlags, AssocDef, AssocKind, AssocTy, ConstHolds, Facts, Fetch, FnSigDef, ImplAssoc, ImplFlags, ImplHeader,
    ImplPolarity, ImplSet, Missing, OpaqueDef, Portable, Question as SQ, Seal, TraitDef, TraitFlags as STraitFlags,
};
use blaze_solve::prefilter::{self, Columns, Fingerprint};
use blaze_solve::term::{
    AliasKind as SAlias, Def as SDef, Lang, List as SList, Mutbl as SMutbl, Polarity, Pred, Rigid, Shape as SShape,
    Ty as STy, TyKind as K,
};

use super::INITIAL_ARGS;
use crate::table_index;
use crate::error::{CheckError, Limit, Malformed, RegionColumnWhy, Stop};
use crate::hash::{ContentHash, StableHasher};
use crate::ids::{FloatTy, IntTy, ItemKey, LangItem, Mutbl, Name, UintTy};
use crate::impl_tree::ImplTree;
use crate::portable::{PNode, PTy, PTys};
use crate::region_facts::HeadRegionRead;
use crate::regions::{Arity, BinderPath, MOST_REGION_STEPS, Region, region_arity};
use crate::world::{AdtKind, AssocItem, PClause, Question, Reads, Shape, World};

mod item_bounds;

/// The solver's def of `<_ as trait_>::name`.
pub fn assoc_def(trait_: ItemKey, name: Name) -> u128 {
    let mut lo = StableHasher::new("blaze-typeck assoc def lo");
    lo.u128(trait_.0);
    lo.u64(name.0);
    let mut hi = StableHasher::new("blaze-typeck assoc def hi");
    hi.u128(trait_.0);
    hi.u64(name.0);
    u128::from(lo.finish()) | (u128::from(hi.finish()) << 64)
}

#[derive(Clone, Copy, Default)]
struct Span {
    start: u32,
    len: u32,
}

impl Span {
    fn of<T>(v: &[T], start: usize) -> Result<Span, Stop> {
        let full = CheckError::Limit(Limit::Table);
        let end = table_index(v.len())?;
        let start = table_index(start)?;
        let len = end.checked_sub(start).ok_or(full)?;
        Ok(Span { start, len })
    }

    fn get<T>(self, v: &[T]) -> Option<&[T]> {
        let end = self.start.checked_add(self.len)?;
        v.get(crate::u32_to_usize(self.start)..crate::u32_to_usize(end))
    }
}

/// Solver handles are absolute, so both exported slices always begin at zero.
#[derive(Clone, Copy)]
struct Por {
    nodes: u32,
    lists: u32,
}

/// Whether checker key `d` (first 16 bytes of `blaze_id::ItemKey`, big-endian) carries the
/// `INNER` bit (`0x80` on byte 8), marking an item declared inside a body. Body-local entries
/// are never persisted across bodies in a stretch-reused [`FactCache`].
fn is_inner_def(d: u128) -> bool {
    d & (1u128 << 63) != 0
}

fn shape_is_body_local(s: SShape) -> bool {
    typeck_shape_is_body_local(shape(s))
}

fn typeck_shape_is_body_local(shape: Shape) -> bool {
    match shape {
        Shape::Closure => true,
        Shape::Adt(k) | Shape::FnDef(k) | Shape::Opaque(k) | Shape::Foreign(k) => is_inner_def(k.0),
        Shape::Dynamic(Some(k)) => is_inner_def(k.0),
        Shape::Bool | Shape::Char | Shape::Int(_) | Shape::Uint(_) | Shape::Float(_)
        | Shape::Str | Shape::Never | Shape::Tuple(_) | Shape::Record(..) | Shape::Union(_)
        | Shape::Ref(_) | Shape::OutRef | Shape::Ptr(_) | Shape::Array | Shape::Slice
        | Shape::Pat | Shape::FnPtr(_) | Shape::Param | Shape::Dynamic(None)
        | Shape::AnyInt | Shape::AnyFloat => false,
    }
}

/// Maximum cached `(Shape, Name)` inherent-item lookup entries retained per [`FactCache`] (Rule 18).
const MOST_INHERENT_CACHE: usize = 65_536;

struct TraitRow {
    digest: u64,
    generics: u32,
    supers: Span,
    assoc: Span,
    /// The associated types' item bounds, each type's a range of this span
    /// (`AssocTy::bounds_start`/`bounds_len`): the solver's `TraitDef::item_bounds`.
    item_bounds: Span,
    por: Por,
    reads: Span,
    touched_gen: Cell<u32>,
    flags: STraitFlags,
    lang: Option<Lang>,
    reusable: bool,
}

struct ImplRow {
    trait_: SDef,
    digest: u64,
    generics: u32,
    args: SList,
    wheres: Span,
    /// One count per emitted predicate, or u32::MAX when no counts are stored.
    where_bounds_start: u32,
    assoc: Span,
    por: Por,
    reads: Span,
    touched_gen: Cell<u32>,
    polarity: ImplPolarity,
}

struct AdtRow {
    digest: u64,
    flags: AdtFlags,
    generics: u32,
    fields: Span,
    variants: Span,
    sized_tail: Option<STy>,
    wheres: Span,
    por: Por,
    reads: Span,
    touched_gen: Cell<u32>,
    discr: blaze_solve::facts::Discr,
}

struct SigRow {
    digest: u64,
    generics: u32,
    io: SList,
    por: Por,
    reads: Span,
    touched_gen: Cell<u32>,
    /// `FnSigDef`'s flags: `UNSAFE` and `NOT_FN_ABI` from the fn's header.
    flags: u16,
}

struct AssocRow {
    def: AssocDef,
    reads: Span,
    touched_gen: Cell<u32>,
}

/// A tree owns no facts. Its ordinals refer exclusively to the immutable
/// columns on this row and die with them on eviction or round rollback.
/// Solver-only reads never pay to compile the ground-selection index.
#[derive(Default)]
struct BucketIndex<'a> {
    tree: OnceCell<blaze_own::LinearGuard<TreeBox<'a>, fn(TreeBox<'a>)>>,
}

type TreeBox<'a> = blaze_own::cap::Box<ImplTree<'a>>;

impl<'a> BucketIndex<'a> {
    fn filter(&self, goal: &Fingerprint, columns: Columns<'_>, out: &mut Vec<u32, Alloc<'_>>, alloc: Alloc<'a>) -> Result<(), CheckError> {
        out.clear();
        if crate::u32_to_usize(columns.len) <= crate::machine::NAME_HASH_THRESHOLD {
            out.try_reserve(crate::u32_to_usize(columns.len)).map_err(crate::error::table_alloc)?;
            prefilter::filter(goal, columns, out);
            return Ok(());
        }
        let tree = if let Some(tree) = self.tree.get() {
            tree
        } else {
            let tree = ImplTree::compile(columns, alloc)?;
            let owned = with alloc = alloc { blaze_own::cap::Box::try_new(tree) }
                .map_err(|r| crate::error::table_alloc(r.why))?;
            // The tree and its box share this allocator. A noncapturing
            // teardown keeps the lazy index within the ImplsRow size bound.
            let release: fn(TreeBox<'a>) = |tree| {
                let alloc = tree.alloc();
                blaze_own::DropWith::drop_with(tree, alloc);
            };
            let guarded = blaze_own::LinearGuard::new(owned, release);
            self.tree.get_or_init(|| guarded)
        };
        tree.filter(goal, columns, out)
    }
}

struct ImplsRow<'a> {
    span: Span,
    /// Start and row stride of this bucket's fingerprints in `impl_columns`.
    at: u32,
    stride: u32,
    index: BucketIndex<'a>,
    /// Recorder that read or replayed *all* headers, including rejected candidates.
    recorded_by: Cell<u64>,
    digest: u64,
    reads: Span,
    touched_gen: Cell<u32>,
    /// Impl keys alone do not identify their headers across scopes.
    /// Native bytes keep all 128 bits without aligning the optional value to 16.
    scope: Option<[u8; 16]>,
}

/// Validate before transposition. Both the padded SIMD stride and the
/// accumulated byte and ordinal offsets must fit their stored widths.
fn append_columns(
    storage: &mut Vec<u8, Alloc<'_>>,
    scratch: &mut Vec<u8, Alloc<'_>>,
    fingerprints: &[Fingerprint],
    def_start: usize,
) -> Result<(Span, u32, u32), CheckError> {
    let full = CheckError::Limit(Limit::Table);
    let start = table_index(def_start)?;
    let len = table_index(fingerprints.len())?;
    start.checked_add(len).ok_or(full)?;
    let at = table_index(storage.len())?;
    let padded = prefilter::stride_for(len);
    if len != 0 && padded == 0 {
        return Err(full);
    }
    let bytes = padded.checked_mul(table_index(prefilter::WIDTH)?).ok_or(full)?;
    at.checked_add(bytes).ok_or(full)?;
    let stride = prefilter::columns_of(fingerprints, scratch);
    storage.extend_from_slice(scratch);
    Ok((Span { start, len }, at, stride))
}

fn bucket_columns(storage: &[u8], at: u32, stride: u32, count: usize) -> Option<Columns<'_>> {
    let start = crate::u32_to_usize(at);
    let size = prefilter::WIDTH.checked_mul(crate::u32_to_usize(stride))?;
    let bytes = storage.get(start..start.checked_add(size)?)?;
    Some(Columns { bytes, stride, len: u32::try_from(count).ok()? })
}

struct LangRow {
    reads: Span,
    touched_gen: Cell<u32>,
    def: Option<[u8; 16]>,
}

struct AdtAlwaysSizedRow {
    always_sized: bool,
    reads: Span,
    touched_gen: Cell<u32>,
}

struct InherentRow {
    span: Span,
    reads: Span,
    touched_gen: Cell<u32>,
}

/// Key inserted into a persistent [`FactCache`] table during one body round, paired with
/// whether it is sound to retain across bodies on a clean commit.
#[derive(Clone, Copy)]
enum AddedKey {
    Trait(u128),
    Impls(u128, SShape),
    Inherent(Shape, Name),
    Header(u128),
    Adt(u128),
    AdtAlwaysSized(u128),
    Sig(u128),
    Assoc(u128),
    Lang(Lang),
}

#[derive(Clone, Copy, Default)]
struct RoundSnap {
    nodes: usize,
    lists: usize,
    preds: usize,
    where_bounds: usize,
    assoc_tys: usize,
    impl_assoc: usize,
    fields: usize,
    variants: usize,
    impl_defs: usize,
    impl_columns: usize,
    inherent_items: usize,
    cached_reads: usize,
    erased: Option<STy>,
}

#[derive(Clone, Copy)]
struct OpaqueRow {
    bounds: Span,
    hidden: Option<STy>,
    por: Por,
    digest: u64,
}

const _: () = assert!(core::mem::size_of::<Por>() == 8);
const _: () = assert!(core::mem::size_of::<TraitRow>() <= 64);
const _: () = assert!(core::mem::size_of::<ImplRow>() <= 80);
const _: () = assert!(core::mem::size_of::<AdtRow>() <= 72);
const _: () = assert!(core::mem::size_of::<SigRow>() <= 48);
const _: () = assert!(core::mem::size_of::<OpaqueRow>() <= 32);
const _: () = assert!(core::mem::size_of::<LangRow>() <= 32);
// The lazy index is 16 bytes with a pointer niche or 24 with a separate tag.
const _: () = assert!(core::mem::size_of::<ImplsRow<'static>>() <= 88);

/// What the conversions of one cache did: tables, entries converted, entries the answers'
/// roots reach, entries offered (the tables' lengths).
#[derive(Clone, Copy, Default)]
struct Converted {
    tables: u64,
    converted: u64,
    reached: u64,
    offered: u64,
}

/// The binder numbering of one whole column, shared by all its children.
struct RegionScope<'a> {
    path: BinderPath<'a>,
    clause_vars: u32,
    used_clause: bool,
    /// One past the highest early lifetime used by the impl so far.
    params: u32,
}

/// A record's table being converted: the question it answered (named by errors), its number
/// in the call's memo, and its terms.
#[derive(Clone, Copy)]
struct Conv<'t> {
    q: Question,
    tab: usize,
    t: PTys<'t>,
}

/// A body's type met inside an opaque's hidden type, whose term is made from its owner's facts
/// (`FactCache::body_terms`), never converted from the record.
#[derive(Clone, Copy)]
enum BodyTy {
    Closure,
    Coroutine,
}

/// A closure or async block of an opaque's hidden type, by identity: its owner, its ordinal
/// among the owner's, and how many owner arguments its term holds (a closure's term holds them
/// before `[kind, sig, upvars]`; an async block's holds them after `[output, interior]`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct HiddenBody {
    pub owner: ItemKey,
    pub ordinal: u32,
    pub args: u32,
}

/// The solver's facts, read through the body's `Reads` (see the module).
pub struct FactCache<'a> {
    pub(super) idle_buffers: Option<super::scratch::BodyBuffers<'a>>,
    obligations: crate::obligation_cache::ObligationCache<'a>,
    alloc: Alloc<'a>,
    nodes: Vec<K, Alloc<'a>>,
    lists: Vec<STy, Alloc<'a>>,
    preds: Vec<Pred, Alloc<'a>>,
    where_bounds: Vec<u32, Alloc<'a>>,
    assoc_tys: Vec<AssocTy, Alloc<'a>>,
    impl_assoc: Vec<ImplAssoc, Alloc<'a>>,
    fields: Vec<STy, Alloc<'a>>,
    variants: Vec<(u32, u32), Alloc<'a>>,
    impl_defs: Vec<SDef, Alloc<'a>>,
    traits: HashMap<u128, TraitRow, Alloc<'a>>,
    impls: HashMap<(u128, SShape), ImplsRow<'a>, Alloc<'a>>,
    impl_columns: Vec<u8, Alloc<'a>>,
    /// Header-only fingerprint columns for `instance::holding_owning` when a bucket has `> 16`
    /// impls and was not already filled via `fill_one(SQ::Impls)` (reads headers only, never
    /// predicates). Cleared per body round in `clear_ephemeral`.
    header_cols: Map<(ItemKey, Shape), (Span, u32, u32, BucketIndex<'a>), FixedState, Alloc<'a>>,
    header_run: u64,
    header_impl_defs: Vec<ItemKey, Alloc<'a>>,
    header_columns: Vec<u8, Alloc<'a>>,
    /// Scratch survivor indices for `prefilter::filter` (reused across calls).
    survivor_scratch: Vec<u32, Alloc<'a>>,
    /// One bucket's fingerprints and columns while it is filled (reused).
    fp_scratch: Vec<Fingerprint, Alloc<'a>>,
    col_scratch: Vec<u8, Alloc<'a>>,
    /// Impl head terms waiting for nested type conversion to finish appending lists.
    impl_arg_scratch: Vec<STy, Alloc<'a>>,
    headers: HashMap<u128, ImplRow, Alloc<'a>>,
    adts: HashMap<u128, AdtRow, Alloc<'a>>,
    adt_always_sized: HashMap<u128, AdtAlwaysSizedRow, Alloc<'a>>,
    sigs: HashMap<u128, SigRow, Alloc<'a>>,
    assoc: HashMap<u128, AssocRow, Alloc<'a>>,
    opaques: HashMap<u128, OpaqueRow, Alloc<'a>>,
    lang: HashMap<Lang, LangRow, Alloc<'a>>,
    /// Per-stretch bounded cache of `Question::Inherent(shape, name)` lookup results, with exact
    /// `(Question::Inherent(shape, name), digest)` replay on cross-body hits (Rule 21).
    inherent: HashMap<(Shape, Name), InherentRow, Alloc<'a>>,
    inherent_items: Vec<AssocItem, Alloc<'a>>,
    /// Ephemeral scratch buffer used when `inherent` reaches [`MOST_INHERENT_CACHE`].
    inherent_scratch: Vec<AssocItem, Alloc<'a>>,
    /// Compact side-log of `(Question, digest)` reads captured when each reusable entry was
    /// first populated, replayed into later bodies' `ReadList` on cache hits.
    cached_reads: Vec<(Question, u64), Alloc<'a>>,
    /// `cached_reads` spans touched via `Facts::*` hits during the current reused body round.
    body_replayed: RefCell<Vec<Span, Alloc<'a>>>,
    /// Whether this cache is being reused across consecutive bodies in a stretch.
    reuse_mode: bool,
    /// The solver reads cached rows without going through the ground index.
    /// Bind the whole stretch before either path can see the previous round.
    stretch_scope: Option<u128>,
    scope_pending: bool,
    /// Monotonic per-body-round generation; an entry with `touched_gen == body_gen` has
    /// already recorded/replayed its reads in the active round.
    body_gen: u32,
    /// Current body's owner key (whose own `FnSig` is excluded from cross-body persistence
    /// because an unresolved inferred output is answered differently inside its own body).
    reuse_owner: ItemKey,
    /// Persistent arena lengths at the start of the active reused round, for rollback on
    /// holed, gapped, or errored rounds.
    round_snap: RoundSnap,
    /// Keys inserted during the active reused round and whether each is eligible to persist.
    round_added: Vec<(AddedKey, bool), Alloc<'a>>,
    /// Body-local `assoc_def` keys inserted into `self.names` during the active round.
    round_inner_names: Vec<u128, Alloc<'a>>,
    /// `assoc_def(trait, name)` back to its trait and name.
    pub names: HashMap<u128, (ItemKey, Name), Alloc<'a>>,
    /// Each closure and async block an opaque's hidden type holds ([`Self::body_terms`]), by
    /// its solver def (coroutine_id.rs `closure_of_def`, `coroutine_def`): the solver
    /// instantiates their terms itself when it reveals the opaque, so the context names them by
    /// this (infer/mod.rs `adopt`).
    pub(crate) hidden_bodies: HashMap<u128, HiddenBody, Alloc<'a>>,
    /// Questions filled after the solver stopped on them: each is one repeated evaluation.
    pub retries: u64,
    /// Every impl's `where const` conditions, in the order the impls were read:
    /// `(condition, the impl's trait)`, for the reason of an unmet bound.
    conditions: Vec<(u128, u128), Alloc<'a>>,
    /// Immutable field names for records reached from body or impl tables.
    row_schemas: HashMap<u64, core::ops::Range<usize>, Alloc<'a>>,
    row_names: Vec<Name, Alloc<'a>>,
    /// A `where const` condition's value at ground arguments: the arguments (hash-consed terms,
    /// so equal arguments are equal terms) at `span` of `cond_args`, keyed by the condition and
    /// a hash of the terms; a second set of arguments under one key is refused (rule 21).
    holds: HashMap<(u128, u64), (Span, ConstHolds), Alloc<'a>>,
    cond_args: Vec<STy, Alloc<'a>>,
    /// Whether the first impl specializes the second (`Facts::specializes`), as
    /// `InferCtx::fill` decided it.
    specializes: HashMap<(u128, u128), bool, Alloc<'a>>,
    /// What `table` did, for the tally (asks.rs `Tally`): read by `fill`.
    counted: Converted,
    /// The record tables this call has converted from, each to its number in `memo`.
    seen: HashMap<crate::portable::MemoIdentity, usize, Alloc<'a>>,
    /// A record table's node (its table's number, its index) to the solver term converted
    /// from it: each node an answer reaches is converted once per call (the cache lives for
    /// one check), and an answer whose roots were converted costs a lookup per root.
    memo: HashMap<(usize, u32), STy, Alloc<'a>>,
    /// The call's erased region, once a node needed it.
    erased: Option<STy>,
    /// `ty`'s work list: a node and whether its children were pushed.
    work: crate::zir::Guarded<'a, blaze_own::cap::Vec<(u32, bool)>>,
    /// `ty`'s scratch: one node's children.
    kids: crate::zir::Guarded<'a, blaze_own::cap::Vec<u32>>,
    /// A planted bug (`suite::control_first_impl_taken`): an impl bucket keeps only its first impl.
    #[cfg(test)]
    pub(crate) first_impl_only: bool,
    /// A planted bug (`suite::control_where_const_dropped`): an impl's `where const` clauses
    /// are passed over, so the impl holds for every type.
    #[cfg(test)]
    pub(crate) drop_const_clauses: bool,
}

/// The key of a `where const` condition's arguments in the cache: an FNV-1a hash of the terms.
fn args_key(args: &[STy]) -> u64 {
    args.iter().fold(blaze_hash::Fnv1a64::new(), |h, t| h.bytes(&t.0.to_le_bytes())).get()
}

fn digest(domain: &str, v: &impl ContentHash) -> u64 {
    let mut h = StableHasher::new(domain);
    v.hash_into(&mut h);
    h.finish()
}

/// A discriminant type as one number, for the ADT row's digest.
fn discr_code(d: blaze_solve::facts::Discr) -> u32 {
    match d {
        blaze_solve::facts::Discr::Unread => 0,
        blaze_solve::facts::Discr::Int(blaze_solve::term::IntTy::Bits(w)) => 256 + u32::from(w.get()),
        blaze_solve::facts::Discr::Uint(blaze_solve::term::UintTy::Bits(w)) => 512 + u32::from(w.get()),
        blaze_solve::facts::Discr::Int(i) => 1 + i.code(),
        blaze_solve::facts::Discr::Uint(u) => 7 + u.code(),
    }
}

pub(super) fn int(i: IntTy) -> blaze_solve::term::IntTy {
    use blaze_solve::term::IntTy as S;
    match i {
        IntTy::Isize => S::Isize,
        IntTy::I8 => S::I8,
        IntTy::I16 => S::I16,
        IntTy::I32 => S::I32,
        IntTy::I64 => S::I64,
        IntTy::I128 => S::I128,
        IntTy::Bits(w) => S::Bits(w),
    }
}

pub(super) fn uint(u: UintTy) -> blaze_solve::term::UintTy {
    use blaze_solve::term::UintTy as S;
    match u {
        UintTy::Usize => S::Usize,
        UintTy::U8 => S::U8,
        UintTy::U16 => S::U16,
        UintTy::U32 => S::U32,
        UintTy::U64 => S::U64,
        UintTy::U128 => S::U128,
        UintTy::Bits(w) => S::Bits(w),
    }
}

pub(super) fn float(f: FloatTy) -> blaze_solve::term::FloatTy {
    use blaze_solve::term::FloatTy as S;
    match f {
        FloatTy::F16 => S::F16,
        FloatTy::F32 => S::F32,
        FloatTy::F64 => S::F64,
        FloatTy::F128 => S::F128,
    }
}

/// Fingerprinting and conversion must agree on the type of a scalar const.
fn portable_val_ty(node: PNode) -> Option<blaze_solve::term::ValTy> {
    use blaze_solve::term::ValTy;
    match node {
        PNode::Bool => Some(ValTy::Bool),
        PNode::Char => Some(ValTy::Char),
        PNode::Int(i) => Some(ValTy::Int(int(i))),
        PNode::Uint(u) => Some(ValTy::Uint(uint(u))),
        PNode::Adt(k, l) => (l.len == 0).then_some(ValTy::Enum(SDef(k.0))),
        PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
        | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
        | PNode::Slice(_) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
        | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. }
        | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
        | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => None,
    }
}

/// Computes the impl-side head hash (`None` for wildcard) directly from a [`PNode`] in `types`,
/// matching `blaze_solve::prefilter::impl_head_hash` bit-for-bit.
fn portable_head_hash(types: PTys<'_>, n: PNode) -> Option<u64> {
    let k = match n {
        PNode::Bool => K::Bool,
        PNode::Char => K::Char,
        PNode::Int(i) => K::Int(int(i)),
        PNode::Uint(u) => K::Uint(uint(u)),
        PNode::Float(f) => K::Float(float(f)),
        PNode::Str => K::Str,
        PNode::Never => K::Never,
        PNode::Tuple(l) => K::Tuple(SList { start: 0, len: l.len }),
        PNode::Record(schema, l) => K::Record(schema.0, 0, SList { start: 0, len: l.len }),
        PNode::Union(l) => K::Union(SList { start: 0, len: l.len }),
        PNode::Ref(m, _) => K::Ref(STy::NONE, STy::NONE, mutbl(m)),
        PNode::OutRef(_) => K::OutRef(STy::NONE, STy::NONE),
        PNode::Ptr(m, _) => K::RawPtr(STy::NONE, mutbl(m)),
        PNode::Array(..) => K::Array(STy::NONE, STy::NONE),
        PNode::Slice(_) => K::Slice(STy::NONE),
        PNode::Pat(_, l) => K::Pat(STy::NONE, SList { start: 0, len: l.len }),
        PNode::Adt(k, l) => K::Adt(SDef(k.0), SList { start: 0, len: l.len }),
        PNode::FnDef(k, l) => K::FnDef(SDef(k.0), SList { start: 0, len: l.len }),
        PNode::FnPtr(l, h) => K::FnPtr(SList { start: 0, len: l.len }, h),
        PNode::Foreign(k) => K::Foreign(SDef(k.0)),
        PNode::Dynamic(l) => K::Dynamic(SList { start: 0, len: l.len }, STy::NONE),
        PNode::ConstValue { ty: vt, bits } => {
            let val_ty = portable_val_ty(*types.get(vt)?)?;
            K::ConstValue(val_ty, bits)
        }
        // Impl parameters, aliases, opaques, errors, existential predicates, and body types are
        // wildcards on the impl side.
        PNode::Param(_)
        | PNode::ConstParam(_)
        | PNode::Alias { .. }
        | PNode::Opaque(..)
        | PNode::Infer
        | PNode::Error
        | PNode::ExTrait(..)
        | PNode::ExProj { .. }
        | PNode::ExAuto(_)
        | PNode::Closure { .. }
        | PNode::Future(..)
        | PNode::Coroutine { .. } => return None,
    };
    prefilter::impl_head_hash(k)
}

/// Computes a single impl-side SIMD fingerprint byte (`0` for wildcard) directly from a
/// [`PNode`] in `types`, matching `blaze_solve::prefilter::fingerprint_impl` bit-for-bit.
fn portable_head_byte(types: PTys<'_>, n: PNode) -> u8 {
    prefilter::byte(portable_head_hash(types, n))
}

/// Computes the iterative deep ground-type hash directly from `types`, matching
/// `blaze_solve::prefilter::fingerprint_impl` bit-for-bit with zero recursion and zero allocation.
fn portable_deep_hash(types: PTys<'_>, root: PTy) -> Option<u64> {
    let mut stack = [(root, 0u32); prefilter::DEEP_STACK_CAP];
    let mut sp = 1usize;
    let mut acc = prefilter::DEEP_SEED;
    let mut nodes = 0u32;
    while sp > 0 {
        sp -= 1;
        let &(p, depth) = stack.get(sp)?;
        if nodes >= prefilter::MAX_DEEP_NODES || depth > prefilter::MAX_DEEP_DEPTH {
            return None;
        }
        nodes += 1;
        let node = *types.get(p)?;
        let h0 = portable_head_hash(types, node)?;
        acc = prefilter::mix_deep(acc, h0);
        let next_depth = depth + 1;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_)
            | PNode::ConstValue { .. } => {}
            PNode::Ref(_, pointee) | PNode::OutRef(pointee) | PNode::Ptr(_, pointee) | PNode::Slice(pointee) => {
                if sp >= prefilter::DEEP_STACK_CAP {
                    return None;
                }
                *stack.get_mut(sp)? = (pointee, next_depth);
                sp += 1;
            }
            PNode::Array(elem, len) => {
                if sp + 2 > prefilter::DEEP_STACK_CAP {
                    return None;
                }
                *stack.get_mut(sp)? = (len, next_depth);
                *stack.get_mut(sp + 1)? = (elem, next_depth);
                sp += 2;
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) | PNode::FnDef(_, l) => {
                acc = prefilter::mix_deep(acc, u64::from(l.len));
                let len = crate::u32_to_usize(l.len);
                if len > prefilter::DEEP_STACK_CAP - sp {
                    return None;
                }
                let Ok(children) = types.list(l) else { return None };
                for &child in children.iter().rev() {
                    *stack.get_mut(sp)? = (child, next_depth);
                    sp += 1;
                }
            }
            PNode::Pat(base, ranges) => {
                acc = prefilter::mix_deep(acc, u64::from(ranges.len));
                let len = crate::u32_to_usize(ranges.len);
                if len >= prefilter::DEEP_STACK_CAP - sp {
                    return None;
                }
                *stack.get_mut(sp)? = (base, next_depth);
                sp += 1;
                let Ok(children) = types.list(ranges) else { return None };
                for &child in children.iter().rev() {
                    *stack.get_mut(sp)? = (child, next_depth);
                    sp += 1;
                }
            }
            PNode::FnPtr(..) | PNode::Dynamic(_) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
            | PNode::ConstParam(_) | PNode::Infer | PNode::Error | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(_) => return None,
        }
    }
    Some(acc)
}

/// The first 3 children of `n` in `blaze_solve::term::children` order, for impl fingerprinting.
fn portable_first_children(types: PTys<'_>, n: PNode) -> [Option<PTy>; 3] {
    let list_first3 = |l: crate::ids::List| -> [Option<PTy>; 3] {
        let mut out = [None; 3];
        if let Ok(children) = types.list(l) {
            for (slot, &child) in out.iter_mut().zip(children) {
                *slot = Some(child);
            }
        }
        out
    };
    match n {
        PNode::Tuple(l)
        | PNode::Record(_, l)
        | PNode::Union(l)
        | PNode::Adt(_, l)
        | PNode::FnDef(_, l)
        | PNode::FnPtr(l, _)
        | PNode::Dynamic(l) => list_first3(l),
        // `TyKind::Ref(region, pointee, _)` has `Children::Two(region, pointee)`: child 0 is a
        // region (wildcard byte 0) and child 1 is the pointee.
        PNode::Ref(_, pointee) | PNode::OutRef(pointee) => [None, Some(pointee), None],
        PNode::Ptr(_, pointee) | PNode::Slice(pointee) => [Some(pointee), None, None],
        PNode::Array(elem, len) => [Some(elem), Some(len), None],
        // `TyKind::Pat(base, ranges)` has `Children::ListThen(ranges, base)`.
        PNode::Pat(base, ranges) => {
            let mut out = list_first3(ranges);
            if let Some(slot) = out.get_mut(crate::u32_to_usize(ranges.len)) {
                *slot = Some(base);
            }
            out
        }
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
        | PNode::Str | PNode::Never | PNode::Foreign(_) | PNode::ConstValue { .. }
        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
        | PNode::Alias { .. } | PNode::Opaque(..) | PNode::ConstParam(_) | PNode::Infer | PNode::Error
        | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => [None; 3],
    }
}

/// Computes the `prefilter::WIDTH`-byte SIMD impl fingerprint (`blaze_solve::prefilter::Fingerprint`) directly
/// from a portable [`PTys`] table, `self_ty`, and `trait_args` (arguments after `Self`) with
/// zero allocations and without converting the impl header into solver `Portable` tables.
pub fn fingerprint_portable_impl(types: PTys<'_>, self_ty: PTy, trait_args: crate::ids::List) -> Fingerprint {
    let mut fp = [0u8; prefilter::WIDTH];
    let mut fill_arg = |arg_idx: usize, p: PTy| {
        let Some(&node) = types.get(p) else { return };
        let b = portable_head_byte(types, node);
        let base = arg_idx * 4;
        let Some((head, children)) = fp.get_mut(base..base + 4).and_then(|chunk| chunk.split_first_mut()) else { return };
        *head = b;
        if b == 0 {
            return;
        }
        for (slot, kid) in children.iter_mut().zip(portable_first_children(types, node)) {
            if let Some(&cn) = kid.and_then(|c| types.get(c)) {
                *slot = portable_head_byte(types, cn);
            }
        }
    };
    fill_arg(0, self_ty);
    if let Ok(args) = types.list(trait_args) {
        for (idx, &p) in args.iter().take(3).enumerate() {
            fill_arg(1 + idx, p);
        }
    }
    prefilter::write_deep_bytes(&mut fp, portable_deep_hash(types, self_ty));
    fp
}

fn mutbl(m: Mutbl) -> SMutbl {
    match m {
        Mutbl::Not => SMutbl::Not,
        Mutbl::Mut => SMutbl::Mut,
    }
}

/// typeck's shape of the solver's (the world's buckets are typeck's).
pub fn shape(s: SShape) -> Shape {
    use blaze_solve::term::{FloatTy as SF, IntTy as SI, UintTy as SU};
    let m = |m: SMutbl| match m {
        SMutbl::Not => Mutbl::Not,
        SMutbl::Mut => Mutbl::Mut,
    };
    match s {
        SShape::Bool => Shape::Bool,
        SShape::Char => Shape::Char,
        SShape::Int(i) => Shape::Int(match i {
            SI::Isize => IntTy::Isize,
            SI::I8 => IntTy::I8,
            SI::I16 => IntTy::I16,
            SI::I32 => IntTy::I32,
            SI::I64 => IntTy::I64,
            SI::I128 => IntTy::I128,
            SI::Bits(w) => IntTy::Bits(w),
        }),
        SShape::Uint(u) => Shape::Uint(match u {
            SU::Usize => UintTy::Usize,
            SU::U8 => UintTy::U8,
            SU::U16 => UintTy::U16,
            SU::U32 => UintTy::U32,
            SU::U64 => UintTy::U64,
            SU::U128 => UintTy::U128,
            SU::Bits(w) => UintTy::Bits(w),
        }),
        SShape::Float(f) => Shape::Float(match f {
            SF::F16 => FloatTy::F16,
            SF::F32 => FloatTy::F32,
            SF::F64 => FloatTy::F64,
            SF::F128 => FloatTy::F128,
        }),
        SShape::Str => Shape::Str,
        SShape::Never => Shape::Never,
        SShape::Tuple(n) => Shape::Tuple(n),
        SShape::Record(s, n) => Shape::Record(s, n),
        SShape::Union(n) => Shape::Union(n),
        SShape::Ref(x) => Shape::Ref(m(x)),
        SShape::OutRef => Shape::OutRef,
        SShape::Ptr(x) => Shape::Ptr(m(x)),
        SShape::Array => Shape::Array,
        SShape::Slice => Shape::Slice,
        SShape::Pat => Shape::Pat,
        SShape::Adt(d) => Shape::Adt(ItemKey(d.0)),
        SShape::Foreign(d) => Shape::Foreign(ItemKey(d.0)),
        SShape::FnDef(d) => Shape::FnDef(ItemKey(d.0)),
        SShape::FnPtr(n) => Shape::FnPtr(n),
        SShape::Closure(_) | SShape::Coroutine(_) => Shape::Closure,
        SShape::Dynamic(d) => Shape::Dynamic(if d.0 == 0 { None } else { Some(ItemKey(d.0)) }),
        SShape::AnyInt => Shape::AnyInt,
        SShape::AnyFloat => Shape::AnyFloat,
        SShape::Blanket => Shape::Param,
    }
}

/// Inverse of [`shape`] for shapes that have a single `SShape` bucket in `FactCache::impls`.
fn sshape(s: Shape) -> Option<SShape> {
    use blaze_solve::term::{FloatTy as SF, IntTy as SI, UintTy as SU};
    let m = |m: Mutbl| match m {
        Mutbl::Not => SMutbl::Not,
        Mutbl::Mut => SMutbl::Mut,
    };
    Some(match s {
        Shape::Bool => SShape::Bool,
        Shape::Char => SShape::Char,
        Shape::Int(i) => SShape::Int(match i {
            IntTy::Isize => SI::Isize,
            IntTy::I8 => SI::I8,
            IntTy::I16 => SI::I16,
            IntTy::I32 => SI::I32,
            IntTy::I64 => SI::I64,
            IntTy::I128 => SI::I128,
            IntTy::Bits(w) => SI::Bits(w),
        }),
        Shape::Uint(u) => SShape::Uint(match u {
            UintTy::Usize => SU::Usize,
            UintTy::U8 => SU::U8,
            UintTy::U16 => SU::U16,
            UintTy::U32 => SU::U32,
            UintTy::U64 => SU::U64,
            UintTy::U128 => SU::U128,
            UintTy::Bits(w) => SU::Bits(w),
        }),
        Shape::Float(f) => SShape::Float(match f {
            FloatTy::F16 => SF::F16,
            FloatTy::F32 => SF::F32,
            FloatTy::F64 => SF::F64,
            FloatTy::F128 => SF::F128,
        }),
        Shape::Str => SShape::Str,
        Shape::Never => SShape::Never,
        Shape::Tuple(n) => SShape::Tuple(n),
        Shape::Record(s, n) => SShape::Record(s, n),
        Shape::Union(n) => SShape::Union(n),
        Shape::Ref(x) => SShape::Ref(m(x)),
        Shape::OutRef => SShape::OutRef,
        Shape::Ptr(x) => SShape::Ptr(m(x)),
        Shape::Array => SShape::Array,
        Shape::Slice => SShape::Slice,
        Shape::Pat => SShape::Pat,
        Shape::Adt(k) => SShape::Adt(SDef(k.0)),
        Shape::Foreign(k) => SShape::Foreign(SDef(k.0)),
        Shape::FnDef(k) => SShape::FnDef(SDef(k.0)),
        Shape::FnPtr(n) => SShape::FnPtr(n),
        Shape::Dynamic(d) => SShape::Dynamic(SDef(d.map_or(0, |k| k.0))),
        Shape::AnyInt => SShape::AnyInt,
        Shape::AnyFloat => SShape::AnyFloat,
        Shape::Param => SShape::Blanket,
        Shape::Closure | Shape::Opaque(_) => return None,
    })
}

/// typeck's lang item of the solver's.
pub fn lang_item(l: Lang) -> LangItem {
    lang_row(l).0
}

// The persisted trait digest uses the original solver ordinals, even across enum reordering.
fn lang_row(l: Lang) -> (LangItem, u32) {
    match l {
        Lang::Sized => (LangItem::Sized, 0),
        Lang::MetaSized => (LangItem::MetaSized, 1),
        Lang::PointeeSized => (LangItem::PointeeSized, 2),
        Lang::Copy => (LangItem::Copy, 3),
        Lang::Clone => (LangItem::Clone, 4),
        Lang::Send => (LangItem::Send, 5),
        Lang::Sync => (LangItem::Sync, 6),
        Lang::Unpin => (LangItem::Unpin, 7),
        Lang::Fn => (LangItem::Fn, 8),
        Lang::FnMut => (LangItem::FnMut, 9),
        Lang::FnOnce => (LangItem::FnOnce, 10),
        Lang::FnOnceOutput => (LangItem::FnOnceOutput, 11),
        Lang::FnPtrTrait => (LangItem::FnPtrTrait, 12),
        Lang::Tuple => (LangItem::Tuple, 13),
        Lang::Pointee => (LangItem::Pointee, 14),
        Lang::Metadata => (LangItem::Metadata, 15),
        Lang::DynMetadata => (LangItem::DynMetadata, 16),
        Lang::DiscriminantKind => (LangItem::DiscriminantKind, 17),
        Lang::Discriminant => (LangItem::Discriminant, 18),
        Lang::Destruct => (LangItem::Destruct, 19),
        Lang::Drop => (LangItem::Drop, 20),
        Lang::Unsize => (LangItem::Unsize, 21),
        Lang::CoerceUnsized => (LangItem::CoerceUnsized, 22),
        Lang::DispatchFromDyn => (LangItem::DispatchFromDyn, 23),
        Lang::PhantomData => (LangItem::PhantomData, 24),
        Lang::OwnedBox => (LangItem::OwnedBox, 25),
        Lang::ManuallyDrop => (LangItem::ManuallyDrop, 26),
        Lang::Future => (LangItem::Future, 27),
        Lang::FutureOutput => (LangItem::FutureOutput, 28),
        Lang::AsyncFn => (LangItem::AsyncFn, 29),
        Lang::AsyncFnMut => (LangItem::AsyncFnMut, 30),
        Lang::AsyncFnOnce => (LangItem::AsyncFnOnce, 31),
        Lang::AsyncFnOnceOutput => (LangItem::AsyncFnOnceOutput, 32),
        Lang::CallOnceFuture => (LangItem::CallOnceFuture, 33),
        Lang::CallRefFuture => (LangItem::CallRefFuture, 34),
        Lang::From => (LangItem::From, 35),
        Lang::Enum => (LangItem::Enum, 36),
        Lang::UnitEnum => (LangItem::UnitEnum, 37),
        Lang::TryAsDyn => (LangItem::TryAsDyn, 38),
        Lang::PartialEq => (LangItem::PartialEq, 39),
        Lang::Eq => (LangItem::Eq, 40),
        Lang::Hash => (LangItem::Hash, 41),
        Lang::Debug => (LangItem::FmtDebug, 42),
    }
}

/// The solver's lang item of typeck's, for the ones the solver knows.
fn solver_lang(l: LangItem) -> Option<Lang> {
    const ALL: [Lang; 43] = [
        Lang::Sized,
        Lang::MetaSized,
        Lang::PointeeSized,
        Lang::Copy,
        Lang::Clone,
        Lang::Send,
        Lang::Sync,
        Lang::Unpin,
        Lang::Fn,
        Lang::FnMut,
        Lang::FnOnce,
        Lang::FnOnceOutput,
        Lang::FnPtrTrait,
        Lang::Tuple,
        Lang::Pointee,
        Lang::Metadata,
        Lang::DynMetadata,
        Lang::DiscriminantKind,
        Lang::Discriminant,
        Lang::Destruct,
        Lang::Drop,
        Lang::Unsize,
        Lang::CoerceUnsized,
        Lang::DispatchFromDyn,
        Lang::PhantomData,
        Lang::OwnedBox,
        Lang::ManuallyDrop,
        Lang::Future,
        Lang::FutureOutput,
        Lang::AsyncFn,
        Lang::AsyncFnMut,
        Lang::AsyncFnOnce,
        Lang::AsyncFnOnceOutput,
        Lang::CallOnceFuture,
        Lang::CallRefFuture,
        Lang::From,
        Lang::Enum,
        Lang::UnitEnum,
        Lang::TryAsDyn,
        Lang::PartialEq,
        Lang::Eq,
        Lang::Hash,
        Lang::Debug,
    ];
    ALL.into_iter().find(|&s| lang_item(s) == l)
}

impl<'a> FactCache<'a> {
    /// A structural solve starting here must pull every trait, lang and
    /// bucket through the active recorder. No warm header may be hidden.
    pub(super) fn cold_structural_facts(&self) -> bool {
        !self.reuse_mode && self.traits.is_empty() && self.impls.is_empty() && self.headers.is_empty() && self.lang.is_empty()
    }

    /// Only closed selection witnesses survive a round. They contain no
    /// spans into rollback storage and recheck the whole scope on every use.
    pub(crate) fn stretch_obligations(&mut self) -> Option<&mut crate::obligation_cache::ObligationCache<'a>> {
        self.reuse_mode.then_some(&mut self.obligations)
    }

    pub fn new_in(alloc: Alloc<'a>) -> FactCache<'a> {
        FactCache {
            idle_buffers: None,
            obligations: crate::obligation_cache::ObligationCache::new_in(alloc),
            alloc,
            nodes: Vec::new_in(alloc),
            lists: Vec::new_in(alloc),
            preds: Vec::new_in(alloc),
            where_bounds: Vec::new_in(alloc),
            assoc_tys: Vec::new_in(alloc),
            impl_assoc: Vec::new_in(alloc),
            fields: Vec::new_in(alloc),
            variants: Vec::new_in(alloc),
            impl_defs: Vec::new_in(alloc),
            traits: HashMap::new_in(alloc),
            impls: HashMap::new_in(alloc),
            impl_columns: Vec::new_in(alloc),
            header_cols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            header_run: 0,
            header_impl_defs: Vec::new_in(alloc),
            header_columns: Vec::new_in(alloc),
            survivor_scratch: Vec::new_in(alloc),
            fp_scratch: Vec::new_in(alloc),
            col_scratch: Vec::new_in(alloc),
            impl_arg_scratch: Vec::new_in(alloc),
            headers: HashMap::new_in(alloc),
            adts: HashMap::new_in(alloc),
            adt_always_sized: HashMap::new_in(alloc),
            sigs: HashMap::new_in(alloc),
            assoc: HashMap::new_in(alloc),
            opaques: HashMap::new_in(alloc),
            lang: HashMap::new_in(alloc),
            inherent: HashMap::new_in(alloc),
            inherent_items: Vec::new_in(alloc),
            inherent_scratch: Vec::new_in(alloc),
            cached_reads: Vec::new_in(alloc),
            body_replayed: RefCell::new(Vec::new_in(alloc)),
            reuse_mode: false,
            stretch_scope: None,
            scope_pending: false,
            body_gen: 0,
            reuse_owner: ItemKey(0),
            round_snap: RoundSnap::default(),
            round_added: Vec::new_in(alloc),
            round_inner_names: Vec::new_in(alloc),
            names: HashMap::new_in(alloc),
            hidden_bodies: HashMap::new_in(alloc),
            retries: 0,
            conditions: Vec::new_in(alloc),
            row_schemas: HashMap::new_in(alloc),
            row_names: Vec::new_in(alloc),
            holds: HashMap::new_in(alloc),
            cond_args: Vec::new_in(alloc),
            specializes: HashMap::new_in(alloc),
            counted: Converted::default(),
            seen: HashMap::new_in(alloc),
            memo: HashMap::new_in(alloc),
            erased: None,
            work: crate::zir::Guarded::new(blaze_own::cap::Vec::new(), alloc),
            kids: crate::zir::Guarded::new(blaze_own::cap::Vec::new(), alloc),
            #[cfg(test)]
            first_impl_only: false,
            #[cfg(test)]
            drop_const_clauses: false,
        }
    }

    fn oversized(&mut self) -> bool {
        // Bound retained table sizes as well as the large contiguous arenas.
        // A wide bucket's boxed index is dropped when its row is removed.
        const MAX_ROWS: usize = 1 << 17;
        const MAX_BYTES: usize = 8 << 20;
        self.impl_columns.capacity() > MAX_BYTES || self.header_columns.capacity() > MAX_BYTES
            || self.col_scratch.capacity() > MAX_BYTES
            || [
                self.nodes.capacity(), self.lists.capacity(), self.preds.capacity(), self.where_bounds.capacity(),
                self.assoc_tys.capacity(), self.impl_assoc.capacity(), self.fields.capacity(), self.variants.capacity(),
                self.impl_defs.capacity(), self.traits.capacity(), self.impls.capacity(), self.header_cols.capacity(),
                self.header_impl_defs.capacity(), self.survivor_scratch.capacity(), self.fp_scratch.capacity(),
                self.impl_arg_scratch.capacity(), self.headers.capacity(), self.adts.capacity(),
                self.adt_always_sized.capacity(), self.sigs.capacity(), self.assoc.capacity(), self.opaques.capacity(),
                self.lang.capacity(), self.inherent.capacity(), self.inherent_items.capacity(), self.inherent_scratch.capacity(),
                self.cached_reads.capacity(), self.body_replayed.get_mut().capacity(), self.round_added.capacity(),
                self.round_inner_names.capacity(), self.names.capacity(), self.hidden_bodies.capacity(),
                self.row_schemas.capacity(), self.row_names.capacity(),
                self.conditions.capacity(), self.holds.capacity(), self.cond_args.capacity(), self.specializes.capacity(),
                self.seen.capacity(), self.memo.capacity(), self.work.capacity(), self.kids.capacity(),
            ].into_iter().any(|capacity| capacity > MAX_ROWS)
    }

    /// Discard all facts, including committed stretch entries.
    pub(super) fn clear_for_next_body(&mut self) {
        if self.oversized() {
            *self = Self::new_in(self.alloc);
            return;
        }
        self.idle_buffers = None;
        self.clear_ephemeral();
        self.obligations.clear_for_next_body();
        self.clear_persistent();
        self.reuse_mode = false;
        self.stretch_scope = None;
        self.scope_pending = false;
        self.body_gen = 0;
        self.reuse_owner = ItemKey(0);
        self.names.clear();
        self.row_schemas.clear();
        self.row_names.clear();
        #[cfg(test)]
        {
            self.first_impl_only = false;
            self.drop_const_clauses = false;
        }
    }

    fn clear_persistent(&mut self) {
        self.nodes.clear();
        self.lists.clear();
        self.preds.clear();
        self.where_bounds.clear();
        self.assoc_tys.clear();
        self.impl_assoc.clear();
        self.fields.clear();
        self.variants.clear();
        self.impl_defs.clear();
        self.traits.clear();
        self.impls.clear();
        self.impl_columns.clear();
        self.survivor_scratch.clear();
        self.fp_scratch.clear();
        self.col_scratch.clear();
        self.impl_arg_scratch.clear();
        self.headers.clear();
        self.adts.clear();
        self.adt_always_sized.clear();
        self.sigs.clear();
        self.assoc.clear();
        self.lang.clear();
        self.inherent.clear();
        self.inherent_items.clear();
        self.cached_reads.clear();
        self.round_snap = RoundSnap::default();
        self.erased = None;
        self.work.value_mut().clear();
        self.kids.value_mut().clear();
    }

    /// A round has one world. Delay validation until its first read because
    /// the public round constructor only has the owner. Alias names and record
    /// schemas may already have been interned by the body. Both are independent
    /// of the world and bounded at the end of each round by `oversized`.
    pub(super) fn bind_scope<W: World>(&mut self, reads: &Reads<'_, '_, W>) {
        if self.scope_pending {
            let scope = reads.impl_scope_fingerprint();
            if self.stretch_scope != scope {
                self.clear_persistent();
            }
            self.stretch_scope = scope;
            self.scope_pending = false;
        }
    }

    /// Begins a single-threaded stretch-reused body round for `owner`: clears all per-body
    /// ephemeral state (`opaques`, `hidden_bodies`, `holds`, `specializes`, `conditions`,
    /// `seen`, `memo`, replay log), snapshots persistent arenas for rollback on holed/gapped/
    /// errored rounds, and advances `body_gen` so cached entries touched during this round
    /// replay their exact `(Question, digest)` side-logs into `ReadList`.
    pub fn begin_body_reuse(&mut self, owner: ItemKey) {
        self.clear_ephemeral();
        if !self.reuse_mode {
            // One-shot entries have no replay log.
            self.clear_persistent();
        }
        self.reuse_mode = true;
        self.scope_pending = true;
        self.reuse_owner = owner;
        if self.body_gen == u32::MAX {
            for r in self.traits.values() {
                r.touched_gen.set(0);
            }
            for r in self.impls.values() {
                r.touched_gen.set(0);
            }
            for r in self.headers.values() {
                r.touched_gen.set(0);
            }
            for r in self.adts.values() {
                r.touched_gen.set(0);
            }
            for r in self.adt_always_sized.values() {
                r.touched_gen.set(0);
            }
            for r in self.sigs.values() {
                r.touched_gen.set(0);
            }
            for r in self.assoc.values() {
                r.touched_gen.set(0);
            }
            for r in self.lang.values() {
                r.touched_gen.set(0);
            }
            for r in self.inherent.values() {
                r.touched_gen.set(0);
            }
            self.body_gen = 1;
        } else {
            self.body_gen += 1;
        }
        self.round_snap = RoundSnap {
            nodes: self.nodes.len(),
            lists: self.lists.len(),
            preds: self.preds.len(),
            where_bounds: self.where_bounds.len(),
            assoc_tys: self.assoc_tys.len(),
            impl_assoc: self.impl_assoc.len(),
            fields: self.fields.len(),
            variants: self.variants.len(),
            impl_defs: self.impl_defs.len(),
            impl_columns: self.impl_columns.len(),
            inherent_items: self.inherent_items.len(),
            cached_reads: self.cached_reads.len(),
            erased: self.erased,
        };
    }

    /// Finishes the active stretch-reused body round:
    /// - When `commit` is `true` and the world provides an immutable scope, retains eligible entries and
    ///   evicts non-reusable entries (body-local `INNER`, `owner`'s own `FnSig`, `where const`
    ///   impls, `dyn_compat::Gap` traits, or any holed entry).
    /// - When `commit` is `false` (holed round, gapped round, error, or unwind), rolls back
    ///   every entry and persistent arena append made during this round.
    /// Always clears all per-body ephemeral state (`opaques`, `holds`, `specializes`, etc.).
    pub fn end_body_reuse(&mut self, commit: bool) {
        if self.oversized() {
            // No active solver or borrowed column remains at this boundary.
            // Evict all related spans together, keeping only empty body buffers.
            let buffers = self.idle_buffers.take();
            *self = Self::new_in(self.alloc);
            self.idle_buffers = buffers;
            return;
        }
        // Unversioned worlds can still reuse empty buffers, never answers.
        if !commit || self.stretch_scope.is_none() {
            let n = self.round_added.len();
            for i in 0..n {
                if let Some(&(key, _)) = self.round_added.get(i) {
                    self.remove_added(key);
                }
            }
            self.nodes.truncate(self.round_snap.nodes);
            self.lists.truncate(self.round_snap.lists);
            self.preds.truncate(self.round_snap.preds);
            self.where_bounds.truncate(self.round_snap.where_bounds);
            self.assoc_tys.truncate(self.round_snap.assoc_tys);
            self.impl_assoc.truncate(self.round_snap.impl_assoc);
            self.fields.truncate(self.round_snap.fields);
            self.variants.truncate(self.round_snap.variants);
            self.impl_defs.truncate(self.round_snap.impl_defs);
            self.impl_columns.truncate(self.round_snap.impl_columns);
            self.inherent_items.truncate(self.round_snap.inherent_items);
            self.cached_reads.truncate(self.round_snap.cached_reads);
            self.erased = self.round_snap.erased;
        } else {
            let n = self.round_added.len();
            for i in 0..n {
                if let Some(&(key, false)) = self.round_added.get(i) {
                    self.remove_added(key);
                }
            }
        }
        self.clear_ephemeral();
    }

    fn remove_added(&mut self, key: AddedKey) {
        match key {
            AddedKey::Trait(k) => {
                self.traits.remove(&k);
            }
            AddedKey::Impls(d, s) => {
                self.impls.remove(&(d, s));
            }
            AddedKey::Inherent(s, n) => {
                self.inherent.remove(&(s, n));
            }
            AddedKey::Header(k) => {
                self.headers.remove(&k);
            }
            AddedKey::Adt(k) => {
                self.adts.remove(&k);
            }
            AddedKey::AdtAlwaysSized(k) => {
                self.adt_always_sized.remove(&k);
            }
            AddedKey::Sig(k) => {
                self.sigs.remove(&k);
            }
            AddedKey::Assoc(d) => {
                self.assoc.remove(&d);
            }
            AddedKey::Lang(l) => {
                self.lang.remove(&l);
            }
        }
    }

    fn clear_ephemeral(&mut self) {
        self.opaques.clear();
        self.hidden_bodies.clear();
        self.holds.clear();
        self.cond_args.clear();
        self.specializes.clear();
        self.conditions.clear();
        self.seen.clear();
        self.memo.clear();
        self.body_replayed.get_mut().clear();
        self.round_added.clear();
        for &d in self.round_inner_names.iter() {
            self.names.remove(&d);
        }
        self.round_inner_names.clear();
        self.clear_header_columns();
        self.inherent_scratch.clear();
        self.retries = 0;
        self.counted = Converted::default();
    }

    fn clear_header_columns(&mut self) {
        self.header_run = 0;
        self.header_cols.clear();
        self.header_impl_defs.clear();
        self.header_columns.clear();
    }

    /// Whether any cached entry from an earlier body was hit during the active round.
    pub fn has_replayed_reads(&self) -> bool {
        !self.body_replayed.borrow().is_empty()
    }

    /// Visits every `(Question, digest)` read replayed from stretch-cached entries touched
    /// during the active round.
    pub fn for_each_replayed_read(&self, mut f: impl FnMut(Question, u64)) {
        // The callback can touch another row. Release the RefCell borrow
        // before calling it and visit just the snapshot present on entry.
        let count = self.body_replayed.borrow().len();
        for i in 0..count {
            let Some(span) = self.body_replayed.borrow().get(i).copied() else { break };
            for &(q, d) in self.cached_reads.iter().skip(crate::u32_to_usize(span.start)).take(crate::u32_to_usize(span.len)) {
                f(q, d);
            }
        }
    }

    /// Marks `touched_gen` for the active reused round and appends `reads` to the replay log
    /// if this entry came from an earlier body and has not yet been touched in this round.
    #[inline]
    fn touch_row(&self, touched_gen: &Cell<u32>, reads: Span) {
        if self.reuse_mode && touched_gen.get() != self.body_gen {
            touched_gen.set(self.body_gen);
            if reads.len > 0 {
                self.body_replayed.borrow_mut().push(reads);
            }
        }
    }

    pub(crate) fn remember_schema(&mut self, schema: crate::ids::RecordSchema, names: &[Name]) {
        if !self.row_schemas.contains_key(&schema.0) {
            let start = self.row_names.len();
            self.row_names.extend_from_slice(names);
            self.row_schemas.insert(schema.0, start..self.row_names.len());
        }
    }

    pub(super) fn schema_names(&self, schema: crate::ids::RecordSchema) -> Option<&[Name]> {
        let span = self.row_schemas.get(&schema.0)?;
        self.row_names.get(span.start..span.end)
    }

    fn record_name(&mut self, d: u128, trait_: ItemKey, name: Name) {
        let inserted = self.names.insert(d, (trait_, name)).is_none();
        if inserted && self.reuse_mode && is_inner_def(trait_.0) {
            self.round_inner_names.push(d);
        }
    }

    fn push_read<W: World>(&mut self, reads: &Reads<'_, '_, W>, q: Question, reusable: &mut bool) {
        if let Some(d) = reads.recorded(q) {
            self.cached_reads.push((q, d));
        } else {
            *reusable = false;
        }
    }

    /// Whether the value of `cond` at `args` is kept.
    pub fn const_holds_known(&self, cond: SDef, args: &[STy]) -> bool {
        self.holds.get(&(cond.0, args_key(args))).is_some_and(|(span, _)| span.get(&self.cond_args) == Some(args))
    }

    /// Keeps the value of `cond` at `args`; other arguments with the same key are a refusal.
    pub fn keep_const_holds(&mut self, cond: SDef, args: &[STy], v: ConstHolds) -> Result<(), Stop> {
        let key = (cond.0, args_key(args));
        if let Some(&(span, _)) = self.holds.get(&key) {
            if span.get(&self.cond_args) != Some(args) {
                return Err(CheckError::Malformed(Malformed::ConditionKey { cond: ItemKey(cond.0) }).into());
            }
            return Ok(());
        }
        let start = self.cond_args.len();
        self.cond_args.extend_from_slice(args);
        self.holds.insert(key, (Span::of(&self.cond_args, start)?, v));
        Ok(())
    }

    /// Keeps whether impl `a` specializes impl `b`.
    pub fn keep_specializes(&mut self, a: SDef, b: SDef, v: bool) {
        self.specializes.insert((a.0, b.0), v);
    }

    /// The `i`th impl `where const` condition read, with its impl's trait.
    pub fn const_condition(&self, i: usize) -> Option<(SDef, u128)> {
        self.conditions.get(i).map(|&(c, t)| (SDef(c), t))
    }

    /// Why `cond` fails: a value kept as false or failed, else, when the bound is over a
    /// generic parameter, that it is not decided.
    pub fn reason(&self, cond: SDef, generic: bool) -> Option<crate::diag::Because> {
        let k = ItemKey(cond.0);
        // The solver never evaluates a condition over a parameter, so no kept answer is this
        // bound's own.
        if generic {
            return Some(crate::diag::Because::Generic(k));
        }
        let mut kept = self.holds.iter().filter(|((c, _), _)| *c == cond.0).map(|(_, &(_, v))| v);
        let worst = kept.try_fold(None, |acc: Option<ConstHolds>, v| match v {
            ConstHolds::Error => Err(()),
            ConstHolds::False => Ok(Some(ConstHolds::False)),
            ConstHolds::True => Ok(acc),
        });
        match worst {
            Err(()) => Some(crate::diag::Because::Error(k)),
            Ok(Some(_)) => Some(crate::diag::Because::False(k)),
            Ok(None) => None,
        }
    }

    /// Whether the cache answers `q`.
    pub fn has(&self, q: SQ) -> bool {
        match q {
            SQ::TraitDef(d) => self.traits.contains_key(&d.0),
            SQ::Impls(d, s) => self.impls.contains_key(&(d.0, s)),
            SQ::ImplHeader(d) => self.headers.contains_key(&d.0),
            SQ::Adt(d) => self.adts.contains_key(&d.0),
            SQ::AdtAlwaysSized(d) => self.adt_always_sized.contains_key(&d.0),
            SQ::FnSig(d) => self.sigs.contains_key(&d.0),
            SQ::Assoc(d) => self.assoc.contains_key(&d.0),
            SQ::Opaque(d) | SQ::OpaqueHidden(d) => self.opaques.contains_key(&d.0),
            SQ::Lang(l) => self.lang.contains_key(&l),
            SQ::IsLocal(_) => false,
            // Its arguments are terms of the context: `InferCtx::fill` reads it.
            SQ::ConstHolds(..) => false,
            SQ::Specializes(a, b) => self.specializes.contains_key(&(a.0, b.0)),
        }
    }

    /// Reads `q` through `reads` and keeps its answer (see the module).
    pub fn fill<W: World>(&mut self, q: SQ, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        self.bind_scope(reads);
        let kept = self.has(q);
        if let Some(t) = reads.tally() {
            t.solve.fills = t.solve.fills.saturating_add(1);
            t.solve.fill_misses = t.solve.fill_misses.saturating_add(u64::from(!kept));
            let misses = t.solve.misses_by_kind.get_mut(q.kind()).ok_or(CheckError::Limit(Limit::Table))?;
            *misses = misses.saturating_add(u64::from(!kept));
        }
        if kept {
            return Ok(());
        }
        let at = reads.stamp();
        let before = self.counted;
        let out = self.fill_one(q, reads);
        let end = reads.stamp();
        let c = self.counted;
        if let Some(t) = reads.tally() {
            t.conversions = t.conversions.saturating_add(c.tables - before.tables);
            t.entries_converted = t.entries_converted.saturating_add(c.converted - before.converted);
            t.entries_reached = t.entries_reached.saturating_add(c.reached - before.reached);
            t.entries_offered = t.entries_offered.saturating_add(c.offered - before.offered);
            t.convert_ns = t.convert_ns.saturating_add(end.saturating_sub(at));
        }
        out
    }

    fn fill_one<W: World>(&mut self, q: SQ, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        match q {
            SQ::TraitDef(d) => self.fill_trait(ItemKey(d.0), reads),
            SQ::Impls(d, s) => {
                let holes_before = reads.hole_count();
                let got = reads.impls_of(ItemKey(d.0), shape(s))?;
                #[cfg(test)]
                let got = if self.first_impl_only { &got[..got.len().min(1)] } else { got };
                // Build 16-byte SIMD prefilter columns directly from each impl's `ImplHeader`
                // without calling `fill_impl` (never reading `Predicates(k)` or `AssocGenerics`
                // and never converting rejected impls into `self.nodes`/`self.lists`/`self.headers`).
                // Only surviving candidates trigger `SQ::ImplHeader(k)` -> `fill_impl` on demand.
                let mut all_headers_reusable = true;
                let mut saw_bucket_trait = false;
                let mut other_traits = crate::scratch_vec(self.alloc);
                let mut seen_other = HashSet::new_in(self.alloc);
                self.fp_scratch.clear();
                for &k in got {
                    let q = Question::ImplHeader(k);
                    let Some(h) = reads.impl_header(k)? else {
                        return Err(CheckError::Malformed(Malformed::NoRecord(q)).into());
                    };
                    let Some(trait_) = h.trait_ else {
                        return Err(CheckError::Malformed(Malformed::NoRecord(q)).into());
                    };
                    if is_inner_def(k.0) || is_inner_def(trait_.0) {
                        all_headers_reusable = false;
                    }
                    if trait_.0 == d.0 {
                        saw_bucket_trait = true;
                    } else if seen_other.insert(trait_) {
                        with alloc = self.alloc { other_traits.push(trait_); }
                    }
                    self.fp_scratch.push(fingerprint_portable_impl(h.types, h.self_ty, h.trait_args.list()));
                }
                let (span, at, stride) = append_columns(
                    &mut self.impl_columns, &mut self.col_scratch, &self.fp_scratch, self.impl_defs.len(),
                )?;
                self.impl_defs.extend(got.iter().map(|k| SDef(k.0)));
                let mut h = StableHasher::new("blaze-typeck impls");
                for (k, fp) in got.iter().zip(self.fp_scratch.iter()) {
                    h.u128(k.0);
                    // Cover the exact bucket keys and 16-byte SIMD fingerprints returned in
                    // `ImplSet`: editing a rejected impl's `where`-clauses or associated types
                    // leaves `ImplSet` unchanged and does not invalidate callers.
                    h = h.bytes(fp);
                }
                let mut reusable = self.reuse_mode
                    && all_headers_reusable
                    && !is_inner_def(d.0)
                    && !shape_is_body_local(s)
                    && reads.hole_count() == holes_before;
                let row_reads = if self.reuse_mode {
                    let s_start = self.cached_reads.len();
                    self.push_read(reads, Question::ImplsOf(ItemKey(d.0), shape(s)), &mut reusable);
                    if saw_bucket_trait {
                        self.push_read(reads, Question::TraitDef(ItemKey(d.0)), &mut reusable);
                    }
                    for &tr in other_traits.iter() {
                        self.push_read(reads, Question::TraitDef(tr), &mut reusable);
                    }
                    for &k in got {
                        self.push_read(reads, Question::ImplHeader(k), &mut reusable);
                    }
                    Span::of(&self.cached_reads, s_start)?
                } else {
                    Span::default()
                };
                let recorded_by = if got.is_empty() { 0 } else { reads.run_id() };
                let scope = if reusable { reads.impl_scope_fingerprint().map(u128::to_ne_bytes) } else { None };
                self.impls.insert(
                    (d.0, s),
                    ImplsRow {
                        span, at, stride, index: BucketIndex::default(), recorded_by: Cell::new(recorded_by), scope,
                        digest: h.finish(), reads: row_reads, touched_gen: Cell::new(self.body_gen),
                    },
                );
                if self.reuse_mode {
                    self.round_added.push((AddedKey::Impls(d.0, s), reusable));
                }
                Ok(())
            }
            SQ::ImplHeader(d) => self.fill_impl(ItemKey(d.0), reads),
            SQ::Adt(d) => self.fill_adt(ItemKey(d.0), reads),
            SQ::AdtAlwaysSized(d) => self.fill_adt_always_sized(ItemKey(d.0), reads),
            SQ::FnSig(d) => self.fill_sig(ItemKey(d.0), reads),
            SQ::Assoc(d) => self.fill_assoc(d.0, reads),
            SQ::Opaque(d) | SQ::OpaqueHidden(d) => self.fill_opaque(ItemKey(d.0), reads),
            SQ::Lang(l) => {
                let holes_before = reads.hole_count();
                let reads_start = self.cached_reads.len();
                let mut reusable = self.reuse_mode;
                let item = lang_item(l);
                let got = match item.assoc_type() {
                    // An associated type: `assoc_def(trait, name)`, the one name the solver
                    // gives it (`LangItem::assoc_type`), once the trait is seen to declare it.
                    Some((trait_lang, name)) => {
                        let found_trait = reads.lang_item(trait_lang)?;
                        if self.reuse_mode {
                            self.push_read(reads, Question::Lang(trait_lang), &mut reusable);
                        }
                        match found_trait {
                            Some(t) => {
                                let name = Name::of(name);
                                let assoc = reads.assoc_item(t, name)?;
                                if self.reuse_mode {
                                    self.push_read(reads, Question::AssocItem(t, name), &mut reusable);
                                }
                                match assoc {
                                    Some(a) if a.kind == crate::world::AssocKind::Type => Some(ItemKey(assoc_def(t, name))),
                                    Some(_) | None => {
                                        return Err(CheckError::Malformed(Malformed::NoRecord(Question::AssocItem(t, name))).into());
                                    }
                                }
                            }
                            None => None,
                        }
                    }
                    None => {
                        let got = reads.lang_item(item)?;
                        if self.reuse_mode {
                            self.push_read(reads, Question::Lang(item), &mut reusable);
                        }
                        got
                    }
                };
                if reads.hole_count() > holes_before || got.is_some_and(|k| is_inner_def(k.0)) {
                    reusable = false;
                }
                let row_reads = if self.reuse_mode { Span::of(&self.cached_reads, reads_start)? } else { Span::default() };
                self.lang.insert(l, LangRow { def: got.map(|k| k.0.to_ne_bytes()), reads: row_reads, touched_gen: Cell::new(self.body_gen) });
                if self.reuse_mode {
                    self.round_added.push((AddedKey::Lang(l), reusable));
                }
                Ok(())
            }
            // Coherence's question; a body's check runs in analysis mode, which never asks it.
            SQ::IsLocal(d) => Err(CheckError::Malformed(Malformed::NoRecord(Question::Attrs(ItemKey(d.0)))).into()),
            // `InferCtx::fill` answers it: its arguments are terms of the context.
            SQ::ConstHolds(cond, _) => Err(CheckError::Malformed(Malformed::NotGround { cond: ItemKey(cond.0) }).into()),
            // `InferCtx::fill` answers it: the answer is a solve of its own.
            SQ::Specializes(a, _) => Err(CheckError::Malformed(Malformed::NoRecord(Question::ImplHeader(ItemKey(a.0)))).into()),
        }
    }

    /// Opens `t`, the table of the answer to `q`, for conversion: converts nothing; `ty` and
    /// `list` then convert exactly what the answer's handles reach (D62 stage one).
    fn table<'t>(&mut self, q: Question, t: PTys<'t>) -> Conv<'t> {
        self.counted.tables = self.counted.tables.saturating_add(1);
        self.counted.offered = self.counted.offered.saturating_add(blaze_own::blaze_int::Cast::<usize, u64>::widen(t.len()));
        // Shared node storage alone cannot identify a table. Its lists and
        // record defaults also determine the converted solver terms.
        let id = t.memo_identity();
        let next = self.seen.len();
        let tab = *self.seen.entry(id).or_insert(next);
        Conv { q, tab, t }
    }

    /// The call's one erased region node.
    fn erased(&mut self) -> Result<STy, CheckError> {
        Ok(match self.erased {
            Some(e) => e,
            None => {
                let e = STy(table_index(self.nodes.len())?);
                self.nodes.push(K::ReErased);
                self.erased = Some(e);
                e
            }
        })
    }

    /// The solver term of `root` of `c`'s table: converted with every node it reaches that
    /// this call has not converted yet, children first, by a work list; a lookup when it has.
    /// A child must come before its parent in the table (as the solver's portable tables
    /// require), so the walk ends.
    fn ty(&mut self, c: Conv<'_>, root: PTy) -> Result<STy, Stop> {
        if let Some(&s) = self.memo.get(&(c.tab, root.0)) {
            self.counted.reached = self.counted.reached.saturating_add(1);
            return Ok(s);
        }
        self.work.value_mut().clear();
        with alloc = self.alloc { self.work.value_mut().try_push((root.0, false)).map_err(|r| crate::error::table_alloc(r.why))?; }
        while let Some((n, expanded)) = self.work.value_mut().pop() {
            if self.memo.contains_key(&(c.tab, n)) {
                continue;
            }
            let node = c.t.node(PTy(n)).map_err(Stop::from)?;
            if !expanded {
                with alloc = self.alloc { self.work.value_mut().try_push((n, true)).map_err(|r| crate::error::table_alloc(r.why))?; }
                self.kids.value_mut().clear();
                with alloc = self.alloc { crate::portable::node_children(c.t, node, self.kids.value_mut())?; }
                for &ch in self.kids.iter() {
                    if ch >= n {
                        return Err(CheckError::Malformed(Malformed::TypeOrder { node: n, child: ch }).into());
                    }
                    with alloc = self.alloc { self.work.value_mut().try_push((ch, false)).map_err(|r| crate::error::table_alloc(r.why))?; }
                }
                continue;
            }
            let k = self.convert(c, PTy(n), node)?;
            let s = STy(table_index(self.nodes.len())?);
            self.nodes.push(k);
            self.memo.insert((c.tab, n), s);
            self.counted.converted = self.counted.converted.saturating_add(1);
            self.counted.reached = self.counted.reached.saturating_add(1);
        }
        self.memo.get(&(c.tab, root.0)).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }).into())
    }

    /// The list `l` of `c`'s table as a list of solver terms, its terms converted first.
    fn list(&mut self, c: Conv<'_>, l: crate::ids::List) -> Result<SList, Stop> {
        let items = c.t.list(l)?;
        let mut terms = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            terms.reserve_exact(items.len().min(INITIAL_ARGS));
            for &p in items {
                terms.push(self.ty(c, p)?);
            }
        }
        let start = table_index(self.lists.len())?;
        self.lists.extend_from_slice(&terms);
        Ok(SList { start, len: l.len })
    }

    /// The solver node of `n` (at `at`), whose children are converted already.
    fn convert(&mut self, c: Conv<'_>, at: PTy, n: PNode) -> Result<K, Stop> {
        let (q, t, tab) = (c.q, c.t, c.tab);
        if let PNode::Record(schema, _) = n {
            if let Some(names) = t.record_names(schema) {
                self.remember_schema(schema, names);
            }
        }
        let erased = self.erased()?.0;
        let memo = &self.memo;
        let lists = &mut self.lists;
        let ty = |p: PTy| -> Result<STy, Stop> {
            memo.get(&(tab, p.0)).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: p.0, child: p.0 }).into())
        };
        let mut list = |l: crate::ids::List| -> Result<SList, Stop> {
            let start = table_index(lists.len())?;
            for &p in t.list(l)? {
                lists.push(ty(p)?);
            }
            Ok(SList { start, len: l.len })
        };
        {
            let k = match n {
                PNode::Bool => K::Bool,
                PNode::Char => K::Char,
                PNode::Int(i) => K::Int(int(i)),
                PNode::Uint(u) => K::Uint(uint(u)),
                PNode::Float(f) => K::Float(float(f)),
                PNode::Str => K::Str,
                PNode::Never => K::Never,
                PNode::Tuple(l) => K::Tuple(list(l)?),
                PNode::Record(schema, l) => K::Record(schema.0, t.record_defaults_tag(at), list(l)?),
                PNode::Union(l) => K::Union(list(l)?),
                PNode::Ref(m, p) => K::Ref(STy(erased), ty(p)?, mutbl(m)),
                PNode::OutRef(p) => K::OutRef(STy(erased), ty(p)?),
                PNode::Ptr(m, p) => K::RawPtr(ty(p)?, mutbl(m)),
                PNode::Array(e, n) => K::Array(ty(e)?, ty(n)?),
                PNode::Slice(e) => K::Slice(ty(e)?),
                PNode::Pat(b, l) => K::Pat(ty(b)?, list(l)?),
                PNode::Adt(k, l) => K::Adt(SDef(k.0), list(l)?),
                PNode::FnDef(k, l) => K::FnDef(SDef(k.0), list(l)?),
                PNode::FnPtr(l, h) => K::FnPtr(list(l)?, h),
                PNode::Param(i) => K::Param(i),
                PNode::ConstParam(i) => K::ConstParam(i),
                PNode::ConstValue { ty: vt, bits } => {
                    let vt = portable_val_ty(t.node(vt).map_err(Stop::from)?)
                        .ok_or(CheckError::Malformed(Malformed::ConstValueType { node: vt.0 }))?;
                    K::ConstValue(vt, bits)
                }
                PNode::Alias { trait_, name, args } => {
                    let d = assoc_def(trait_, name);
                    if self.names.insert(d, (trait_, name)).is_none() && self.reuse_mode && is_inner_def(trait_.0) {
                        self.round_inner_names.push(d);
                    }
                    K::Alias(Rigid::No, SAlias::Projection, SDef(d), list(args)?)
                }
                PNode::Opaque(k, l) => K::Alias(Rigid::No, SAlias::Opaque, SDef(k.0), list(l)?),
                PNode::Error => K::Error,
                PNode::Dynamic(l) => K::Dynamic(list(l)?, STy(erased)),
                PNode::ExTrait(k, l) => K::ExTrait(SDef(k.0), list(l)?),
                PNode::ExProj { trait_, name, args, term } => {
                    let d = assoc_def(trait_, name);
                    if self.names.insert(d, (trait_, name)).is_none() && self.reuse_mode && is_inner_def(trait_.0) {
                        self.round_inner_names.push(d);
                    }
                    K::ExProj(SDef(d), list(args)?, ty(term)?)
                }
                PNode::ExAuto(k) => K::ExAuto(SDef(k.0)),
                PNode::Foreign(k) => K::Foreign(SDef(k.0)),
                PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Infer => {
                    return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(q)).into());
                }
            };
            Ok(k)
        }
    }

    /// Converts clauses over `c`'s table into `self.preds`, converting what they reach.
    fn clauses(&mut self, cs: &[PClause], c: Conv<'_>) -> Result<(), Stop> {
        for cl in cs {
            let p = match *cl {
                PClause::Trait { trait_, args } => {
                    Pred::Trait { trait_: SDef(trait_.0), args: self.list(c, args)?, polarity: Polarity::Positive }
                }
                PClause::Projection { trait_, args, name, term } => {
                    let d = assoc_def(trait_, name);
                    self.record_name(d, trait_, name);
                    let args = self.list(c, args)?;
                    let term = self.ty(c, term)?;
                    let alias = table_index(self.nodes.len())?;
                    self.nodes.push(K::Alias(Rigid::No, SAlias::Projection, SDef(d), args));
                    Pred::Projection { alias: STy(alias), term }
                }
                PClause::Const { cond, args } => {
                    #[cfg(test)]
                    if self.drop_const_clauses {
                        continue;
                    }
                    Pred::ConstHolds { cond: SDef(cond.0), args: self.list(c, args)? }
                }
                PClause::ForFields { container, trait_, args } => Pred::ForFields {
                    container: self.ty(c, container)?,
                    trait_: SDef(trait_.0),
                    args_after_self: self.list(c, args)?,
                },
                PClause::RowLacks { row, field } => {
                    let row = self.ty(c, row)?;
                    let start = table_index(self.lists.len())?;
                    self.lists.push(row);
                    Pred::ConstHolds { cond: SDef(crate::world::row_condition(field).0), args: SList { start, len: 1 } }
                }
                // Outlives clauses are the borrow checker's (D148); the checker takes them as true.
                PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } => continue,
            };
            self.preds.push(p);
        }
        Ok(())
    }

    /// Resolve absolute binder identities before the solver shifts or opens them.
    fn region_term(&mut self, r: Region, depth: u32, scope: &mut RegionScope<'_>) -> Option<STy> {
        let k = match r {
            Region::Static => K::ReStatic,
            Region::Param(i) => {
                scope.params = scope.params.max(i.checked_add(1)?);
                K::ReParam(i)
            }
            Region::Late { binder: 0, var } if scope.clause_vars != 0 => {
                if var >= scope.clause_vars {
                    return None;
                }
                scope.used_clause = true;
                K::ReBound(depth, var)
            }
            Region::Late { binder, var } => K::ReBound(scope.path.distance(depth, binder)?, var),
        };
        let s = STy(u32::try_from(self.nodes.len()).ok()?);
        self.nodes.push(k);
        Some(s)
    }

    /// Convert a child of a region column. Even a child with zero slots can
    /// contribute binder numbers that are used by a later sibling.
    fn ty_with_regions(
        &mut self,
        c: Conv<'_>,
        root: PTy,
        slots: &[Region],
        arity: &dyn Arity,
        scope: &mut RegionScope<'_>,
    ) -> Result<STy, Stop> {
        let (s, pos) = with alloc = self.alloc { self.ty_regions_iter(c, root, slots, arity, scope) }?;
        if pos != slots.len() {
            let walked = u32::try_from(pos).unwrap_or(u32::MAX);
            let len = u32::try_from(slots.len()).unwrap_or(u32::MAX);
            return Err(CheckError::Malformed(Malformed::RegionColumn { root, why: RegionColumnWhy::Long { walked, len } }).into());
        }
        Ok(s)
    }

    /// The deepest binder nesting [`Self::ty_regions_iter`] walks (rule 18).
    const MOST_REGION_DEPTH: u32 = 128;

    fn ty_regions_iter(
        &mut self,
        c: Conv<'_>,
        root: PTy,
        slots: &[Region],
        arity: &dyn Arity,
        scope: &mut RegionScope<'_>,
    ) -> Result<(STy, usize), Stop> using alloc: Alloc<'_> {
        let mut pos = 0usize;
        let mut budget = MOST_REGION_STEPS;
        let column = |why: RegionColumnWhy| -> Stop { CheckError::Malformed(Malformed::RegionColumn { root, why }).into() };
        let unbalanced = || column(RegionColumnWhy::Unbalanced);
        enum RegBuild {
            Ref(STy, Mutbl),
            OutRef(STy),
            Dynamic(STy, u32),
            Ptr(Mutbl),
            Slice,
            Array(STy),
            Pat(SList),
            Tuple(u32),
            Record(u64, u64, u32),
            Union(u32),
            Adt(SDef, u32),
            FnDef(SDef, u32),
            FnPtr(crate::ids::FnPtrHeader, u32),
            Alias(SDef, u32),
            Opaque(SDef, u32),
            ExTrait(SDef, u32),
            ExProj(SDef, u32),
        }
        enum RegWork {
            Visit { t: PTy, depth: u32 },
            Build(RegBuild),
        }

        let mut work = crate::scratch_vec(alloc);
        let mut vals = crate::scratch_vec(alloc);
        let push_list = |work: &mut blaze_own::cap::Vec<RegWork>, l: crate::ids::List, child_depth: u32| -> Result<(), Stop> {
            if l.len > MOST_REGION_STEPS || work.len() > crate::u32_to_usize(MOST_REGION_STEPS) * 2 - crate::u32_to_usize(l.len) {
                return Err(CheckError::Limit(Limit::RegionWalk {
                    node: root, steps: MOST_REGION_STEPS, depth: Self::MOST_REGION_DEPTH,
                }).into());
            }
            for &p in c.t.list(l)?.iter().rev() {
                with alloc = alloc { work.push(RegWork::Visit { t: p, depth: child_depth }); }
            }
            Ok(())
        };
        work.push(RegWork::Visit { t: root, depth: 0 });

        while let Some(step) = work.pop() {
            match step {
                RegWork::Visit { t, depth } => {
                    if budget == 0 || depth > Self::MOST_REGION_DEPTH {
                        return Err(CheckError::Limit(Limit::RegionWalk { node: root, steps: MOST_REGION_STEPS, depth: Self::MOST_REGION_DEPTH }).into());
                    }
                    budget -= 1;
                    let node = c.t.node(t).map_err(Stop::from)?;
                    let own = region_arity(t, node, arity).map_err(|n| column(RegionColumnWhy::NotKnown(n)))?;
                    let own_len = crate::u32_to_usize(own);
                    let Some(own_slots) = pos.checked_add(own_len).and_then(|end| slots.get(pos..end)) else {
                        let at = u32::try_from(pos).unwrap_or(u32::MAX);
                        let len = u32::try_from(slots.len()).unwrap_or(u32::MAX);
                        return Err(column(RegionColumnWhy::Short { node: t, pos: at, len }));
                    };
                    pos += own_len;

                    // An existential's own arguments are inside its binder, unlike
                    // the object lifetime. Keep them first in the solver argument
                    // list so they are folded and related as ordinary regions.
                    if matches!(node, PNode::ExTrait(..) | PNode::ExProj { .. }) {
                        for &r in own_slots {
                            vals.push(self.region_term(r, depth + 1, scope).ok_or_else(unbalanced)?);
                        }
                    }
                    match node {
                        PNode::Ref(m, p) => {
                            // `region_arity` counts one slot of a reference's own.
                            let Some(&r) = own_slots.first() else { return Err(unbalanced()) };
                            let r = self.region_term(r, depth, scope).ok_or_else(unbalanced)?;
                            work.push(RegWork::Build(RegBuild::Ref(r, m)));
                            work.push(RegWork::Visit { t: p, depth });
                        }
                        PNode::OutRef(p) => {
                            let Some(&r) = own_slots.first() else { return Err(unbalanced()) };
                            let r = self.region_term(r, depth, scope).ok_or_else(unbalanced)?;
                            work.push(RegWork::Build(RegBuild::OutRef(r)));
                            work.push(RegWork::Visit { t: p, depth });
                        }
                        PNode::Dynamic(l) => {
                            let Some(&r) = own_slots.first() else { return Err(unbalanced()) };
                            let r = self.region_term(r, depth, scope).ok_or_else(unbalanced)?;
                            // The object lifetime is outside the existential predicates' binder.
                            scope.path.enter(depth)?;
                            work.push(RegWork::Build(RegBuild::Dynamic(r, l.len)));
                            push_list(&mut work, l, depth)?;
                        }
                        PNode::Ptr(m, p) => {
                            work.push(RegWork::Build(RegBuild::Ptr(m)));
                            work.push(RegWork::Visit { t: p, depth });
                        }
                        PNode::Slice(e) => {
                            work.push(RegWork::Build(RegBuild::Slice));
                            work.push(RegWork::Visit { t: e, depth });
                        }
                        PNode::Array(e, n) => {
                            let n = self.ty(c, n)?;
                            work.push(RegWork::Build(RegBuild::Array(n)));
                            work.push(RegWork::Visit { t: e, depth });
                        }
                        PNode::Pat(b, l) => {
                            let l = self.list(c, l)?;
                            work.push(RegWork::Build(RegBuild::Pat(l)));
                            work.push(RegWork::Visit { t: b, depth });
                        }
                        PNode::Tuple(l) => {
                            work.push(RegWork::Build(RegBuild::Tuple(l.len)));
                            push_list(&mut work, l, depth)?;
                        }
                        PNode::Record(schema, l) => {
                            if let Some(names) = c.t.record_names(schema) {
                                self.remember_schema(schema, names);
                            }
                            work.push(RegWork::Build(RegBuild::Record(schema.0, c.t.record_defaults_tag(t), l.len)));
                            push_list(&mut work, l, depth)?;
                        }
                        PNode::Union(l) => {
                            work.push(RegWork::Build(RegBuild::Union(l.len)));
                            push_list(&mut work, l, depth)?;
                        }
                        PNode::Adt(k, l) => {
                            work.push(RegWork::Build(RegBuild::Adt(SDef(k.0), l.len)));
                            push_list(&mut work, l, depth)?;
                        }
                        PNode::FnDef(k, l) => {
                            work.push(RegWork::Build(RegBuild::FnDef(SDef(k.0), l.len)));
                            push_list(&mut work, l, depth)?;
                        }
                        PNode::FnPtr(l, h) => {
                            scope.path.enter(depth)?;
                            work.push(RegWork::Build(RegBuild::FnPtr(h, l.len)));
                            push_list(&mut work, l, depth + 1)?;
                        }
                        PNode::Alias { trait_, name, args } => {
                            let d = assoc_def(trait_, name);
                            if self.names.insert(d, (trait_, name)).is_none() && self.reuse_mode && is_inner_def(trait_.0) {
                                self.round_inner_names.push(d);
                            }
                            work.push(RegWork::Build(RegBuild::Alias(SDef(d), args.len)));
                            push_list(&mut work, args, depth)?;
                        }
                        PNode::Opaque(k, l) => {
                            work.push(RegWork::Build(RegBuild::Opaque(SDef(k.0), l.len)));
                            push_list(&mut work, l, depth)?;
                        }
                        PNode::ExTrait(k, l) => {
                            let len = own.checked_add(l.len).ok_or_else(|| column(RegionColumnWhy::Overflow { node: t }))?;
                            work.push(RegWork::Build(RegBuild::ExTrait(SDef(k.0), len)));
                            push_list(&mut work, l, depth + 1)?;
                        }
                        PNode::ExProj { trait_, name, args, term } => {
                            let d = assoc_def(trait_, name);
                            if self.names.insert(d, (trait_, name)).is_none() && self.reuse_mode && is_inner_def(trait_.0) {
                                self.round_inner_names.push(d);
                            }
                            let len = own.checked_add(args.len).ok_or_else(|| column(RegionColumnWhy::Overflow { node: t }))?;
                            work.push(RegWork::Build(RegBuild::ExProj(SDef(d), len)));
                            work.push(RegWork::Visit { t: term, depth: depth + 1 });
                            push_list(&mut work, args, depth + 1)?;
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
                        | PNode::ConstValue { .. }
                        | PNode::Error
                        | PNode::ExAuto(_)
                        | PNode::Foreign(_) => {
                            vals.push(self.ty(c, t)?);
                        }
                        PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Infer => {
                            return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(c.q)).into());
                        }
                    }
                }
                RegWork::Build(build) => {
                    let pop_list = |vals: &mut blaze_own::cap::Vec<STy>,
                                    lists: &mut Vec<STy, Alloc<'a>>,
                                    len: u32| -> Result<SList, Stop> {
                        let start_idx = vals.len().checked_sub(crate::u32_to_usize(len)).ok_or_else(unbalanced)?;
                        let tail = vals.as_slice().get(start_idx..).ok_or_else(unbalanced)?;
                        let start = table_index(lists.len())?;
                        lists.extend_from_slice(tail);
                        vals.truncate(start_idx);
                        Ok(SList { start, len })
                    };
                    let k = match build {
                        RegBuild::Ref(r, m) => {
                            let Some(p) = vals.pop() else { return Err(unbalanced()) };
                            K::Ref(r, p, mutbl(m))
                        }
                        RegBuild::OutRef(r) => {
                            let Some(p) = vals.pop() else { return Err(unbalanced()) };
                            K::OutRef(r, p)
                        }
                        RegBuild::Dynamic(r, len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::Dynamic(l, r)
                        }
                        RegBuild::Ptr(m) => {
                            let Some(p) = vals.pop() else { return Err(unbalanced()) };
                            K::RawPtr(p, mutbl(m))
                        }
                        RegBuild::Slice => {
                            let Some(e) = vals.pop() else { return Err(unbalanced()) };
                            K::Slice(e)
                        }
                        RegBuild::Array(n) => {
                            let Some(e) = vals.pop() else { return Err(unbalanced()) };
                            K::Array(e, n)
                        }
                        RegBuild::Pat(l) => {
                            let Some(b) = vals.pop() else { return Err(unbalanced()) };
                            K::Pat(b, l)
                        }
                        RegBuild::Tuple(len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::Tuple(l)
                        }
                        RegBuild::Record(schema, defaults, len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::Record(schema, defaults, l)
                        }
                        RegBuild::Union(len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::Union(l)
                        }
                        RegBuild::Adt(d, len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::Adt(d, l)
                        }
                        RegBuild::FnDef(d, len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::FnDef(d, l)
                        }
                        RegBuild::FnPtr(h, len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::FnPtr(l, h)
                        }
                        RegBuild::Alias(d, len) => {
                            let args = pop_list(&mut vals, &mut self.lists, len)?;
                            K::Alias(Rigid::No, SAlias::Projection, d, args)
                        }
                        RegBuild::Opaque(d, len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::Alias(Rigid::No, SAlias::Opaque, d, l)
                        }
                        RegBuild::ExTrait(d, len) => {
                            let l = pop_list(&mut vals, &mut self.lists, len)?;
                            K::ExTrait(d, l)
                        }
                        RegBuild::ExProj(d, len) => {
                            let Some(term) = vals.pop() else { return Err(unbalanced()) };
                            let args = pop_list(&mut vals, &mut self.lists, len)?;
                            K::ExProj(d, args, term)
                        }
                    };
                    let s = STy(table_index(self.nodes.len())?);
                    self.nodes.push(k);
                    vals.push(s);
                }
            }
        }
        let [value] = vals.as_slice() else { return Err(unbalanced()) };
        Ok((*value, pos))
    }

    /// Converts impl where-clauses with their optional `HeadRegionRead`, recording higher-ranked
    /// binder counts into `self.where_bounds` when any clause emits `ReBound`.
    fn clauses_with_regions(
        &mut self,
        cs: &[PClause],
        regions: Option<&dyn HeadRegionRead>,
        c: Conv<'_>,
        params: &mut u32,
    ) -> Result<Span, Stop> {
        let Some(hr) = regions else {
            self.clauses(cs, c)?;
            return Ok(Span::default());
        };
        let n_reg = hr.clause_count();
        if n_reg == 0 {
            self.clauses(cs, c)?;
            return Ok(Span::default());
        }
        let arity = hr.arity();
        let bounds_start = self.where_bounds.len();
        let mut any_bound = false;
        let mut reg_idx = 0usize;
        let missing = || CheckError::Malformed(Malformed::NoRecord(c.q));
        for (nth, &clause) in cs.iter().enumerate() {
            let mut column = None;
            if reg_idx < n_reg {
                let (index, binders, col) = hr.clause(reg_idx).ok_or_else(missing)?;
                let nth = table_index(nth)?;
                if index < nth {
                    return Err(CheckError::Malformed(Malformed::RegionColumn {
                        root: col.ty(), why: RegionColumnWhy::Unbalanced,
                    }).into());
                }
                if index == nth {
                    reg_idx += 1;
                    column = Some((binders, col));
                }
            }
            let Some((binders, col)) = column else {
                let before = self.preds.len();
                self.clauses(core::slice::from_ref(&clause), c)?;
                if self.preds.len() != before {
                    self.where_bounds.push(0);
                }
                continue;
            };
            let malformed = |why| CheckError::Malformed(Malformed::RegionColumn { root: col.ty(), why });
            let unbalanced = || malformed(RegionColumnWhy::Unbalanced);
            let Some((trait_, args, projection)) = crate::regions::clause_shape(c.t, clause, col, arity)? else { continue };
            if col.as_slice().is_empty() {
                self.clauses(core::slice::from_ref(&clause), c)?;
                self.where_bounds.push(0);
                continue;
            }
            // Even clauses without explicit higher-ranked variables reserve binder zero.
            let mut scope = RegionScope {
                path: BinderPath::new(1, self.alloc),
                clause_vars: binders,
                used_clause: false,
                params: *params,
            };
            let items = c.t.list(args)?;
            let mut terms = crate::scratch_vec(self.alloc);
            with alloc = self.alloc {
                terms.reserve_exact(items.len().min(INITIAL_ARGS));
                for (k, &p) in items.iter().enumerate() {
                    let slots = col.child(table_index(k)?).ok_or_else(unbalanced)?;
                    terms.push(self.ty_with_regions(c, p, slots, arity, &mut scope)?);
                }
            }
            let start = table_index(self.lists.len())?;
            self.lists.extend_from_slice(&terms);
            let sargs = SList { start, len: args.len };
            let pred = match projection {
                None => Pred::Trait { trait_: SDef(trait_.0), args: sargs, polarity: Polarity::Positive },
                Some((name, term)) => {
                    let d = assoc_def(trait_, name);
                    self.record_name(d, trait_, name);
                    let slots = col.child(args.len).ok_or_else(unbalanced)?;
                    let term = self.ty_with_regions(c, term, slots, arity, &mut scope)?;
                    let alias = STy(table_index(self.nodes.len())?);
                    self.nodes.push(K::Alias(Rigid::No, SAlias::Projection, SDef(d), sargs));
                    Pred::Projection { alias, term }
                }
            };
            self.preds.push(pred);
            *params = scope.params;
            self.where_bounds.push(if scope.used_clause { binders } else { 0 });
            any_bound |= scope.used_clause;
        }
        if reg_idx < n_reg {
            let (_, _, col) = hr.clause(reg_idx).ok_or_else(missing)?;
            return Err(CheckError::Malformed(Malformed::RegionColumn {
                root: col.ty(), why: RegionColumnWhy::Unbalanced,
            }).into());
        }
        if !any_bound {
            self.where_bounds.truncate(bounds_start);
            return Ok(Span::default());
        }
        Span::of(&self.where_bounds, bounds_start)
    }

    /// An answer's portable table is the call's whole converted table (its handles are
    /// absolute): every node an answer reaches was converted into it, once per call.
    fn portable_prefix(&self) -> Result<Por, CheckError> {
        Ok(Por {
            nodes: table_index(self.nodes.len())?,
            lists: table_index(self.lists.len())?,
        })
    }

    /// The own type and const parameter count of trait `trait_`'s associated type `name`
    /// (`Question::AssocGenerics`; the Reference, "Associated Types": "Associated types may
    /// include generic parameters and where clauses"), `trait_generics` the count the
    /// trait's definition gave when the caller holds it: an answer that counts the trait
    /// differently is malformed. A world that keeps no count (`None`,
    /// [`World::assoc_generics`]'s default) files none.
    fn own_generics<W: World>(trait_: ItemKey, name: Name, trait_generics: Option<u32>, reads: &mut Reads<'_, '_, W>) -> Result<u32, Stop> {
        match reads.assoc_generics(trait_, name)? {
            Some(g) if trait_generics.is_some_and(|n| n != g.parent) => {
                let trait_generics = trait_generics.unwrap_or(g.parent);
                Err(CheckError::Malformed(Malformed::AssocGenerics { trait_, name, trait_generics, answered: g.parent }).into())
            }
            Some(g) => Ok(g.own),
            None => Ok(0),
        }
    }

    fn fill_trait<W: World>(&mut self, k: ItemKey, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let holes_before = reads.hole_count();
        let reads_start = self.cached_reads.len();
        let mut reusable = self.reuse_mode && !is_inner_def(k.0);
        let q = Question::TraitDef(k);
        let Some(t) = reads.trait_def(k)? else { return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()) };
        if self.reuse_mode {
            self.push_read(reads, q, &mut reusable);
        }
        let c = self.table(q, t.types);
        let supers = self.preds.len();
        self.clauses(t.supertraits, c)?;
        let supers = Span::of(&self.preds, supers)?;
        let assoc = self.assoc_tys.len();
        // An associated type's item bounds (`type A: Bound;` and its implied `Sized`) are the
        // predicates of its own item, each with `Self` the alias `<Self as Trait<..>>::A` over
        // the trait's parameters, as an opaque type's bounds are its key's predicates
        // (`fill_opaque`). The Reference, "Associated Items", "Associated Types": "The optional
        // trait bounds must be fulfilled by the implementations of the type alias. There is an
        // implicit `Sized` bound on associated types that can be relaxed using the special
        // `?Sized` bound.": every implementation meets them, so the solver assembles them for a
        // rigid alias (`<S as Serializer>::SerializeStruct: Sized` in a body generic over `S`).
        let items = self.preds.len();
        let mut bounds_digest = 0u64;
        for a in t.assoc_types {
            let d = assoc_def(k, a.name);
            self.record_name(d, k, a.name);
            let default = match a.default {
                Some(p) => Some(self.ty(c, p)?),
                None => None,
            };
            let bq = Question::Predicates(a.item);
            let bounds = reads.predicates(a.item)?;
            if self.reuse_mode {
                self.push_read(reads, bq, &mut reusable);
            }
            let bc = self.table(bq, bounds.types);
            let start = self.preds.len();
            self.clauses(bounds.clauses, bc)?;
            // A synthetic associated type's item is its trait fn's opaque, whose predicates have
            // `Self` the opaque: made the projection's own (`item_bounds::opaque_self_as_projection`).
            // A written associated type's bounds have `Self` the projection already: kept.
            self.opaque_self_as_projection(start, a.item, SDef(d))?;
            // In the records' order of the associated types, so equal answers of two types
            // do not cancel.
            bounds_digest = bounds_digest.rotate_left(1) ^ digest("blaze-typeck assoc bounds", &reads.digest(bq)?);
            // Each written bound with its trait's supertraits, transitively (`type Error:
            // Error;` under `trait Error: Sized + StdError` is a `StdError` too): the solver
            // reads these as they are given (`item_bounds::elaborate_item_bounds`).
            let supers_read = self.elaborate_item_bounds(start, reads)?;
            if self.reuse_mode {
                let end = self.preds.len();
                for idx in start..end {
                    if let Some(&Pred::Trait { trait_: st, polarity: Polarity::Positive, .. }) = self.preds.get(idx) {
                        self.push_read(reads, Question::TraitDef(ItemKey(st.0)), &mut reusable);
                    }
                }
            }
            bounds_digest = bounds_digest.rotate_left(1) ^ digest("blaze-typeck assoc bound supertraits", &supers_read);
            // The associated type's own parameters (`type Out<T>;`), after the trait's: part
            // of the trait's facts and of their digest.
            let own_generics = Self::own_generics(k, a.name, Some(t.generics), reads)?;
            if self.reuse_mode {
                self.push_read(reads, Question::AssocGenerics(k, a.name), &mut reusable);
            }
            bounds_digest = bounds_digest.rotate_left(1) ^ digest("blaze-typeck assoc generics", &u64::from(own_generics));
            self.assoc_tys.push(AssocTy {
                def: SDef(d),
                own_generics,
                bounds_start: table_index(start - items)?,
                bounds_len: table_index(self.preds.len() - start)?,
                default,
            });
        }
        let item_bounds = Span::of(&self.preds, items)?;
        let assoc = Span::of(&self.assoc_tys, assoc)?;
        let f = t.flags;
        let mut flags = 0u16;
        for (b, s) in [
            (crate::world::TraitFlags::AUTO, STraitFlags::AUTO),
            (crate::world::TraitFlags::MARKER, STraitFlags::MARKER),
            (crate::world::TraitFlags::UNSAFE, STraitFlags::UNSAFE),
            (crate::world::TraitFlags::FUNDAMENTAL, STraitFlags::FUNDAMENTAL),
            (crate::world::TraitFlags::COINDUCTIVE, STraitFlags::COINDUCTIVE),
            (crate::world::TraitFlags::CONST, STraitFlags::CONST),
            (crate::world::TraitFlags::COHERENT, STraitFlags::COHERENT),
            (crate::world::TraitFlags::DROP_WITH, STraitFlags::COHERENT),
        ] {
            if f.has(b) {
                flags |= s;
            }
        }
        if matches!(
            t.lang,
            Some(
                LangItem::Copy
                    | LangItem::Drop
                    | LangItem::DropWith
                    | LangItem::Send
                    | LangItem::Sync
                    | LangItem::Sized
                    | LangItem::Unpin
                    | LangItem::Freeze
            )
        ) {
            flags |= STraitFlags::COHERENT;
        }
        // The rule's verdict (`crate::dyn_compat`), three ways: compatible, not (a refusal), or
        // a gap the world could not decide. A gap is no "not": it sets `DYN_UNDECIDED`, and a
        // solver goal that needs the verdict stops naming the trait (blaze-solve builtin.rs
        // `dyn_compatible`, rule 3) instead of answering No for every `dyn Tr + Send: Send`.
        // Record every `TraitDef` read directly from `dyn_compat::verdict_recording` so cached
        // replay can never drift from the verdict's BFS walk (for example, a trait with both
        // `Sized` and `Copy` supertraits like `core::sync::atomic::AtomicPrimitive` reads both
        // supertraits before returning `Not { member: None, rule: SizedSupertrait }`).
        let scratch = reads.alloc();
        let mut dyn_reads = crate::scratch_vec(scratch);
        let dyn_verdict = crate::dyn_compat::verdict_recording(reads, k, |tr| {
            if tr != k && !dyn_reads.contains(&tr) {
                with alloc = scratch { dyn_reads.push(tr); }
            }
        })?;
        // Only lang traits whose builtin proof descends through the
        // structural input. Never promote provisional trait information.
        if reads.structural_reads.is_some()
            && (t.generics != 1 || !matches!(t.lang, Some(LangItem::Copy | LangItem::Clone | LangItem::Sized
                | LangItem::Send | LangItem::Sync | LangItem::Unpin))
                || matches!(dyn_verdict, crate::dyn_compat::Verdict::Gap { .. }))
        {
            reads.structural_reads = None;
        }
        match dyn_verdict {
            crate::dyn_compat::Verdict::Compatible => flags |= STraitFlags::DYN_COMPATIBLE,
            crate::dyn_compat::Verdict::Gap { .. } => {
                flags |= STraitFlags::DYN_UNDECIDED;
                reusable = false;
            }
            crate::dyn_compat::Verdict::Not { .. } => {}
        }
        // The same verdict and ordered inputs identify a row in either cache mode.
        let mut dyn_digest = u64::from(flags);
        for &tr in dyn_reads.iter() {
            let question = Question::TraitDef(tr);
            let tr_digest = reads.digest(question)?;
            dyn_digest = dyn_digest.rotate_left(1) ^ digest("blaze-typeck trait dyn super", &tr_digest);
            if self.reuse_mode && reusable {
                self.cached_reads.push((question, tr_digest));
            }
        }
        let lang = match t.lang.and_then(solver_lang) {
            Some(l) => Some(l),
            None => {
                let mut found = None;
                let candidates: &[(LangItem, Lang)] = match t.generics {
                    1 => &[
                        (LangItem::TryAsDyn, Lang::TryAsDyn),
                        (LangItem::Eq, Lang::Eq),
                        (LangItem::Hash, Lang::Hash),
                        (LangItem::FmtDebug, Lang::Debug),
                    ],
                    2 => &[(LangItem::PartialEq, Lang::PartialEq)],
                    _ => &[],
                };
                for &(li, sl) in candidates {
                    let hit = reads.lang_item(li)? == Some(k);
                    if self.reuse_mode {
                        self.push_read(reads, Question::Lang(li), &mut reusable);
                    }
                    if hit {
                        found = Some(sl);
                        break;
                    }
                }
                found
            }
        };
        if reads.hole_count() > holes_before {
            reusable = false;
        }
        let row_reads = if self.reuse_mode { Span::of(&self.cached_reads, reads_start)? } else { Span::default() };
        let row = TraitRow {
            flags: STraitFlags(flags),
            generics: t.generics,
            lang,
            supers,
            assoc,
            item_bounds,
            por: self.portable_prefix()?,
            digest: digest("blaze-typeck trait", &reads.digest(q)?)
                ^ digest("blaze-typeck trait dyn compat", &dyn_digest)
                ^ digest("blaze-typeck trait item bounds", &bounds_digest)
                ^ digest("blaze-typeck trait lang", &lang.map_or(u32::MAX, |l| lang_row(l).1)),
            reads: row_reads,
            touched_gen: Cell::new(self.body_gen),
            reusable,
        };
        self.traits.insert(k.0, row);
        if self.reuse_mode {
            self.round_added.push((AddedKey::Trait(k.0), reusable));
        }
        Ok(())
    }

    fn fill_impl<W: World>(&mut self, k: ItemKey, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let holes_before = reads.hole_count();
        let reads_start = self.cached_reads.len();
        let mut reusable = self.reuse_mode && !is_inner_def(k.0);
        let q = Question::ImplHeader(k);
        let Some(h) = reads.impl_header(k)? else { return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()) };
        let Some(trait_) = h.trait_ else { return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()) };
        if is_inner_def(trait_.0) {
            reusable = false;
        }
        if self.reuse_mode {
            self.push_read(reads, q, &mut reusable);
            // `Reads::impl_header` checks trait arity via `reads.trait_def(trait_)`.
            self.push_read(reads, Question::TraitDef(trait_), &mut reusable);
        }
        let wc = reads.predicates(k)?;
        if self.reuse_mode {
            self.push_read(reads, Question::Predicates(k), &mut reusable);
        }
        let c = self.table(q, h.types);
        // The trait's arguments, self first: a list of its own. Preserve `'static` slots from the
        // impl's head regions so `impl From<&'static str> for T` never satisfies `for<'s> From<&'s str>`.
        let columns = crate::regions::HeaderRegions::read(&h)?;
        let mut scope = RegionScope { path: BinderPath::new(0, self.alloc), clause_vars: 0, used_clause: false, params: 0 };
        let rest = h.types.list(h.trait_args.list())?;
        self.impl_arg_scratch.clear();
        self.impl_arg_scratch.reserve(rest.len().min(INITIAL_ARGS) + 1);
        for (idx, p) in core::iter::once(h.self_ty).chain(rest.iter().copied()).enumerate() {
            let idx = table_index(idx)?;
            let st = match &columns {
                Some(cols) if cols.repeats_self(idx, p)? => *self.impl_arg_scratch.first().ok_or(
                    CheckError::Malformed(Malformed::RegionColumn { root: h.self_ty, why: RegionColumnWhy::Unbalanced }),
                )?,
                Some(cols) => self.ty_with_regions(c, p, cols.slots(idx)?, cols.arity, &mut scope)?,
                None => self.ty(c, p)?,
            };
            self.impl_arg_scratch.push(st);
        }
        let args = SList { start: table_index(self.lists.len())?, len: table_index(self.impl_arg_scratch.len())? };
        self.lists.extend_from_slice(&self.impl_arg_scratch);
        let assoc = self.impl_assoc.len();
        for &(name, v) in h.assoc_types {
            let d = assoc_def(trait_, name);
            self.record_name(d, trait_, name);
            let value = self.ty(c, v)?;
            // An impl's `type Out<X> = ..;` has the parameters its trait declares for `Out`
            // (the value is over the impl's generics, then those): the count is the trait's.
            let own_generics = Self::own_generics(trait_, name, None, reads)?;
            if self.reuse_mode {
                self.push_read(reads, Question::AssocGenerics(trait_, name), &mut reusable);
            }
            self.impl_assoc.push(ImplAssoc { trait_item: SDef(d), value, own_generics, is_default: false });
        }
        let assoc = Span::of(&self.impl_assoc, assoc)?;
        let wcc = self.table(Question::Predicates(k), wc.types);
        let wheres = self.preds.len();
        let where_bounds = self.clauses_with_regions(wc.clauses, wc.regions, wcc, &mut scope.params)?;
        // The solver allocates a region prefix, followed by the type/const
        // parameters numbered by the portable type table.
        let generics = h.generics.checked_add(scope.params)
            .filter(|&n| n <= blaze_solve::canon::MAX_VARS)
            .ok_or(CheckError::Limit(Limit::Table))?;
        let wheres = Span::of(&self.preds, wheres)?;
        let where_bounds_start = if where_bounds.len == 0 {
            u32::MAX
        } else {
            if where_bounds.len != wheres.len {
                return Err(CheckError::Malformed(Malformed::RegionColumn {
                    root: h.self_ty, why: RegionColumnWhy::Unbalanced,
                }).into());
            }
            // The checked column end is strictly greater than this nonempty span's start.
            where_bounds.start
        };
        for c in wc.clauses {
            if let PClause::Const { cond, .. } = *c {
                self.conditions.push((cond.0, trait_.0));
                reusable = false;
            }
        }
        if reads.hole_count() > holes_before {
            reusable = false;
        }
        let row_reads = if self.reuse_mode { Span::of(&self.cached_reads, reads_start)? } else { Span::default() };
        let row = ImplRow {
            generics,
            polarity: h.polarity,
            trait_: SDef(trait_.0),
            args,
            wheres,
            where_bounds_start,
            assoc,
            por: self.portable_prefix()?,
            digest: digest("blaze-typeck impl", &reads.digest(q)?) ^ digest("blaze-typeck impl where", &reads.digest(Question::Predicates(k))?),
            reads: row_reads,
            touched_gen: Cell::new(self.body_gen),
        };
        self.headers.insert(k.0, row);
        if self.reuse_mode {
            self.round_added.push((AddedKey::Header(k.0), reusable));
        }
        Ok(())
    }

    fn fill_adt_always_sized<W: World>(&mut self, k: ItemKey, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let holes_before = reads.hole_count();
        let reads_start = self.cached_reads.len();
        let mut reusable = self.reuse_mode && !is_inner_def(k.0);
        let always_sized = reads.adt_header(k)?.is_some_and(|h| h.always_sized);
        if self.reuse_mode {
            self.push_read(reads, Question::AdtHeader(k), &mut reusable);
        }
        reusable &= reads.hole_count() == holes_before;
        let row_reads = if self.reuse_mode { Span::of(&self.cached_reads, reads_start)? } else { Span::default() };
        self.adt_always_sized.insert(
            k.0,
            AdtAlwaysSizedRow { always_sized, reads: row_reads, touched_gen: Cell::new(self.body_gen) },
        );
        if self.reuse_mode {
            self.round_added.push((AddedKey::AdtAlwaysSized(k.0), reusable));
        }
        Ok(())
    }

    fn fill_adt<W: World>(&mut self, k: ItemKey, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let holes_before = reads.hole_count();
        let reads_start = self.cached_reads.len();
        let mut reusable = self.reuse_mode && !is_inner_def(k.0);
        let q = Question::Adt(k);
        let Some(a) = reads.adt(k)? else { return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()) };
        if self.reuse_mode {
            self.push_read(reads, q, &mut reusable);
        }
        let wc = reads.predicates(k)?;
        if self.reuse_mode {
            self.push_read(reads, Question::Predicates(k), &mut reusable);
        }
        let mut flags = match a.kind {
            AdtKind::Struct => AdtFlags::STRUCT,
            AdtKind::Enum => {
                if a.variants.iter().all(|v| v.ctor == crate::world::CtorKind::Unit) {
                    AdtFlags::ENUM | AdtFlags::UNIT_ENUM
                } else {
                    AdtFlags::ENUM
                }
            }
            AdtKind::Union => AdtFlags::UNION,
        };
        for (l, f) in [
            (LangItem::OwnedBox, AdtFlags::BOX),
            (LangItem::PhantomData, AdtFlags::PHANTOM_DATA),
            (LangItem::ManuallyDrop, AdtFlags::MANUALLY_DROP),
        ] {
            let is_lang = reads.lang_item(l)? == Some(k);
            if self.reuse_mode {
                self.push_read(reads, Question::Lang(l), &mut reusable);
            }
            if is_lang {
                flags |= f;
            }
        }
        let drop_lang = reads.lang_item(LangItem::Drop)?;
        if self.reuse_mode {
            self.push_read(reads, Question::Lang(LangItem::Drop), &mut reusable);
        }
        if let Some(drop) = drop_lang {
            let drop_impls = reads.impls_of(drop, Shape::Adt(k))?;
            if self.reuse_mode {
                self.push_read(reads, Question::ImplsOf(drop, Shape::Adt(k)), &mut reusable);
            }
            if !drop_impls.is_empty() {
                flags |= AdtFlags::HAS_DROP;
            }
        }
        let c = self.table(q, a.types);
        let fields = self.fields.len();
        let variants = self.variants.len();
        for v in a.variants {
            let at = table_index(self.fields.len() - fields)?;
            let start = v.fields.start;
            let len = v.fields.len;
            let variant_fields = start.checked_add(len)
                .and_then(|end| a.fields.get(crate::u32_to_usize(start)..crate::u32_to_usize(end)))
                .ok_or(CheckError::Malformed(Malformed::List { column: "adt.fields", start, len }))?;
            for f in variant_fields {
                let ty = self.ty(c, f.ty)?;
                self.fields.push(ty);
            }
            self.variants.push((at, v.fields.len));
        }
        let sized_tail = match (a.kind, a.variants) {
            (AdtKind::Struct, [v]) if v.fields.len > 0 => {
                self.fields.last().copied()
            }
            (AdtKind::Struct | AdtKind::Enum | AdtKind::Union, _) => None,
        };
        // Read `attrs` for every ADT: enum discriminants, Blaze-edition `AUTO_COPY_PUB` /
        // `AUTO_STRUCTURAL_PUB` / `NO_AUTO_*`, and `#[blaze::immovable]` (`AdtFlags::IMMOVABLE`).
        let mut auto_pub_bits = 0u32;
        let attrs = reads.attrs(k)?;
        if self.reuse_mode {
            self.push_read(reads, Question::Attrs(k), &mut reusable);
        }
        if attrs.is_immovable() {
            flags |= AdtFlags::IMMOVABLE;
        }
        let discr = match a.kind {
            AdtKind::Enum => match attrs.discr() {
                crate::world::DiscrRepr::Unread => blaze_solve::facts::Discr::Unread,
                crate::world::DiscrRepr::Int(i) => blaze_solve::facts::Discr::Int(int(i)),
                crate::world::DiscrRepr::Uint(u) => blaze_solve::facts::Discr::Uint(uint(u)),
            },
            AdtKind::Struct => {
                if attrs.0 & crate::world::TypeAttrs::AUTO_COPY_PUB != 0 && !attrs.is_immovable() {
                    flags |= AdtFlags::AUTO_COPY_PUB;
                    auto_pub_bits |= AdtFlags::AUTO_COPY_PUB;
                }
                if attrs.0 & crate::world::TypeAttrs::AUTO_STRUCTURAL_PUB != 0 {
                    flags |= AdtFlags::AUTO_STRUCTURAL_PUB;
                    auto_pub_bits |= AdtFlags::AUTO_STRUCTURAL_PUB;
                }
                for (ta, af) in [
                    (crate::world::TypeAttrs::NO_AUTO_DEBUG, AdtFlags::NO_AUTO_DEBUG),
                    (crate::world::TypeAttrs::NO_AUTO_PARTIAL_EQ, AdtFlags::NO_AUTO_PARTIAL_EQ),
                    (crate::world::TypeAttrs::NO_AUTO_EQ, AdtFlags::NO_AUTO_EQ),
                    (crate::world::TypeAttrs::NO_AUTO_HASH, AdtFlags::NO_AUTO_HASH),
                    (crate::world::TypeAttrs::NO_AUTO_CLONE, AdtFlags::NO_AUTO_CLONE),
                    (crate::world::TypeAttrs::NO_AUTO_COPY, AdtFlags::NO_AUTO_COPY),
                ] {
                    if attrs.0 & ta != 0 {
                        flags |= af;
                        auto_pub_bits |= af;
                    }
                }
                blaze_solve::facts::Discr::Unread
            }
            AdtKind::Union => blaze_solve::facts::Discr::Unread,
        };
        let fields = Span::of(&self.fields, fields)?;
        let variants = Span::of(&self.variants, variants)?;
        let wcc = self.table(Question::Predicates(k), wc.types);
        let wheres = self.preds.len();
        self.clauses(wc.clauses, wcc)?;
        let wheres = Span::of(&self.preds, wheres)?;
        if reads.hole_count() > holes_before {
            reusable = false;
        }
        let row_reads = if self.reuse_mode { Span::of(&self.cached_reads, reads_start)? } else { Span::default() };
        let row = AdtRow {
            flags: AdtFlags(flags),
            generics: a.generics,
            fields,
            variants,
            sized_tail,
            discr,
            wheres,
            por: self.portable_prefix()?,
            digest: digest("blaze-typeck adt", &reads.digest(q)?)
                ^ digest("blaze-typeck adt where", &reads.digest(Question::Predicates(k))?)
                ^ digest("blaze-typeck adt discr", &discr_code(discr))
                ^ digest("blaze-typeck adt auto_copy_pub", &auto_pub_bits),
            reads: row_reads,
            touched_gen: Cell::new(self.body_gen),
        };
        self.adts.insert(k.0, row);
        if self.reuse_mode {
            self.round_added.push((AddedKey::Adt(k.0), reusable));
        }
        Ok(())
    }

    fn fill_sig<W: World>(&mut self, k: ItemKey, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let holes_before = reads.hole_count();
        let reads_start = self.cached_reads.len();
        let mut reusable = self.reuse_mode && !is_inner_def(k.0) && k != self.reuse_owner;
        let q = Question::FnSig(k);
        let Some(s) = reads.fn_sig(k)? else { return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()) };
        if self.reuse_mode {
            self.push_read(reads, q, &mut reusable);
        }
        let c = self.table(q, s.types);
        let len = table_index(s.inputs.len())?
            .checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
        let mut terms = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            terms.reserve_exact(crate::u32_to_usize(len).min(INITIAL_ARGS));
            for &p in s.inputs {
                terms.push(self.ty(c, p)?);
            }
            terms.push(self.ty(c, s.output)?);
        }
        let at = table_index(self.lists.len())?;
        self.lists.extend_from_slice(&terms);
        let io = SList { start: at, len };
        // `FnSig::is_fn_trait_compatible` reads the safety and the ABI from the header.
        let mut flags = 0;
        if s.header.safety == crate::ids::Safety::Unsafe {
            flags |= FnSigDef::UNSAFE;
        }
        if s.header.abi != crate::ids::Abi::Rust || s.header.c_variadic {
            flags |= FnSigDef::NOT_FN_ABI;
        }
        if reads.hole_count() > holes_before {
            reusable = false;
        }
        let row_reads = if self.reuse_mode { Span::of(&self.cached_reads, reads_start)? } else { Span::default() };
        let row = SigRow {
            generics: s.parent_count.checked_add(s.own_count).ok_or(CheckError::Limit(Limit::Table))?,
            flags,
            io,
            por: self.portable_prefix()?,
            digest: digest("blaze-typeck sig", &reads.digest(q)?),
            reads: row_reads,
            touched_gen: Cell::new(self.body_gen),
        };
        self.sigs.insert(k.0, row);
        if self.reuse_mode {
            self.round_added.push((AddedKey::Sig(k.0), reusable));
        }
        Ok(())
    }

    fn fill_assoc<W: World>(&mut self, d: u128, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let holes_before = reads.hole_count();
        // An associated type the cache named by `assoc_def`: its trait's generics.
        if let Some(&(trait_, _)) = self.names.get(&d) {
            if let Some(existing) = self.traits.get(&trait_.0) {
                self.touch_row(&existing.touched_gen, existing.reads);
            } else {
                self.fill_trait(trait_, reads)?;
            }
            let (generics, own_generics, row_reads, trait_reusable) = match self.traits.get(&trait_.0) {
                Some(t) => {
                    let assoc = t.assoc.get(&self.assoc_tys).ok_or(CheckError::Limit(Limit::Table))?;
                    let own = assoc.iter().find(|a| a.def == SDef(d)).map_or(0, |a| a.own_generics);
                    (t.generics, own, t.reads, t.reusable)
                }
                None => return Err(CheckError::Malformed(Malformed::NoRecord(Question::TraitDef(trait_))).into()),
            };
            // The count is part of what the associated type is: two traits' types never
            // share `d`, but one type whose count changed is another answer.
            let digest = digest("blaze-typeck assoc", &ItemKey(d))
                ^ digest("blaze-typeck assoc parent generics", &u64::from(generics))
                ^ digest("blaze-typeck assoc own generics", &u64::from(own_generics));
            let reusable = self.reuse_mode && trait_reusable && !is_inner_def(trait_.0) && reads.hole_count() == holes_before;
            self.assoc.insert(
                d,
                AssocRow {
                    def: AssocDef {
                        container: SDef(trait_.0),
                        trait_: Some(SDef(trait_.0)),
                        kind: AssocKind::Type,
                        parent_generics: generics,
                        own_generics,
                        digest,
                    },
                    reads: row_reads,
                    touched_gen: Cell::new(self.body_gen),
                },
            );
            if self.reuse_mode {
                self.round_added.push((AddedKey::Assoc(d), reusable));
            }
            return Ok(());
        }
        let reads_start = self.cached_reads.len();
        let mut reusable = self.reuse_mode && !is_inner_def(d);
        let q = Question::AssocParent(ItemKey(d));
        let Some(p) = reads.assoc_parent(ItemKey(d))? else {
            return Err(CheckError::Malformed(Malformed::NoRecord(q)).into());
        };
        if is_inner_def(p.container.0) {
            reusable = false;
        }
        if self.reuse_mode {
            self.push_read(reads, q, &mut reusable);
        }
        let (trait_, generics) = match reads.trait_def(p.container)? {
            Some(t) => {
                if self.reuse_mode {
                    self.push_read(reads, Question::TraitDef(p.container), &mut reusable);
                }
                (Some(SDef(p.container.0)), t.generics)
            }
            None => {
                if self.reuse_mode {
                    self.push_read(reads, Question::TraitDef(p.container), &mut reusable);
                }
                match reads.impl_header(p.container)? {
                    Some(h) => {
                        if self.reuse_mode {
                            self.push_read(reads, Question::ImplHeader(p.container), &mut reusable);
                            if let Some(t) = h.trait_ {
                                if is_inner_def(t.0) {
                                    reusable = false;
                                }
                                self.push_read(reads, Question::TraitDef(t), &mut reusable);
                            }
                        }
                        (h.trait_.map(|t| SDef(t.0)), h.generics)
                    }
                    None => return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()),
                }
            }
        };
        let kind = match p.kind {
            crate::world::AssocKind::Fn { .. } => AssocKind::Fn,
            crate::world::AssocKind::Const => AssocKind::Const,
            crate::world::AssocKind::Type => AssocKind::Type,
        };
        // A trait's associated type named by its own item: its own parameters as the world
        // counts them. A fn's own generics are its signature's, not filed here.
        let own_generics = match (kind, trait_) {
            (AssocKind::Type, Some(t)) if t == SDef(p.container.0) => {
                let own = Self::own_generics(p.container, p.name, Some(generics), reads)?;
                if self.reuse_mode {
                    self.push_read(reads, Question::AssocGenerics(p.container, p.name), &mut reusable);
                }
                own
            }
            (AssocKind::Fn | AssocKind::Const | AssocKind::Type, _) => 0,
        };
        if reads.hole_count() > holes_before {
            reusable = false;
        }
        let row_reads = if self.reuse_mode { Span::of(&self.cached_reads, reads_start)? } else { Span::default() };
        let digest = digest("blaze-typeck assoc parent", &p) ^ digest("blaze-typeck assoc own generics", &u64::from(own_generics));
        self.assoc.insert(
            d,
            AssocRow {
                def: AssocDef { container: SDef(p.container.0), trait_, kind, parent_generics: generics, own_generics, digest },
                reads: row_reads,
                touched_gen: Cell::new(self.body_gen),
            },
        );
        if self.reuse_mode {
            self.round_added.push((AddedKey::Assoc(d), reusable));
        }
        Ok(())
    }

    fn fill_opaque<W: World>(&mut self, k: ItemKey, reads: &mut Reads<'_, '_, W>) -> Result<(), Stop> {
        let q = Question::Opaque(k);
        let hidden = reads.opaque_hidden(k)?;
        let bounds = reads.predicates(k)?;
        // The hidden type's term. A closure or an async block in it, at its root
        // (`fn f() -> impl Fn(u8) -> u8 { |x| x }`, an `async fn`) or below it
        // (`Map<Filter<Enumerate<..>, {closure#0}>, {closure#1}>`, blaze-mem's `Slab::iter_mut`),
        // is made from its owner's facts first ([`Self::body_terms`]); the rest is converted
        // around them. Each one's question is folded into the digest below (rule 21).
        let mut bodies: blaze_hash::IndexSet<Question, Alloc<'a>> = blaze_hash::IndexSet::new_in(self.alloc);
        let hidden_ty = match hidden {
            Some(h) => {
                let c = self.table(q, h.types);
                self.body_terms(q, h, &mut bodies, reads)?;
                Some(self.ty(c, h.ty)?)
            }
            None => None,
        };
        let bc = self.table(Question::Predicates(k), bounds.types);
        let start = self.preds.len();
        self.clauses(bounds.clauses, bc)?;
        // Each written bound with its trait's supertraits, transitively (`impl FnMut(u8) -> u16`
        // is filed as `Opaque: FnMut<(u8,)>` and `<Opaque as FnOnce<(u8,)>>::Output == u16`,
        // and `FnMut<Args>: FnOnce<Args>`): the solver reads a rigid alias's bounds as they are
        // given (blaze-solve alias.rs `push_alias_bounds`), as for an associated type's item
        // bounds (`item_bounds::elaborate_item_bounds`). The Reference, "Traits",
        // "Supertraits": "anywhere a generic or trait object is bounded by a trait, it has
        // access to the associated items of its supertraits".
        let supers_read = self.elaborate_item_bounds(start, reads)?;
        let mut d = digest("blaze-typeck opaque bounds", &reads.digest(Question::Predicates(k))?);
        d ^= digest("blaze-typeck opaque bound supertraits", &supers_read);
        if hidden.is_some() {
            d ^= digest("blaze-typeck opaque hidden", &reads.digest(q)?);
            // Fold the ordered question identities with their answers. Two
            // equal body digests must not cancel each other.
            let mut nested = StableHasher::new("blaze-typeck opaque hidden bodies");
            for &bq in bodies.iter() {
                let (tag, owner, ordinal) = if let Question::Coroutine(owner, ordinal) = bq {
                    (0, owner, ordinal)
                } else if let Question::Closure(owner, ordinal) = bq {
                    (1, owner, ordinal)
                } else {
                    return Err(CheckError::Malformed(Malformed::NoRecord(bq)).into());
                };
                nested.tag(tag);
                nested.u128(owner.0);
                nested.u32(ordinal);
                nested.u64(reads.digest(bq)?);
            }
            d ^= nested.finish();
        }
        let row = OpaqueRow { bounds: Span::of(&self.preds, start)?, hidden: hidden_ty, por: self.portable_prefix()?, digest: d };
        self.opaques.insert(k.0, row);
        Ok(())
    }

    /// Puts in the memo the term of every closure and async block that `h` (opaque `q`'s
    /// hidden type) reaches, made from its owner's facts, so `ty` takes it and
    /// never `convert`s it (which refuses a body's type in a record). Each one's question is
    /// pushed to `bodies` once, for the opaque's digest. Children reached through another
    /// record's signature, output or interior precede their parents too.
    fn body_terms<'w, W: World>(
        &mut self,
        q: Question,
        h: crate::world::Hidden<'w>,
        bodies: &mut blaze_hash::IndexSet<Question, Alloc<'a>>,
        reads: &mut Reads<'w, '_, W>,
    ) -> Result<(), Stop> {
        let mut ordered = crate::scratch_vec(self.alloc);
        with alloc = self.alloc { super::hidden_body_nodes(q, h, reads, &mut ordered)?; }
        for &(q, h) in ordered.iter() {
            let c = self.table(q, h.types);
            let n = h.ty.0;
            let (which, owner, ordinal, args) = match h.types.node(h.ty)? {
                PNode::Closure { owner, ordinal, args } => (BodyTy::Closure, owner, ordinal, args),
                PNode::Coroutine { owner, ordinal, args } => (BodyTy::Coroutine, owner, ordinal, args),
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..)
                | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
                | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Future(..) | PNode::Param(_)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(_) | PNode::Foreign(_) => return Err(CheckError::Malformed(Malformed::NoRecord(q)).into()),
            };
            let (t, bq, def) = match which {
                BodyTy::Closure => (
                    self.closure_term(c, owner, ordinal, args, reads)?,
                    Question::Closure(owner, ordinal),
                    crate::coroutine_id::closure_of_def(owner, ordinal),
                ),
                BodyTy::Coroutine => (
                    self.coroutine_term(c, owner, ordinal, args, reads)?,
                    Question::Coroutine(owner, ordinal),
                    crate::coroutine_id::coroutine_def(owner, ordinal),
                ),
            };
            self.hidden_bodies.insert(def, HiddenBody { owner, ordinal, args: args.len });
            self.memo.insert((c.tab, n), t);
            bodies.insert(bq);
        }
        Ok(())
    }

    /// Refuses by name `args` (of a closure or async block in the hidden type or its records)
    /// unless they are its owner's type and const parameters in declaration order: writeback writes
    /// them so, the parameters the owner's facts are in, so no substitution is made.
    fn owner_identity(hc: Conv<'_>, args: crate::ids::List, what: &'static str) -> Result<(), Stop> {
        for (index, &p) in hc.t.list(args)?.iter().enumerate() {
            if !matches!(hc.t.node(p)?, PNode::Param(j) | PNode::ConstParam(j) if crate::u32_to_usize(j) == index) {
                return Err(CheckError::Unported(what).into());
            }
        }
        Ok(())
    }

    /// An async block in an opaque's hidden type (an `async fn`'s is its root block's future by
    /// identity, `PNode::Coroutine`, writeback): the solver's `Coroutine(coroutine_def(owner,
    /// ordinal), [output, interior, owner arguments..])` from the owner's facts.
    fn coroutine_term<W: World>(
        &mut self,
        hc: Conv<'_>,
        owner: ItemKey,
        ordinal: u32,
        args: crate::ids::List,
        reads: &mut Reads<'_, '_, W>,
    ) -> Result<STy, Stop> {
        Self::owner_identity(hc, args, "an opaque's hidden coroutine at arguments other than its owner's own")?;
        let len = args.len.checked_add(2).ok_or(CheckError::Limit(Limit::Table))?;
        let cq = Question::Coroutine(owner, ordinal);
        let Some(facts) = reads.coroutine(owner, ordinal)? else {
            return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(cq)).into());
        };
        let c = self.table(cq, facts.types);
        let o = self.ty(c, facts.output)?;
        let i = self.ty(c, facts.interior)?;
        let mut owner_args = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            owner_args.reserve_exact(crate::u32_to_usize(args.len).min(INITIAL_ARGS));
            for &p in hc.t.list(args)? {
                owner_args.push(self.ty(hc, p)?);
            }
        }
        let start = table_index(self.lists.len())?;
        self.lists.push(o);
        self.lists.push(i);
        self.lists.extend_from_slice(&owner_args);
        let t = STy(table_index(self.nodes.len())?);
        self.nodes.push(K::Coroutine(SDef(crate::coroutine_id::coroutine_def(owner, ordinal)), SList { start, len }));
        Ok(t)
    }

    /// A closure of the defining body in an opaque's hidden type: the term a body makes for it
    /// (infer/mod.rs `TyView::ClosureOf`): def from its identity, args `[owner args.., kind,
    /// rust-call sig, environment]` from the owner's check (`Question::Closure`).
    /// `hc` is the hidden type's table, opened.
    fn closure_term<W: World>(
        &mut self,
        hc: Conv<'_>,
        owner: ItemKey,
        ordinal: u32,
        args: crate::ids::List,
        reads: &mut Reads<'_, '_, W>,
    ) -> Result<STy, Stop> {
        Self::owner_identity(hc, args, "an opaque's hidden closure at arguments other than its owner's own")?;
        let cq = Question::Closure(owner, ordinal);
        let Some((facts, upvars)) = reads.closure(owner, ordinal)? else {
            return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(cq)).into());
        };
        let len = args.len.checked_add(3).ok_or(CheckError::Limit(Limit::Table))?;
        let arguments = hc.t.list(args)?;
        let mut all = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            all.reserve_exact(arguments.len().min(INITIAL_ARGS) + 3);
            for &p in arguments {
                all.push(self.ty(hc, p)?);
            }
        }
        // The kind: the solver's `CLOSURE_FN*` value as a `usize` constant.
        let kind = match facts.kind {
            crate::ty::ClosureKind::Fn => blaze_solve::term::CLOSURE_FN,
            crate::ty::ClosureKind::FnMut => blaze_solve::term::CLOSURE_FN_MUT,
            crate::ty::ClosureKind::FnOnce => blaze_solve::term::CLOSURE_FN_ONCE,
        };
        let k = STy(table_index(self.nodes.len())?);
        self.nodes.push(K::ConstValue(blaze_solve::term::ValTy::Uint(uint(UintTy::Usize)), u128::from(kind)));
        with alloc = self.alloc { all.push(k); }
        // The rust-call signature (`rust_call_sig`): `fn((inputs..,)) -> output`.
        let fc = self.table(cq, facts.types);
        let PNode::FnPtr(io, _) = facts.types.node(facts.sig).map_err(Stop::from)? else {
            return Err(CheckError::Malformed(Malformed::NoRecord(cq)).into());
        };
        let Some((&output, inputs)) = facts.types.list(io)?.split_last() else {
            return Err(CheckError::Malformed(Malformed::NoRecord(cq)).into());
        };
        let mut ins = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            ins.reserve_exact(inputs.len().min(INITIAL_ARGS));
            for &p in inputs {
                ins.push(self.ty(fc, p)?);
            }
        }
        let out = self.ty(fc, output)?;
        let start = table_index(self.lists.len())?;
        self.lists.extend_from_slice(&ins);
        let tupled = STy(table_index(self.nodes.len())?);
        self.nodes.push(K::Tuple(SList { start, len: table_index(inputs.len())? }));
        let start = table_index(self.lists.len())?;
        self.lists.push(tupled);
        self.lists.push(out);
        let sig = STy(table_index(self.nodes.len())?);
        self.nodes.push(K::FnPtr(SList { start, len: 2 }, blaze_solve::term::FnPtrHeader::RUST));
        with alloc = self.alloc { all.push(sig); }
        let def = SDef(crate::coroutine_id::closure_of_def(owner, ordinal));
        let env = match upvars {
            Some(p) => self.ty(fc, p)?,
            None => {
                let env = STy(table_index(self.nodes.len())?);
                self.nodes.push(K::Foreign(def));
                env
            }
        };
        with alloc = self.alloc { all.push(env); }
        let start = table_index(self.lists.len())?;
        self.lists.extend_from_slice(&all);
        let t = STy(table_index(self.nodes.len())?);
        self.nodes.push(K::Closure(def, SList { start, len }));
        Ok(t)
    }

    fn portable(&self, p: Por) -> Portable<'_> {
        // Por is created by portable_prefix. A rollback evicts every row
        // referencing the truncated part of either column.
        Portable {
            nodes: self.nodes.get(..crate::u32_to_usize(p.nodes)).unwrap_or_default(),
            lists: self.lists.get(..crate::u32_to_usize(p.lists)).unwrap_or_default(),
        }
    }

    fn fetch_portable(&self, p: Por) -> Fetch<Portable<'_>> {
        let table = self.portable(p);
        if table.nodes.len() != crate::u32_to_usize(p.nodes) || table.lists.len() != crate::u32_to_usize(p.lists) {
            return Err(Missing);
        }
        Ok(table)
    }

    /// Prefilters `bucket` (from `reads.impls_of(trait_, shape)`) against `goal_args` using
    /// SIMD fingerprint columns (`blaze_solve::prefilter`), appending surviving impl keys in
    /// bucket order into `out`.
    ///
    /// - Reuses solver-filled fingerprint columns when already cached (zero extra reads).
    /// - Keeps direct scan for small buckets (`<= 16` impls).
    /// - For larger uncached buckets (`> 16`), builds and caches header-only fingerprint columns
    ///   via `reads.impl_header` (never touching `reads.predicates`).
    pub(crate) fn prefilter_impls<W: World>(
        &mut self,
        trait_: ItemKey,
        shape: Shape,
        bucket: &[ItemKey],
        terms: &crate::infer::Terms<'_>,
        goal_args: SList,
        reads: &mut Reads<'_, '_, W>,
        out: &mut blaze_own::cap::Vec<ItemKey>,
        out_alloc: Alloc<'_>,
    ) -> Result<(), crate::instance::ResolveError> {
        self.bind_scope(reads);
        if bucket.is_empty() {
            return Ok(());
        }
        #[cfg(test)]
        let first_only = self.first_impl_only;
        #[cfg(not(test))]
        let first_only = false;
        // A wide bucket needs fingerprints even if fulfillment never asked for it.
        // Populate the same stretch-owned columns the solver uses, with their read log.
        let wide = bucket.len() > crate::machine::NAME_HASH_THRESHOLD;
        // Dynamic(Some(ItemKey(0))) aliases the solver's no-principal
        // sentinel. Never ask for a different bucket on a lossy conversion.
        let solver_shape = sshape(shape).filter(|&s| !first_only && self::shape(s) == shape);
        if let Some(s) = solver_shape.filter(|_| self.reuse_mode && wide) {
            self.fill(SQ::Impls(SDef(trait_.0), s), reads)?;
        }
        if let Some(r) = solver_shape.and_then(|ss| self.impls.get(&(trait_.0, ss))) {
            let impls = r.span.get(&self.impl_defs).ok_or(CheckError::Limit(Limit::Table))?;
            // World guarantees stable answers within a recorder. Across
            // recorders only an immutable scope proves identical membership,
            // ordering and headers. The first recorder's direct reads are
            // absent from the replay log until a later body generation.
            let run = reads.run_id();
            let same_run = run != 0 && r.recorded_by.get() == run;
            let same_bucket = impls.len() == bucket.len()
                && (same_run || (self.reuse_mode && r.touched_gen.get() != self.body_gen
                    && r.scope.is_some() && r.scope.map(u128::from_ne_bytes) == reads.impl_scope_fingerprint()
                    && impls.iter().zip(bucket).all(|(d, k)| d.0 == k.0)));
            if let Some(columns) = bucket_columns(&self.impl_columns, r.at, r.stride, impls.len()).filter(|_| same_bucket) {
                self.touch_row(&r.touched_gen, r.reads);
                r.recorded_by.set(run);
                let goal_fp = prefilter::fingerprint_goal(terms, goal_args);
                r.index.filter(&goal_fp, columns, &mut self.survivor_scratch, self.alloc)?;
                for &idx in self.survivor_scratch.iter() {
                    let imp = impls.get(crate::u32_to_usize(idx))
                        .ok_or(CheckError::Malformed(Malformed::NoRecord(Question::ImplsOf(trait_, shape))))?;
                    with alloc = out_alloc { out.try_push(ItemKey(imp.0)).map_err(|r| crate::error::table_alloc(r.why))?; }
                }
                return Ok(());
            }
        }
        if !wide {
            with alloc = out_alloc { out.try_extend_from_slice(bucket).map_err(crate::error::table_alloc)?; }
            return Ok(());
        }
        // These columns have no replay log, so even a second recorder over
        // the same world must rebuild them through its own read seam.
        let run = reads.run_id();
        if run == 0 || self.header_run != run {
            self.clear_header_columns();
            self.header_run = run;
        }
        if !self.header_cols.contains_key(&(trait_, shape)) {
            let def_start = self.header_impl_defs.len();
            self.fp_scratch.clear();
            for &imp in bucket {
                let q = Question::ImplHeader(imp);
                let Some(h) = reads.impl_header(imp)? else {
                    return Err(crate::instance::ResolveError::Missing(q));
                };
                if h.trait_ != Some(trait_) || h.polarity != crate::world::ImplPolarity::Positive {
                    continue;
                }
                let fp = fingerprint_portable_impl(h.types, h.self_ty, h.trait_args.list());
                self.header_impl_defs.try_push(imp).map_err(|r| crate::error::table_alloc(r.why))?;
                self.fp_scratch.try_push(fp).map_err(|r| crate::error::table_alloc(r.why))?;
            }
            let (span, at, stride) = append_columns(
                &mut self.header_columns, &mut self.col_scratch, &self.fp_scratch, def_start,
            )?;
            self.header_cols.insert((trait_, shape), (span, at, stride, BucketIndex::default()));
        }
        if let Some((span, at, stride, index)) = self.header_cols.get(&(trait_, shape)) {
            let impls = span.get(&self.header_impl_defs).ok_or(CheckError::Limit(Limit::Table))?;
            if let Some(columns) = bucket_columns(&self.header_columns, *at, *stride, impls.len()) {
                let goal_fp = prefilter::fingerprint_goal(terms, goal_args);
                index.filter(&goal_fp, columns, &mut self.survivor_scratch, self.alloc)?;
                for &idx in self.survivor_scratch.iter() {
                    let imp = impls.get(crate::u32_to_usize(idx))
                        .ok_or(CheckError::Malformed(Malformed::NoRecord(Question::ImplsOf(trait_, shape))))?;
                    with alloc = out_alloc { out.try_push(*imp).map_err(|r| crate::error::table_alloc(r.why))?; }
                }
                return Ok(());
            }
        }
        Err(CheckError::Malformed(Malformed::NoRecord(Question::ImplsOf(trait_, shape))).into())
    }

    /// Cached per-stretch lookup for `Question::Inherent(shape, name)`: returns the inherent
    /// associated items for `(shape, name)`, populating via `reads.inherent(shape, name)` on miss
    /// and replaying the exact `(Question::Inherent(shape, name), digest)` read on cross-body
    /// cache hits (Rule 21), with `body_gen` & rollback hygiene matching `Impls` and bounded by
    /// [`MOST_INHERENT_CACHE`] (Rule 18).
    pub fn inherent<W: World>(
        &mut self,
        shape: Shape,
        name: Name,
        reads: &mut Reads<'_, '_, W>,
    ) -> Result<&[AssocItem], Stop> {
        self.bind_scope(reads);
        let cached = if let Some(row) = self.inherent.get(&(shape, name)) {
            self.touch_row(&row.touched_gen, row.reads);
            Some(row.span)
        } else {
            None
        };
        let span = match cached {
            Some(span) => Some(span),
            None => {
                let holes_before = reads.hole_count();
                let got = reads.inherent(shape, name)?;
                if self.inherent.len() >= MOST_INHERENT_CACHE {
                    self.inherent_scratch.clear();
                    self.inherent_scratch.extend_from_slice(got);
                    None
                } else {
                    let start = self.inherent_items.len();
                    self.inherent_items.extend_from_slice(got);
                    let span = Span::of(&self.inherent_items, start)?;
                    let mut reusable = self.reuse_mode
                        && !typeck_shape_is_body_local(shape)
                        && reads.hole_count() == holes_before
                        && got.iter().all(|it| !is_inner_def(it.item.0) && !is_inner_def(it.container.0));
                    let row_reads = if self.reuse_mode {
                        let s_start = self.cached_reads.len();
                        self.push_read(reads, Question::Inherent(shape, name), &mut reusable);
                        Span::of(&self.cached_reads, s_start)?
                    } else {
                        Span::default()
                    };
                    self.inherent.insert(
                        (shape, name),
                        InherentRow { span, reads: row_reads, touched_gen: Cell::new(self.body_gen) },
                    );
                    if self.reuse_mode {
                        self.round_added.push((AddedKey::Inherent(shape, name), reusable));
                    }
                    Some(span)
                }
            }
        };
        Ok(match span {
            Some(span) => span.get(&self.inherent_items).ok_or(CheckError::Limit(Limit::Table))?,
            None => self.inherent_scratch.as_slice(),
        })
    }

    /// The allocator the cache is in.
    pub fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }
}

impl Facts for FactCache<'_> {
    fn trait_def(&self, _: Seal, t: SDef) -> Fetch<TraitDef<'_>> {
        let r = self.traits.get(&t.0).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        Ok(TraitDef {
            flags: r.flags,
            generics: r.generics,
            lang: r.lang,
            supertraits: r.supers.get(&self.preds).ok_or(Missing)?,
            where_clauses: &[],
            assoc: r.assoc.get(&self.assoc_tys).ok_or(Missing)?,
            item_bounds: r.item_bounds.get(&self.preds).ok_or(Missing)?,
            portable: self.fetch_portable(r.por)?,
            digest: r.digest,
        })
    }

    fn impls(&self, _: Seal, t: SDef, shape: SShape) -> Fetch<ImplSet<'_>> {
        let r = self.impls.get(&(t.0, shape)).ok_or(Missing)?;
        let impls = r.span.get(&self.impl_defs).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        let columns = bucket_columns(&self.impl_columns, r.at, r.stride, impls.len()).ok_or(Missing)?;
        Ok(ImplSet { impls, columns, digest: r.digest })
    }

    fn impl_header(&self, _: Seal, i: SDef) -> Fetch<ImplHeader<'_>> {
        let r = self.headers.get(&i.0).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        Ok(ImplHeader {
            generics: r.generics,
            polarity: r.polarity,
            flags: ImplFlags(0),
            trait_: r.trait_,
            args: r.args,
            where_clauses: r.wheres.get(&self.preds).ok_or(Missing)?,
            where_clause_bounds: match r.where_bounds_start {
                u32::MAX => &[],
                start => Span { start, len: r.wheres.len }.get(&self.where_bounds).ok_or(Missing)?,
            },
            assoc: r.assoc.get(&self.impl_assoc).ok_or(Missing)?,
            portable: self.fetch_portable(r.por)?,
            digest: r.digest,
        })
    }

    fn adt(&self, _: Seal, d: SDef) -> Fetch<AdtDef<'_>> {
        let r = self.adts.get(&d.0).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        Ok(AdtDef {
            flags: r.flags,
            generics: r.generics,
            fields: r.fields.get(&self.fields).ok_or(Missing)?,
            variants: r.variants.get(&self.variants).ok_or(Missing)?,
            sized_tail: r.sized_tail,
            discr: r.discr,
            where_clauses: r.wheres.get(&self.preds).ok_or(Missing)?,
            portable: self.fetch_portable(r.por)?,
            digest: r.digest,
        })
    }

    fn adt_always_sized(&self, _: Seal, d: SDef) -> Fetch<bool> {
        let r = self.adt_always_sized.get(&d.0).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        Ok(r.always_sized)
    }

    fn fn_sig(&self, _: Seal, d: SDef) -> Fetch<FnSigDef<'_>> {
        let r = self.sigs.get(&d.0).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        Ok(FnSigDef { generics: r.generics, inputs_output: r.io, flags: r.flags, portable: self.fetch_portable(r.por)?, digest: r.digest })
    }

    fn assoc(&self, _: Seal, d: SDef) -> Fetch<AssocDef> {
        let r = self.assoc.get(&d.0).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        Ok(r.def)
    }

    fn opaque(&self, _: Seal, d: SDef) -> Fetch<OpaqueDef<'_>> {
        let r = self.opaques.get(&d.0).ok_or(Missing)?;
        // The world's opaque answer does not carry its generics yet: 0 until it does.
        Ok(OpaqueDef {
            generics: 0,
            bounds: r.bounds.get(&self.preds).ok_or(Missing)?,
            hidden: r.hidden,
            portable: self.fetch_portable(r.por)?,
            digest: r.digest,
        })
    }

    fn lang(&self, _: Seal, l: Lang) -> Fetch<Option<SDef>> {
        let r = self.lang.get(&l).ok_or(Missing)?;
        self.touch_row(&r.touched_gen, r.reads);
        Ok(r.def.map(|bytes| SDef(u128::from_ne_bytes(bytes))))
    }

    fn is_local(&self, _: Seal, _: SDef) -> Fetch<bool> {
        Err(Missing)
    }

    fn const_holds(&self, _: Seal, cond: SDef, args: &[STy]) -> Fetch<ConstHolds> {
        match self.holds.get(&(cond.0, args_key(args))) {
            Some(&(span, v)) if span.get(&self.cond_args) == Some(args) => Ok(v),
            // Absent, or other arguments under the key: the fill refuses the second.
            Some(_) | None => Err(Missing),
        }
    }

    fn specializes(&self, _: Seal, a: SDef, b: SDef) -> Fetch<bool> {
        self.specializes.get(&(a.0, b.0)).copied().ok_or(Missing)
    }
}

#[cfg(test)]
mod fingerprint_tests {
    use super::{FactCache, SList, fingerprint_portable_impl, prefilter};
    use crate::ids::{FnPtrHeader, IntTy, ItemKey, List, Mutbl, Name, RecordSchema, UintTy};
    use crate::portable::{PNode, PTy, PortableTys};
    use crate::world::Question;

    #[test]
    fn region_columns_distinguish_sibling_and_enclosing_binders() -> Result<(), super::Stop> {
        use super::{BinderPath, K, Region, RegionScope};
        use crate::regions::{Arity, Count};

        struct NoNominals;
        impl Arity for NoNominals {
            fn adt_lifetimes(&self, _: ItemKey) -> Count { Count::NotKnown }
            fn trait_lifetimes(&self, _: ItemKey) -> Count { Count::Known(1) }
            fn opaque_captures(&self, _: ItemKey) -> Count { Count::NotKnown }
            fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count { Count::Known(2) }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let mut t = PortableTys::new_in(alloc);
        let scalar = t.intern(PNode::Bool)?;
        let no_slots = t.intern_list(&[scalar])?;
        let first = t.intern(PNode::FnPtr(no_slots, FnPtrHeader::RUST))?;
        let reference = t.intern(PNode::Ref(Mutbl::Not, scalar))?;
        let args = t.intern_list(&[reference, reference, reference])?;
        let principal = t.intern(PNode::ExTrait(ItemKey(4), args))?;
        let projection = t.intern(PNode::ExProj {
            trait_: ItemKey(4), name: Name(2), args: List::EMPTY, term: scalar,
        })?;
        let preds = t.intern_list(&[principal, projection])?;
        let object = t.intern(PNode::Dynamic(preds))?;
        let sig = t.intern_list(&[reference, object])?;
        let second = t.intern(PNode::FnPtr(sig, FnPtrHeader::RUST))?;
        let mut facts = FactCache::new_in(alloc);
        let c = facts.table(Question::Predicates(ItemKey(8)), t.view());
        let mut scope = RegionScope { path: BinderPath::new(1, alloc), clause_vars: 1, used_clause: false, params: 0 };
        facts.ty_with_regions(c, first, &[], &NoNominals, &mut scope)?;
        let late = |binder| Region::Late { binder, var: 0 };
        let slots = [
            Region::Static, Region::Param(7), late(3), late(3), late(2), late(0), late(3), late(0),
        ];
        let root = facts.ty_with_regions(c, second, &slots, &NoNominals, &mut scope)?;
        assert!(scope.used_clause);
        assert_eq!(scope.params, 8);
        let node = |t: super::STy| facts.nodes[crate::u32_to_usize(t.0)];
        let child = |l: SList, i: u32| node(facts.lists[crate::u32_to_usize(l.start + i)]);
        let K::FnPtr(io, _) = node(root) else { panic!("missing fn pointer") };
        let K::Ref(r, ..) = child(io, 0) else { panic!("missing input") };
        assert_eq!(node(r), K::ReStatic);
        let K::Dynamic(l, r) = child(io, 1) else { panic!("missing object") };
        assert_eq!(node(r), K::ReParam(7));
        let K::ExTrait(_, args) = child(l, 0) else { panic!("missing principal") };
        assert_eq!(args.len, 4);
        assert_eq!(child(args, 0), K::ReBound(0, 0));
        for depth in 0..3 {
            let K::Ref(r, ..) = child(args, depth + 1) else { panic!("missing argument") };
            assert_eq!(node(r), K::ReBound(depth, 0));
        }
        let K::ExProj(_, args, term) = child(l, 1) else { panic!("missing projection") };
        assert_eq!(args.len, 2);
        assert_eq!(child(args, 0), K::ReBound(0, 0));
        assert_eq!(child(args, 1), K::ReBound(2, 0));
        assert_eq!(node(term), K::Bool);
        assert_eq!(facts.region_term(late(1), 2, &mut scope), None);
        assert_eq!(facts.region_term(Region::Param(u32::MAX), 0, &mut scope), None);
        Ok(())
    }

    #[test]
    fn cached_portable_prefix_excludes_later_conversions() -> Result<(), super::CheckError> {
        let mut cache = FactCache::new_in(blaze_own::testing::heap().alloc());
        let empty = cache.portable_prefix()?;
        cache.nodes.push(super::K::Bool);
        cache.lists.push(super::STy(0));
        let first = cache.portable_prefix()?;
        cache.nodes.push(super::K::Char);
        cache.lists.push(super::STy(1));
        assert!(cache.portable(empty).nodes.is_empty());
        assert!(cache.portable(empty).lists.is_empty());
        assert_eq!(cache.portable(first).nodes, &[super::K::Bool]);
        assert_eq!(cache.portable(first).lists, &[super::STy(0)]);
        Ok(())
    }

    #[test]
    fn wide_selection_keeps_linear_survivors_and_header_reads() -> Result<(), crate::ResolveError> {
        use super::{K, Reads, SDef, SShape, Shape};
        use blaze_solve::Tys as _;

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = crate::fixture::Fx::new();
        world.impl_scope = Some(1);
        let tr = world.tr("Marker", 1, Default::default(), &[]);
        for i in 0..256 {
            let elem = world.ty(PNode::Adt(ItemKey(10000 + i), List::EMPTY));
            let slice = world.ty(PNode::Slice(elem));
            world.imp("concrete slice", 0, slice, Some((tr, &[])), &[], Default::default());
            if i == 128 {
                let param = world.ty(PNode::Param(0));
                let any = world.ty(PNode::Slice(param));
                world.imp("generic slice", 1, any, Some((tr, &[])), &[], Default::default());
            }
        }
        world.finish();
        let mut terms = crate::infer::Terms::new_in(alloc);
        let elem = terms.mk(K::Adt(SDef(10093), SList::EMPTY)).map_err(super::CheckError::Solve)?;
        let slice = terms.mk(K::Slice(elem)).map_err(super::CheckError::Solve)?;
        let goal = terms.mk_list(&[slice]).map_err(super::CheckError::Solve)?;
        let mut linear = Reads::new_in(&world, alloc);
        let all = linear.impls_of(tr, Shape::Slice)?;
        assert_eq!(all.len(), 257);
        let mut expected = blaze_own::Vec::new_in(alloc);
        let query = prefilter::fingerprint_goal(&terms, goal);
        for &key in all {
            let h = linear.impl_header(key)?.ok_or(crate::ResolveError::Missing(Question::ImplHeader(key)))?;
            let fp = fingerprint_portable_impl(h.types, h.self_ty, h.trait_args.list());
            if query.iter().zip(fp).all(|(&g, b)| g == 0 || b == 0 || b == g) {
                expected.push(key);
            }
        }
        assert!(expected.contains(&all[93]) && expected.contains(&all[129]));
        let baseline = linear.finish(alloc).0;
        let mut cache = FactCache::new_in(alloc);
        for reuse in [false, true] {
            let mut reads = Reads::new_in(&world, alloc);
            if reuse {
                cache.begin_body_reuse(ItemKey(999));
            }
            let mut out = crate::scratch_vec(alloc);
            for _ in 0..2 {
                let bucket = reads.impls_of(tr, Shape::Slice)?;
                out.clear();
                cache.prefilter_impls(tr, Shape::Slice, bucket, &terms, goal, &mut reads, &mut out, alloc)?;
                assert_eq!(&out[..], &expected[..]);
            }
            assert_eq!(reads.finish(alloc).0, baseline);
            // A second recorder in the *same* round cannot rely on
            // direct reads made by the first, even in the same scope.
            let mut next = Reads::new_in(&world, alloc);
            let bucket = next.impls_of(tr, Shape::Slice)?;
            out.clear();
            cache.prefilter_impls(tr, Shape::Slice, bucket, &terms, goal, &mut next, &mut out, alloc)?;
            assert_eq!(&out[..], &expected[..]);
            assert_eq!(next.finish(alloc).0, baseline);
            if reuse {
                let Some(row) = cache.impls.get(&(tr.0, SShape::Slice)) else { panic!("missing solver row") };
                if row.recorded_by.get() != 0 {
                    assert!(row.index.tree.get().is_some());
                }
                cache.end_body_reuse(false);
                assert!(cache.impls.is_empty());
            }
            cache.clear_for_next_body();
            assert!(cache.header_cols.is_empty() && cache.impl_columns.is_empty());
            assert!(cache.cold_structural_facts());
        }
        Ok(())
    }

    #[test]
    fn narrow_bucket_does_not_reject_a_changed_header() -> Result<(), crate::ResolveError> {
        use super::{K, Reads, SDef, SQ, SShape, Shape};
        use blaze_solve::Tys as _;

        let alloc = blaze_own::testing::heap().alloc();
        let mut cache = FactCache::new_in(alloc);
        let mut terms = crate::infer::Terms::new_in(alloc);
        let elem = terms.mk(K::Char).map_err(super::CheckError::Solve)?;
        let slice = terms.mk(K::Slice(elem)).map_err(super::CheckError::Solve)?;
        let goal = terms.mk_list(&[slice]).map_err(super::CheckError::Solve)?;
        for (scope, node) in [(1, PNode::Bool), (2, PNode::Char)] {
            let mut world = crate::fixture::Fx::new();
            world.impl_scope = Some(scope);
            let tr = world.tr("Marker", 1, Default::default(), &[]);
            let element = world.ty(node);
            let ty = world.ty(PNode::Slice(element));
            let imp = world.imp("slice", 0, ty, Some((tr, &[])), &[], Default::default());
            world.finish();
            cache.begin_body_reuse(ItemKey(scope));
            let mut reads = Reads::new_in(&world, alloc);
            if scope == 1 {
                cache.fill(SQ::Impls(SDef(tr.0), SShape::Slice), &mut reads)?;
            } else {
                let bucket = reads.impls_of(tr, Shape::Slice)?;
                let mut out = crate::scratch_vec(alloc);
                cache.prefilter_impls(tr, Shape::Slice, bucket, &terms, goal, &mut reads, &mut out, alloc)?;
                assert_eq!(&out[..], &[imp]);
                assert!(!cache.has_replayed_reads());
            }
            cache.end_body_reuse(true);
        }
        Ok(())
    }

    #[test]
    fn impl_bucket_replays_once_and_rolls_back_with_its_columns() -> Result<(), crate::ResolveError> {
        use super::{Reads, SDef, SQ, SShape, Shape};

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = crate::fixture::Fx::new();
        world.impl_scope = Some(1);
        let tr = world.tr("Marker", 1, Default::default(), &[]);
        let boolean = world.ty(PNode::Bool);
        let character = world.ty(PNode::Char);
        let imp = world.imp("for bool", 0, boolean, Some((tr, &[])), &[], Default::default());
        world.imp("for char", 0, character, Some((tr, &[])), &[], Default::default());
        world.finish();
        let mut reads = Reads::new_in(&world, alloc);
        let mut cache = FactCache::new_in(alloc);
        let bucket = |s| SQ::Impls(SDef(tr.0), s);
        let local = bucket(SShape::Adt(SDef(1 << 63)));
        cache.begin_body_reuse(ItemKey(100));
        cache.fill(bucket(SShape::Bool), &mut reads)?;
        cache.fill(local, &mut reads)?;
        cache.end_body_reuse(true);
        assert!(!cache.has(local));
        let size = cache.impl_columns.len();
        assert_eq!(size, prefilter::WIDTH * 32);

        cache.begin_body_reuse(ItemKey(101));
        let terms = crate::infer::Terms::new_in(alloc);
        let mut out = crate::scratch_vec(alloc);
        for _ in 0..2 {
            out.clear();
            cache.prefilter_impls(tr, Shape::Bool, &[imp], &terms, SList::EMPTY, &mut reads, &mut out, alloc)?;
            assert_eq!(&out[..], &[imp]);
        }
        let mut hits = 0;
        cache.for_each_replayed_read(|q, _| hits += usize::from(q == Question::ImplHeader(imp)));
        assert_eq!(hits, 1);
        cache.fill(bucket(SShape::Char), &mut reads)?;
        assert!(cache.impl_columns.len() > size);
        cache.end_body_reuse(false);
        assert!(cache.has(bucket(SShape::Bool)));
        assert!(!cache.has(bucket(SShape::Char)));
        assert_eq!(cache.impl_columns.len(), size);
        assert_eq!(&cache.impl_defs[..], &[SDef(imp.0)]);
        Ok(())
    }

    #[test]
    fn trait_digest_tracks_inherited_dyn_inputs_in_both_cache_modes() -> Result<(), super::Stop> {
        use super::{PClause, Reads, STraitFlags};
        use crate::dyn_compat::{MemberFacts, MemberShape};

        let alloc = blaze_own::testing::heap().alloc();
        let fill = |member: Option<&str>, reuse: bool| -> Result<(u64, u64), super::Stop> {
            let mut world = crate::fixture::Fx::new();
            let parent = world.tr("Parent", 1, Default::default(), &[]);
            if let Some(name) = member {
                world.trait_member(parent, MemberFacts { name: Name::of(name), shape: MemberShape::Const });
            }
            let param = world.ty(PNode::Param(0));
            let args = world.list(&[param]);
            let child = world.tr("Child", 1, [PClause::Trait { trait_: parent, args }].into(), &[]);
            world.finish();
            let mut reads = Reads::new_in(&world, alloc);
            let mut cache = FactCache::new_in(alloc);
            if reuse {
                cache.begin_body_reuse(ItemKey(100));
            }
            cache.fill_trait(child, &mut reads)?;
            let Some(row) = cache.traits.get(&child.0) else { panic!("filled child") };
            assert_eq!(row.flags.has(STraitFlags::DYN_COMPATIBLE), member.is_none());
            Ok((reads.digest(Question::TraitDef(child))?, row.digest))
        };
        for reuse in [false, true] {
            let (own, compatible) = fill(None, reuse)?;
            let (same_own, incompatible) = fill(Some("A"), reuse)?;
            assert_eq!(own, same_own);
            assert_ne!(compatible, incompatible);
            // A change to the inherited input matters even when the verdict stays fixed.
            assert_ne!(incompatible, fill(Some("B"), reuse)?.1);
        }
        Ok(())
    }

    /// Regression test for `ReadsDiffer { second_only: [TraitDef(core::marker::Copy)] }` on
    /// `core::sync::atomic::AtomicPtr<T>::new`: `trait AtomicPrimitive: Sized + Copy` has
    /// `Sized` as a supertrait, so `dyn_compat::verdict` returns `Verdict::Not { by, member: None,
    /// rule: SizedSupertrait }` AFTER iterating all supertraits (reading both `Sized` and `Copy`).
    /// A warm `FactCache` hit on `TraitDef(AtomicPrimitive)` must replay the exact same `TraitDef`
    /// read set (including `TraitDef(Copy)`) as a fresh check.
    #[test]
    fn trait_reuse_replays_all_dyn_compat_supertrait_reads_past_sized() -> Result<(), super::Stop> {
        use super::{LangItem, PClause, Reads, SDef, SQ};

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = crate::fixture::Fx::new();
        world.impl_scope = Some(1);
        let sized = world.tr("Sized", 1, Default::default(), &[]);
        world.lang(LangItem::Sized, sized);
        let copy = world.tr("Copy", 1, Default::default(), &[]);
        world.lang(LangItem::Copy, copy);
        let param0 = world.ty(PNode::Param(0));
        let self_list = world.list(&[param0]);
        let atomic_primitive = world.tr(
            "AtomicPrimitive",
            1,
            std::vec![
                PClause::Trait { trait_: sized, args: self_list },
                PClause::Trait { trait_: copy, args: self_list },
            ],
            &[],
        );
        world.finish();

        // Pass 1 (fresh check): record the ground-truth reads for `SQ::TraitDef(AtomicPrimitive)`.
        let mut fresh_reads = Reads::new_in(&world, alloc);
        let mut fresh_cache = FactCache::new_in(alloc);
        fresh_cache.fill(SQ::TraitDef(SDef(atomic_primitive.0)), &mut fresh_reads)?;
        let (fresh_list, _) = fresh_reads.finish(alloc);
        let mut fresh_set: std::vec::Vec<(Question, u64)> = fresh_list
            .questions()
            .iter()
            .map(|&q| (q, crate::tests::present(fresh_list.hash_of(&q))))
            .collect();
        fresh_set.sort();
        fresh_set.dedup();
        assert!(
            fresh_set.iter().any(|&(q, _)| q == Question::TraitDef(copy)),
            "fresh check must read TraitDef(Copy) while checking AtomicPrimitive's supertraits"
        );
        assert!(
            fresh_set.iter().any(|&(q, _)| q == Question::TraitDef(sized)),
            "fresh check must read TraitDef(Sized) while checking AtomicPrimitive's supertraits"
        );

        // Pass 2 (warm cache population in body 100, then cache hit in body 101).
        let mut cache = FactCache::new_in(alloc);
        {
            let mut pop_reads = Reads::new_in(&world, alloc);
            cache.begin_body_reuse(ItemKey(100));
            cache.fill(SQ::TraitDef(SDef(atomic_primitive.0)), &mut pop_reads)?;
            cache.end_body_reuse(true);
        }
        assert!(cache.has(SQ::TraitDef(SDef(atomic_primitive.0))));

        cache.begin_body_reuse(ItemKey(101));
        let Some(row) = cache.traits.get(&atomic_primitive.0) else { panic!("cached trait") };
        cache.touch_row(&row.touched_gen, row.reads);
        let mut replayed_set: std::vec::Vec<(Question, u64)> = std::vec::Vec::new();
        cache.for_each_replayed_read(|q, d| replayed_set.push((q, d)));
        cache.end_body_reuse(true);
        replayed_set.sort();
        replayed_set.dedup();

        assert_eq!(
            replayed_set, fresh_set,
            "warm FactCache replay must match fresh reads exactly (no missing TraitDef(Copy))"
        );
        Ok(())
    }

    #[test]
    fn fingerprint_portable_impl_matches_converted_portable() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut t = PortableTys::new_in(alloc);
        let Ok(bool_ty) = t.intern(PNode::Bool) else { panic!("intern bool failed") };
        let Ok(u32_ty) = t.intern(PNode::Uint(UintTy::U32)) else { panic!("intern u32 failed") };
        let Ok(i64_ty) = t.intern(PNode::Int(IntTy::I64)) else { panic!("intern i64 failed") };
        let Ok(usize_ty) = t.intern(PNode::Uint(UintTy::Usize)) else { panic!("intern usize failed") };
        let Ok(len8) = t.intern(PNode::ConstValue { ty: usize_ty, bits: 8 }) else { panic!("intern const failed") };
        let Ok(param0) = t.intern(PNode::Param(0)) else { panic!("intern param failed") };
        let Ok(ref_u32) = t.intern(PNode::Ref(Mutbl::Not, u32_ty)) else { panic!("intern ref failed") };
        let Ok(ptr_i64) = t.intern(PNode::Ptr(Mutbl::Mut, i64_ty)) else { panic!("intern ptr failed") };
        let Ok(arr) = t.intern(PNode::Array(bool_ty, len8)) else { panic!("intern arr failed") };
        let Ok(slice) = t.intern(PNode::Slice(u32_ty)) else { panic!("intern slice failed") };
        let Ok(pair_l) = t.intern_list(&[u32_ty, param0]) else { panic!("intern list failed") };
        let Ok(adt) = t.intern(PNode::Adt(ItemKey(11), pair_l)) else { panic!("intern adt failed") };
        let Ok(tuple) = t.intern(PNode::Tuple(pair_l)) else { panic!("intern tuple failed") };
        let Ok(record) = t.intern(PNode::Record(RecordSchema(77), pair_l)) else { panic!("intern record failed") };
        let Ok(union_ty) = t.intern(PNode::Union(pair_l)) else { panic!("intern union failed") };
        let Ok(pat_l) = t.intern_list(&[len8]) else { panic!("intern pat list failed") };
        let Ok(pat) = t.intern(PNode::Pat(u32_ty, pat_l)) else { panic!("intern pat failed") };
        let Ok(fn_def) = t.intern(PNode::FnDef(ItemKey(22), pair_l)) else { panic!("intern fndef failed") };
        let Ok(fn_ptr) = t.intern(PNode::FnPtr(pair_l, FnPtrHeader::RUST)) else { panic!("intern fnptr failed") };
        let Ok(foreign) = t.intern(PNode::Foreign(ItemKey(33))) else { panic!("intern foreign failed") };
        let Ok(alias) = t.intern(PNode::Alias { trait_: ItemKey(5), name: Name::of("Item"), args: pair_l }) else { panic!("intern alias failed") };
        let Ok(dyn_ty) = t.intern(PNode::Dynamic(List::EMPTY)) else { panic!("intern dyn failed") };
        // Deep nested ground typenum-like `UInt<UInt<UTerm, B1>, B0>` vs `UInt<UInt<UTerm, B0>, B0>`.
        let Ok(uterm) = t.intern(PNode::Adt(ItemKey(101), List::EMPTY)) else { panic!("intern uterm failed") };
        let Ok(b0) = t.intern(PNode::Adt(ItemKey(102), List::EMPTY)) else { panic!("intern b0 failed") };
        let Ok(b1) = t.intern(PNode::Adt(ItemKey(103), List::EMPTY)) else { panic!("intern b1 failed") };
        let Ok(u1_l) = t.intern_list(&[uterm, b1]) else { panic!("intern u1 list failed") };
        let Ok(u1) = t.intern(PNode::Adt(ItemKey(100), u1_l)) else { panic!("intern u1 failed") };
        let Ok(u2_l) = t.intern_list(&[u1, b0]) else { panic!("intern u2 list failed") };
        let Ok(u2) = t.intern(PNode::Adt(ItemKey(100), u2_l)) else { panic!("intern u2 failed") };
        let Ok(u4_l) = t.intern_list(&[u2, b0]) else { panic!("intern u4 list failed") };
        let Ok(u4) = t.intern(PNode::Adt(ItemKey(100), u4_l)) else { panic!("intern u4 failed") };

        let Ok(r0) = t.intern_list(&[adt, tuple, arr]) else { panic!("intern r0 failed") };
        let Ok(r1) = t.intern_list(&[slice, record, union_ty]) else { panic!("intern r1 failed") };
        let Ok(r2) = t.intern_list(&[fn_ptr, foreign, alias]) else { panic!("intern r2 failed") };
        let Ok(r3) = t.intern_list(&[param0, bool_ty, fn_def]) else { panic!("intern r3 failed") };
        let cases: &[(PTy, List, &[PTy])] = &[
            (ref_u32, r0, &[adt, tuple, arr]),
            (ptr_i64, r1, &[slice, record, union_ty]),
            (pat, r2, &[fn_ptr, foreign, alias]),
            (dyn_ty, r3, &[param0, bool_ty, fn_def]),
            (adt, List::EMPTY, &[]),
            (arr, List::EMPTY, &[]),
            (u2, List::EMPTY, &[]),
            (u4, List::EMPTY, &[]),
        ];

        let view = t.view();
        let mut cache = FactCache::new_in(alloc);
        let q = Question::ImplHeader(ItemKey(1));
        for &(self_ty, rest_list, rest) in cases {
            let direct = fingerprint_portable_impl(view, self_ty, rest_list);

            let c = cache.table(q, view);
            let Ok(s_self) = cache.ty(c, self_ty) else { panic!("convert self failed") };
            let mut terms = blaze_own::Vec::with_capacity_in(1 + rest.len(), alloc);
            terms.push(s_self);
            for &r in rest {
                let Ok(sr) = cache.ty(c, r) else { panic!("convert arg failed") };
                terms.push(sr);
            }
            let Ok(list_start) = u32::try_from(cache.lists.len()) else { panic!("lists overflow") };
            let Ok(list_len) = u32::try_from(terms.len()) else { panic!("terms overflow") };
            cache.lists.extend_from_slice(&terms);
            let args = SList { start: list_start, len: list_len };
            let Ok(por) = cache.portable_prefix() else { panic!("portable table overflow") };
            let converted = prefilter::fingerprint_impl(cache.portable(por), args);

            assert_eq!(direct, converted);
        }
    }
}
