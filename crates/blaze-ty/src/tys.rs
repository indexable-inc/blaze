//! The arena: one per type-checking task, in columns.
//!
//! Each class (types and predicates, regions, consts) is a set of rows `(kind: u8, a: u32,
//! b: u32)` with a `flags: u16` column computed at intern time, and types have a `markers: u32`
//! column for the solver's marker-trait cache. Lists of arguments are `(start, len)` into one
//! pool of `Arg` words. Items are a column of `ItemKey`s (`Def` is a row of it); const values a
//! column of `u128`s. Every class is hash-consed: a row is interned once, so equal types are
//! equal ids, and `==` on a `Ty` is type equality (up to inference variables).
//!
//! A hit compares both words and the kind in one 12-byte row. A miss also publishes
//! the marker slot and property planes. Variable-width summaries live with their lists.

use blaze_id::ItemKey;
use blaze_int::Cast;
use blaze_own::Alloc;
use blaze_own::cap::{Lists, Vec};

use crate::flags::Flags;
use crate::guarded::{Guard, guard};
use crate::hash;
use crate::ids::{
    Arg, Const, Def, FloatTy, IntTy, List, MOST_ROWS, Mutability, Node, PRESETS, Pred, Region, TAG_CONST, TAG_REGION,
    TAG_TY, Ty, TyId, TyListId, UintTy, Universe, ix, row,
};
use crate::index::{Index, Probe, ShardedIndex};
use crate::kind::{self, Desc, Role, ct, re, ty};
use crate::properties::TyProperties;

#[cold]
#[inline(never)]
fn full(column: &'static str) -> ! {
    panic!(
        "blaze-ty: the {column} column of a task's arena is full at {MOST_ROWS} rows (rule 18): a task this large is a bug in what feeds it"
    )
}

/// One row: what a hit compares and what a walk reads first (flags, then the columns), in
/// one 12-byte record, so either touches one cache line. Columns per field would make a hit
/// read three lines at its row, which the cost example measured as the hit's main cost on a
/// table past the cache.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub(crate) struct Row {
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) kind: u8,
    pub(crate) flags: Flags,
}

/// A row to intern in a batch ([`Tys::intern_many`]): its class (not a list), kind and
/// columns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Want {
    pub(crate) tag: u32,
    pub(crate) kind: u8,
    pub(crate) a: u32,
    pub(crate) b: u32,
}

/// Rows a batch prefetches before probing: enough misses in flight to fill the core's
/// miss buffers, few enough that the first lines are still in L1 when probed.
pub(crate) const INTERN_BATCH: usize = 16;

/// One class's rows.
pub(crate) struct Rows<'a> {
    rows: Vec<Row>,
    pub(crate) index: ShardedIndex<'a>,
    name: &'static str,
}

impl<'a> Rows<'a> {
    fn with_capacity_in(rows: usize, name: &'static str, alloc: Alloc<'a>) -> Rows<'a> {
        Rows { rows: Vec::new(), index: ShardedIndex::with_capacity_in(rows, alloc), name }
    }

    #[inline(always)]
    pub(crate) fn find(&self, kind: u8, a: u32, b: u32) -> Probe {
        let h = hash::row(kind, a, b);
        let rows = &self.rows[..];
        self.index.probe(h, |id| match rows.get(ix(id)) {
            Some(r) => r.a == a && r.b == b && r.kind == kind,
            None => false,
        })
    }

    #[inline]
    fn push(&mut self, v: crate::index::Vacant, kind: u8, a: u32, b: u32, flags: Flags) -> u32 using alloc: Alloc<'_> {
        let Some(id) = row(self.rows.len()) else { full(self.name) };
        self.rows.push(Row { a, b, kind, flags });
        let rows = &self.rows;
        self.index.fill(v, id, |r| {
            let r = rows[ix(r)];
            hash::row(r.kind, r.a, r.b)
        });
        id
    }

    /// Starts loading row `id`'s line, if it is a row.
    #[inline(always)]
    fn prefetch_row(&self, id: u32) {
        if let Some(r) = self.rows.get(ix(id)) {
            core::hint::prefetch_read(core::ptr::from_ref(r), core::hint::Locality::L1);
        }
    }

    #[inline(always)]
    pub(crate) fn at(&self, i: usize) -> Row {
        self.rows[i]
    }

    #[inline(always)]
    pub(crate) fn kind(&self, i: usize) -> u8 {
        self.rows[i].kind
    }

    #[inline(always)]
    pub(crate) fn a(&self, i: usize) -> u32 {
        self.rows[i].a
    }

    #[inline(always)]
    pub(crate) fn flags(&self, i: usize) -> Flags {
        self.rows[i].flags
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    fn bytes(&self) -> usize {
        self.rows.capacity() * core::mem::size_of::<Row>() + self.index.bytes()
    }
}

/// Fixed row identities shared by arena initialization and the wire verifier.
pub(crate) fn preset(tag: u32, i: u32) -> (u8, u32, u32) {
    match tag {
        TAG_TY => match i {
            0 => (ty::BOOL, 0, 0),
            1 => (ty::CHAR, 0, 0),
            2 => (ty::STR, 0, 0),
            3 => (ty::NEVER, 0, 0),
            4 => (ty::ERROR, 0, 0),
            5 => (ty::TUPLE, List::EMPTY.node().bits(), 0),
            _ if i < Ty::UINT0 => (ty::INT, i - Ty::INT0, 0),
            _ if i < Ty::FLOAT0 => (ty::UINT, i - Ty::UINT0, 0),
            _ => (ty::FLOAT, i - Ty::FLOAT0, 0),
        },
        TAG_REGION => ([re::STATIC, re::ERASED, re::ERROR][ix(i)], 0, 0),
        TAG_CONST => (ct::ERROR, 0, 0),
        _ => unreachable!(),
    }
}

/// The four kinds of alias.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AliasKind {
    /// `<T as Trait>::Assoc`.
    Projection,
    /// `Type::Assoc` of an inherent impl.
    Inherent,
    /// `impl Trait`.
    Opaque,
    /// A type alias (lazy `type A = ..`).
    Free,
}

impl AliasKind {
    const fn offset(self) -> u8 {
        match self {
            AliasKind::Projection => 0,
            AliasKind::Inherent => 1,
            AliasKind::Opaque => 2,
            AliasKind::Free => 3,
        }
    }

    /// The alias kind of a type-arena kind and whether it is rigid.
    pub const fn of_kind(k: u8) -> Option<(AliasKind, bool)> {
        if !kind::is_alias(k) {
            return None;
        }
        let rigid = k >= ty::RIGID_PROJECTION;
        let off = if rigid { k - ty::RIGID_PROJECTION } else { k - ty::PROJECTION };
        let kind = match off {
            0 => AliasKind::Projection,
            1 => AliasKind::Inherent,
            2 => AliasKind::Opaque,
            _ => AliasKind::Free,
        };
        Some((kind, rigid))
    }

    /// Its type-arena kind.
    pub const fn kind(self, rigid: bool) -> u8 {
        if rigid { ty::RIGID_PROJECTION + self.offset() } else { ty::PROJECTION + self.offset() }
    }
}

/// A fn pointer's header: ABI, safety, C variadics, its declared effect row, and how many
/// late-bound variables its binder has. The ABI's numbering is the front end's.
///
/// The word's fields, each in its own bits (the `const` asserts below hold them apart):
///
/// | bits    | field                                                              |
/// |---------|--------------------------------------------------------------------|
/// | 0..8    | ABI                                                                |
/// | 8       | `unsafe`                                                           |
/// | 9       | C variadic                                                         |
/// | 10      | an effect row is declared (`expect(..)` / `pure` on the type)      |
/// | 11..21  | the row: the ten [`crate::effect_ty::EffectSet`] words             |
/// | 21..32  | late-bound variables (at most `0x07ff`)                            |
///
/// An unmarked Rust `fn` keeps bits 10..21 zero. Adding `fs` and `net` moved the
/// late-bound count from bit 19 to bit 21, so records holding a `FnHeader` need their schema
/// version bumped.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FnHeader(pub u32);

/// A binder whose late-bound variable count exceeds the header's 11-bit field.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BoundVarsOverflow {
    pub bound_vars: u16,
}

const _: () = assert!(core::mem::size_of::<Ty>() <= 4);
const _: () = assert!(core::mem::size_of::<FnHeader>() <= 4);
const _: () = assert!(core::mem::size_of::<Row>() <= 12);

/// The "a row is declared" flag of [`FnHeader`].
const EFFECTS_DECLARED: u32 = 1 << 10;
/// Where [`FnHeader`]'s effect row starts.
const EFFECTS_SHIFT: u32 = 11;
/// The row's bits, unshifted: one per effect word.
const EFFECTS_MASK: u32 = (1 << crate::effect_ty::EFFECT_BITS) - 1;
/// The flag and the row together: what [`FnHeader::with_effects`] replaces.
const EFFECTS_FIELD: u32 = EFFECTS_DECLARED | (EFFECTS_MASK << EFFECTS_SHIFT);
/// The bits of the other fields.
const ABI_FIELD: u32 = 0xff;
const UNSAFE_FIELD: u32 = 1 << 8;
const VARIADIC_FIELD: u32 = 1 << 9;
const BOUND_VARS_SHIFT: u32 = 21;
/// The most late-bound variables a header holds.
const BOUND_VARS_MAX: u16 = 0x07ff;
const BOUND_VARS_FIELD: u32 = Cast::<u16, u32>::widen(BOUND_VARS_MAX) << BOUND_VARS_SHIFT;

// The fields are disjoint and cover the word: an extra effect word would run into the bound
// variables and stop the build here, not shift them silently.
const _: () = assert!(EFFECTS_FIELD & (ABI_FIELD | UNSAFE_FIELD | VARIADIC_FIELD | BOUND_VARS_FIELD) == 0);
const _: () = assert!(ABI_FIELD & (UNSAFE_FIELD | VARIADIC_FIELD | BOUND_VARS_FIELD) == 0);
const _: () = assert!((UNSAFE_FIELD | VARIADIC_FIELD) & BOUND_VARS_FIELD == 0);
const _: () = assert!(ABI_FIELD | UNSAFE_FIELD | VARIADIC_FIELD | EFFECTS_FIELD | BOUND_VARS_FIELD == u32::MAX);
const _: () = assert!(EFFECTS_MASK == Cast::<u16, u32>::widen(crate::effect_ty::EffectSet::ALL_HOST_AND_DEVICE.bits()));

impl FnHeader {
    /// The safe, non-variadic Rust ABI with no bound variables.
    pub const RUST: FnHeader = FnHeader(0);

    /// For already bounded binders. Panics above 0x07ff. Use [`Self::try_new`] for unchecked counts.
    pub const fn new(abi: u8, is_unsafe: bool, c_variadic: bool, bound_vars: u16) -> FnHeader {
        match Self::try_new(abi, is_unsafe, c_variadic, bound_vars) {
            Ok(header) => header,
            Err(_) => panic!("fn_header_bound_vars_fit: more than 0x07ff late-bound variables"),
        }
    }

    /// Pack a header only if the complete binder count fits.
    pub const fn try_new(
        abi: u8, is_unsafe: bool, c_variadic: bool, bound_vars: u16,
    ) -> Result<Self, BoundVarsOverflow> {
        if bound_vars > BOUND_VARS_MAX {
            return Err(BoundVarsOverflow { bound_vars });
        }
        let mut bits = Cast::<u8, u32>::widen(abi);
        if is_unsafe {
            bits |= UNSAFE_FIELD;
        }
        if c_variadic {
            bits |= VARIADIC_FIELD;
        }
        Ok(FnHeader(bits | Cast::<u16, u32>::widen(bound_vars) << BOUND_VARS_SHIFT))
    }

    pub const fn abi(self) -> u8 {
        Cast::<u32, u8>::truncate(self.0 & ABI_FIELD)
    }

    pub const fn is_unsafe(self) -> bool {
        self.0 & UNSAFE_FIELD != 0
    }

    pub const fn c_variadic(self) -> bool {
        self.0 & VARIADIC_FIELD != 0
    }

    /// How many late-bound variables the signature's binder has.
    pub const fn bound_vars(self) -> u16 {
        Cast::<u32, u16>::truncate(self.0 >> BOUND_VARS_SHIFT)
    }

    /// The header with `effects` as its declared row (`expect(..)`, `pure`): bit 10 set, bits
    /// 11..21 the ten words; a row declared before is replaced whole.
    pub const fn with_effects(self, effects: crate::effect_ty::EffectSet) -> FnHeader {
        let cleared = self.0 & !EFFECTS_FIELD;
        let row = (Cast::<u16, u32>::widen(effects.bits()) & EFFECTS_MASK) << EFFECTS_SHIFT;
        FnHeader(cleared | EFFECTS_DECLARED | row)
    }

    /// Explicitly declared Blaze effect set, or `None` for an unmarked Rust function pointer.
    pub const fn declared_effects(self) -> Option<crate::effect_ty::EffectSet> {
        if self.0 & EFFECTS_DECLARED == 0 {
            None
        } else {
            let bits = Cast::<u32, u16>::truncate((self.0 >> EFFECTS_SHIFT) & EFFECTS_MASK);
            Some(crate::effect_ty::EffectSet::from_bits(bits))
        }
    }

    /// Effective effects of this function pointer (`EffectSet::HOST_ALL` when unmarked).
    pub const fn effective_effects(self) -> crate::effect_ty::EffectSet {
        match self.declared_effects() {
            Some(e) => e,
            None => crate::effect_ty::EffectSet::HOST_ALL,
        }
    }
}

/// A type, read back (rustc_type_ir/src/ty_kind.rs, `TyKind`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TyKind {
    Bool,
    Char,
    Int(IntTy),
    Uint(UintTy),
    Float(FloatTy),
    /// Sub-byte or arbitrary-width integer (`u1..u7`, `i1..i7`, `u9..u127`, `i9..i127`).
    SubByteInt(crate::quant_ty::SubByteInt),
    /// Quantized low-precision float (`bf16`, `f8e4m3`, `f8e5m2`; `f16` canonically uses `Float(FloatTy::F16)`).
    SmallFloat(crate::quant_ty::SmallFloat),
    Str,
    Never,
    Adt(Def, List),
    Foreign(Def),
    Array(Ty, Const),
    Slice(Ty),
    /// A pattern type: the base and its canonical ranges (`ty::PAT`).
    Pat(Ty, List),
    RawPtr(Ty, Mutability),
    Ref(Region, Ty, Mutability),
    /// `&'r out T` or `&'r out [T]`: write-only definite-initialization output reference.
    OutRef(Region, Ty),
    FnDef(Def, List),
    /// The signature (inputs, then the output) under the binder, and the header.
    FnPtr(List, FnHeader),
    /// The predicates (`EX_*` rows) and the region.
    Dynamic(List, Region),
    Closure(Def, List),
    CoroutineClosure(Def, List),
    Coroutine(Def, List),
    CoroutineWitness(Def, List),
    Tuple(List),
    Record(u64, List),
    Union(List),
    Alias { kind: AliasKind, rigid: bool, def: Def, args: List },
    Param(u32),
    Bound(u32, u32),
    Canonical(u32),
    Placeholder(Universe, u32),
    TyVar(u32),
    IntVar(u32),
    FloatVar(u32),
    Error,
    /// The row is a predicate or a `dyn` predicate.
    NotAType,
}

/// A region, read back (rustc_type_ir/src/region_kind.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegionKind {
    EarlyParam(u32),
    Bound(u32, u32),
    LateParam(Def, u32),
    Static,
    Var(u32),
    Placeholder(Universe, u32),
    Erased,
    Error,
    Canonical(u32),
}

/// A const, read back (rustc_type_ir/src/const_kind.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstKind {
    Param(u32),
    Var(u32),
    Bound(u32, u32),
    Placeholder(Universe, u32),
    Value(Ty, u128),
    Unevaluated(Def, List),
    Error,
    Canonical(u32),
}

/// A predicate, read back (rustc_type_ir/src/predicate_kind.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PredKind {
    Trait(Def, List),
    NotTrait(Def, List),
    Projection(Arg, Arg),
    RegionOutlives(Region, Region),
    TypeOutlives(Ty, Region),
    WellFormed(Arg),
    ConstHasType(Const, Ty),
    ConstEvaluatable(Const),
    Subtype(Ty, Ty),
    Coerce(Ty, Ty),
    AliasEq(Arg, Arg),
    AliasSub(Ty, Ty),
    DynCompatible(Def),
    NormalizesTo(Arg, Arg),
    ConstEquate(Const, Const),
    Ambiguous,
    /// `dyn` predicates.
    ExTrait(Def, List),
    ExProjection(Def, List),
    ExAuto(Def),
    /// The row is a type.
    NotAPred,
}

/// The arena (see the module).
pub struct Tys<'a> {
    alloc: Alloc<'a>,
    pub(crate) ty: Rows<'a>,
    markers: Vec<u32>,
    pub(crate) re: Rows<'a>,
    pub(crate) ct: Rows<'a>,
    pub(crate) list_start: Vec<u32>,
    pub(crate) list_len: Vec<u32>,
    pub(crate) list_flags: Vec<Flags>,
    pub(crate) pool: Vec<Arg>,
    list_index: Index<'a>,
    pub(crate) props: TyProperties<'a>,
    slices: Guard<'a, Lists<TyId>>,
    slice_index: Index<'a>,
    pub(crate) items: Vec<ItemKey>,
    item_index: Index<'a>,
    pub(crate) scalars: Vec<u128>,
    scalar_index: Index<'a>,
}

impl Drop for Tys<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _scalars = crate::GuardedVec::take_from(&mut self.scalars, alloc);
        let _items = crate::GuardedVec::take_from(&mut self.items, alloc);
        let _pool = crate::GuardedVec::take_from(&mut self.pool, alloc);
        let _list_flags = crate::GuardedVec::take_from(&mut self.list_flags, alloc);
        let _list_len = crate::GuardedVec::take_from(&mut self.list_len, alloc);
        let _list_start = crate::GuardedVec::take_from(&mut self.list_start, alloc);
        let _markers = crate::GuardedVec::take_from(&mut self.markers, alloc);
        let _ct_rows = crate::GuardedVec::take_from(&mut self.ct.rows, alloc);
        let _re_rows = crate::GuardedVec::take_from(&mut self.re.rows, alloc);
        let _ty_rows = crate::GuardedVec::take_from(&mut self.ty.rows, alloc);
    }
}

#[inline(always)]
fn item_hash(k: &ItemKey) -> u64 {
    hash::words(k.0.0.chunks_exact(4).map(|w| u32::from_le_bytes([w[0], w[1], w[2], w[3]])))
}

impl<'a> Tys<'a> {
    /// An arena with the preset rows (`Ty::BOOL` .. the floats, `Region::STATIC`, `ERASED`,
    /// `ERROR`, `Const::ERROR`, `List::EMPTY`), sized for a typical body.
    pub fn new_in(alloc: Alloc<'a>) -> Tys<'a> {
        Tys::with_capacity_in(256, alloc)
    }

    /// An arena with room for about `types` types before a column grows.
    pub fn with_capacity_in(types: usize, alloc: Alloc<'a>) -> Tys<'a> {
        let types = types.max(64);
        let mut slices = guard(Lists::<TyId>::new(), alloc);
        with alloc = alloc { slices.0.push_slice(&[]); }
        let mut t = Tys {
            alloc,
            props: TyProperties::new_in(alloc),
            slices,
            slice_index: Index::with_capacity_in(0, alloc),
            ty: Rows::with_capacity_in(types, "type", alloc),
            markers: Vec::new(),
            re: Rows::with_capacity_in(types / 4, "region", alloc),
            ct: Rows::with_capacity_in(16, "const", alloc),
            list_start: Vec::new(),
            list_len: Vec::new(),
            list_flags: Vec::new(),
            pool: Vec::new(),
            list_index: Index::with_capacity_in(types / 2, alloc),
            items: Vec::new(),
            item_index: Index::with_capacity_in(types / 4, alloc),
            scalars: Vec::new(),
            scalar_index: Index::with_capacity_in(16, alloc),
        };
        // The empty list is row 0 and never in the index: `list_finish` answers it first.
        // Install the arena's destructor before the first fallible column allocation.
        with alloc = alloc {
            t.ty.rows.reserve_exact(types);
            t.re.rows.reserve_exact(types / 4);
            t.ct.rows.reserve_exact(16);
            t.markers.reserve_exact(types);
            t.list_start.reserve_exact(types / 2);
            t.list_len.reserve_exact(types / 2);
            t.list_flags.reserve_exact(types / 2);
            t.pool.reserve_exact(types);
            t.items.reserve_exact(types / 4);
            t.scalars.reserve_exact(16);
            t.list_start.push(0);
            t.list_len.push(0);
            t.list_flags.push(Flags::default());
        }
        for tag in TAG_TY..=TAG_CONST {
            for i in 0..PRESETS[ix(tag)] {
                let (kind, a, b) = preset(tag, i);
                let n = t.intern_node(tag, kind, a, b);
                debug_assert_eq!(n.index(), i);
            }
        }
        t
    }

    /// The allocator every column is in.
    pub fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }

    // ---- interning -----------------------------------------------------------------------

    /// The flags of a row from its kind's descriptor and its children's flags.
    #[inline]
    fn row_flags(&self, d: Desc, bound: bool, a: u32, b: u32) -> Flags {
        let mut f = if bound { Flags::bound(d.flags, a) } else { Flags::of(d.flags) };
        if d.a == Role::Child {
            f = f.with_child(self.node_flags(Node(a)), d.binder);
        }
        if d.b == Role::Child {
            f = f.with_child(self.node_flags(Node(b)), d.binder);
        }
        f
    }

    /// Interns a type-arena row. The caller gives children of the classes the kind says.
    #[inline]
    pub(crate) fn intern_ty(&mut self, kind: u8, a: u32, b: u32) -> Ty {
        match self.ty.find(kind, a, b) {
            Probe::Found(id) => Ty(id),
            Probe::Vacant(v) => {
                if kind == ty::SUB_BYTE_INT {
                    assert!(crate::quant_ty::SubByteInt::of_code(a).is_some(), "blaze-ty: invalid integer payload");
                }
                let f = self.row_flags(kind::ty_d(kind), kind == ty::BOUND, a, b);
                let id = with alloc = self.alloc { self.ty.push(v, kind, a, b, f) };
                with alloc = self.alloc { self.markers.push(0); }
                self.init_props(Ty(id));
                Ty(id)
            }
        }
    }

    #[inline]
    pub(crate) fn intern_re(&mut self, kind: u8, a: u32, b: u32) -> Region {
        match self.re.find(kind, a, b) {
            Probe::Found(id) => Region(id),
            Probe::Vacant(v) => {
                let f = self.row_flags(kind::re_d(kind), kind == re::BOUND, a, b);
                with alloc = self.alloc { Region(self.re.push(v, kind, a, b, f)) }
            }
        }
    }

    #[inline]
    pub(crate) fn intern_ct(&mut self, kind: u8, a: u32, b: u32) -> Const {
        match self.ct.find(kind, a, b) {
            Probe::Found(id) => Const(id),
            Probe::Vacant(v) => {
                let f = self.row_flags(kind::ct_d(kind), kind == ct::BOUND, a, b);
                with alloc = self.alloc { Const(self.ct.push(v, kind, a, b, f)) }
            }
        }
    }

    /// Interns a row of the class `tag` (not a list).
    #[inline]
    pub(crate) fn intern_node(&mut self, tag: u32, kind: u8, a: u32, b: u32) -> Node {
        match tag {
            TAG_TY => self.intern_ty(kind, a, b).node(),
            TAG_REGION => self.intern_re(kind, a, b).node(),
            _ => self.intern_ct(kind, a, b).node(),
        }
    }

    #[inline(always)]
    fn rows_of(&self, tag: u32) -> &Rows<'a> {
        match tag {
            TAG_TY => &self.ty,
            TAG_REGION => &self.re,
            _ => &self.ct,
        }
    }

    /// Interns each of `want` (rows of independent children), answering `got(at, node)` for
    /// `want[at]` in order, as group prefetching (blaze-swiss's `Index::find_many` and
    /// blaze-hash's `get_many` do the same, in three phases): in batches of [`INTERN_BATCH`],
    /// every home group's load is started, then each home group's first row of the key's tag
    /// is prefetched, then each row is interned. On a table past the cache a batch waits for
    /// about one group miss and one row miss, not two of each per row. One row goes straight
    /// to [`Tys::intern_node`]: there is nothing to overlap.
    pub(crate) fn intern_many(&mut self, want: &[Want], mut got: impl FnMut(usize, Node)) {
        if let [w] = want {
            got(0, self.intern_node(w.tag, w.kind, w.a, w.b));
            return;
        }
        for (c, chunk) in want.chunks(INTERN_BATCH).enumerate() {
            let mut h = [0u64; INTERN_BATCH];
            for (h, w) in h.iter_mut().zip(chunk) {
                *h = hash::row(w.kind, w.a, w.b);
                self.rows_of(w.tag).index.prefetch(*h);
            }
            for (h, w) in h.iter().zip(chunk) {
                let rows = self.rows_of(w.tag);
                if let Some(id) = rows.index.ahead(*h) {
                    rows.prefetch_row(id);
                }
            }
            for (i, w) in chunk.iter().enumerate() {
                got(c * INTERN_BATCH + i, self.intern_node(w.tag, w.kind, w.a, w.b));
            }
        }
    }

    /// Interns a sub-byte or arbitrary-width integer (`u1`, `u4`, `i4`, `u12`, `u24`, ...).
    #[inline]
    pub fn sub_byte_int(&mut self, sb: crate::quant_ty::SubByteInt) -> Ty {
        self.intern_ty(ty::SUB_BYTE_INT, sb.code(), 0)
    }

    /// Interns a quantized low-precision float (`bf16`, `f8e4m3`, `f8e5m2`; `f16` returns the
    /// canonical preset `Ty::float(FloatTy::F16)`).
    #[inline]
    pub fn small_float(&mut self, sf: crate::quant_ty::SmallFloat) -> Ty {
        if matches!(sf, crate::quant_ty::SmallFloat::F16) {
            Ty::float(FloatTy::F16)
        } else {
            self.intern_ty(ty::SMALL_FLOAT, sf.code(), 0)
        }
    }

    /// Where a list being built in the pool starts: push its elements with
    /// [`Tys::list_push`], then intern it with [`Tys::list_finish`].
    #[inline(always)]
    pub fn list_mark(&self) -> usize {
        self.pool.len()
    }

    #[inline(always)]
    pub fn list_push(&mut self, a: Arg) {
        with alloc = self.alloc { self.pool.push(a); }
    }

    /// Interns the elements pushed since `mark`; a list already in the arena gives its id and
    /// drops the pushed copy. A mark must still be in the uncommitted suffix.
    pub fn list_finish(&mut self, mark: usize) -> List {
        // A stale mark could make a duplicate truncate a previously interned list.
        let last = self.list_start.len() - 1;
        let committed = ix(self.list_start[last]) + ix(self.list_len[last]);
        assert!(committed <= mark && mark <= self.pool.len(), "blaze-ty: invalid list mark");
        let len = self.pool.len() - mark;
        if len == 0 {
            return List::EMPTY;
        }
        let probe = {
            let words = &self.pool[mark..];
            let h = hash::words(words.iter().map(|a| a.0));
            let (pool, starts, lens) = (&self.pool, &self.list_start, &self.list_len);
            self.list_index.probe(h, |id| {
                let i = ix(id);
                let (s, l) = (ix(starts[i]), ix(lens[i]));
                l == len && pool[s..s + l] == *words
            })
        };
        match probe {
            Probe::Found(id) => {
                self.pool.truncate(mark);
                List(id)
            }
            Probe::Vacant(v) => {
                let Some(id) = row(self.list_start.len()) else { full("list") };
                let Some(start) = row(mark) else { full("list pool") };
                let Some(n) = row(len) else { full("list pool") };
                let mut f = Flags::default();
                for i in mark..self.pool.len() {
                    f = f.with_child(self.node_flags(self.pool[i].node()), false);
                }
                with alloc = self.alloc {
                    self.list_start.push(start);
                    self.list_len.push(n);
                    self.list_flags.push(f);
                }
                self.init_list_props(List(id));
                let (pool, starts, lens) = (&self.pool, &self.list_start, &self.list_len);
                self.list_index.fill(v, id, |r| {
                    let i = ix(r);
                    let (s, l) = (ix(starts[i]), ix(lens[i]));
                    hash::words(pool[s..s + l].iter().map(|a| a.0))
                });
                List(id)
            }
        }
    }

    /// Hashes the untagged type words directly, without building an Arg list.
    pub fn intern_ty_slice(&mut self, tys: &[TyId]) -> TyListId {
        if tys.is_empty() {
            return TyListId::EMPTY;
        }
        let lists = &mut self.slices.0;
        let hash = |ts: &[TyId]| hash::words(ts.iter().map(|t| t.index()));
        match self.slice_index.probe(hash(tys), |i| lists.row(ix(i)) == tys) {
            Probe::Found(id) => TyListId(id),
            Probe::Vacant(slot) => {
                let Some(id) = row(lists.len()) else { full("type slices") };
                assert!(tys.iter().all(|ty| ix(ty.index()) < self.ty.len()), "blaze-ty: invalid type slice member");
                let alloc = self.alloc;
                with alloc = alloc { lists.push_slice(tys); }
                self.slice_index.fill(slot, id, |i| hash(lists.row(ix(i))));
                TyListId(id)
            }
        }
    }

    pub fn ty_slice(&self, id: TyListId) -> &[TyId] {
        self.slices.0.row(ix(id.index()))
    }

    pub fn ty_slice_count(&self) -> usize {
        self.slices.0.len()
    }

    /// Interns a list of arguments.
    pub fn mk_list(&mut self, args: &[Arg]) -> List {
        let m = self.list_mark();
        with alloc = self.alloc { self.pool.extend_from_slice(args); }
        self.list_finish(m)
    }

    /// Interns a list of types.
    pub fn mk_ty_list(&mut self, tys: &[Ty]) -> List {
        let m = self.list_mark();
        for t in tys {
            with alloc = self.alloc { self.pool.push(t.arg()); }
        }
        self.list_finish(m)
    }

    /// The item of a key, interned.
    pub fn def(&mut self, key: ItemKey) -> Def {
        let h = item_hash(&key);
        let items = &self.items;
        match self.item_index.probe(h, |id| items[ix(id)] == key) {
            Probe::Found(id) => Def(id),
            Probe::Vacant(v) => {
                let Some(id) = row(self.items.len()) else { full("item") };
                with alloc = self.alloc { self.items.push(key); }
                let items = &self.items;
                self.item_index.fill(v, id, |r| item_hash(&items[ix(r)]));
                Def(id)
            }
        }
    }

    /// The key of an item.
    #[inline]
    pub fn item_key(&self, d: Def) -> ItemKey {
        self.items[ix(d.0)]
    }

    /// The scalar column's index of a value, interned.
    pub(crate) fn scalar(&mut self, v: u128) -> u32 {
        let h = hash::wide(v);
        let scalars = &self.scalars;
        match self.scalar_index.probe(h, |id| scalars[ix(id)] == v) {
            Probe::Found(id) => id,
            Probe::Vacant(slot) => {
                let Some(id) = row(self.scalars.len()) else { full("scalar") };
                with alloc = self.alloc { self.scalars.push(v); }
                let scalars = &self.scalars;
                self.scalar_index.fill(slot, id, |r| hash::wide(scalars[ix(r)]));
                id
            }
        }
    }

    pub(crate) fn scalar_value(&self, i: u32) -> u128 {
        self.scalars[ix(i)]
    }

    // ---- reading -------------------------------------------------------------------------

    /// The node whose bits are `bits` ([`Node::bits`]), if this arena has a row of that class
    /// there: the only way back from bits to a handle, and checked against the class's row
    /// count, so a handle it gives is in bounds for every read. A handle is meaningful only
    /// for the arena that made it: bits from another arena (or another task) may name a row
    /// here that is a different term.
    #[inline(always)]
    pub fn node_at(&self, bits: u32) -> Option<Node> {
        let i = ix(bits >> 2);
        let rows = match bits & 3 {
            TAG_TY => self.ty.len(),
            TAG_REGION => self.re.len(),
            TAG_CONST => self.ct.len(),
            _ => self.list_start.len(),
        };
        if i < rows { Some(Node(bits)) } else { None }
    }

    /// A node's flags.
    #[inline(always)]
    pub fn node_flags(&self, n: Node) -> Flags {
        let i = ix(n.index());
        match n.tag() {
            TAG_TY => self.ty.flags(i),
            TAG_REGION => self.re.flags(i),
            TAG_CONST => self.ct.flags(i),
            _ => self.list_flags[i],
        }
    }

    #[inline(always)]
    pub fn flags(&self, t: Ty) -> Flags {
        self.ty.flags(ix(t.0))
    }

    /// A row of a node's class: `(kind, a, b)`; a list's is `(0, start, len)`.
    #[inline(always)]
    pub fn raw(&self, n: Node) -> (u8, u32, u32) {
        let i = ix(n.index());
        let r = match n.tag() {
            TAG_TY => self.ty.at(i),
            TAG_REGION => self.re.at(i),
            TAG_CONST => self.ct.at(i),
            _ => return (0, self.list_start[i], self.list_len[i]),
        };
        (r.kind, r.a, r.b)
    }

    /// The kind code of a type-arena row.
    #[inline(always)]
    pub fn kind_of(&self, t: Ty) -> u8 {
        self.ty.kind(ix(t.0))
    }

    #[inline(always)]
    pub(crate) fn re_kind_of(&self, r: Region) -> u8 {
        self.re.kind(ix(r.0))
    }

    #[inline(always)]
    pub(crate) fn ct_kind_of(&self, c: Const) -> u8 {
        self.ct.kind(ix(c.0))
    }

    /// The descriptor of a node's kind (a list's: no columns).
    #[inline(always)]
    pub(crate) fn desc(&self, n: Node) -> Desc {
        let i = ix(n.index());
        match n.tag() {
            TAG_TY => kind::ty_d(self.ty.kind(i)),
            TAG_REGION => kind::re_d(self.re.kind(i)),
            TAG_CONST => kind::ct_d(self.ct.kind(i)),
            _ => kind::ct_d(u8::MAX),
        }
    }

    /// A list's elements.
    #[inline(always)]
    pub fn list(&self, l: List) -> &[Arg] {
        let i = ix(l.0);
        let s = ix(self.list_start[i]);
        &self.pool[s..s + ix(self.list_len[i])]
    }

    /// Where a list's elements are in the pool: `(start, len)`. A slice of a list is a span of
    /// the pool ([`Tys::pool_get`] reads it), which is how blaze-solve names lists and their
    /// tails without interning them.
    #[inline(always)]
    pub fn list_span(&self, l: List) -> (u32, u32) {
        (self.list_start[ix(l.0)], self.list_len[ix(l.0)])
    }

    /// The element at position `at` of the list pool; `None` past its end.
    #[inline(always)]
    pub fn pool_get(&self, at: u32) -> Option<Arg> {
        self.pool.get(ix(at)).copied()
    }

    #[inline(always)]
    pub fn list_len(&self, l: List) -> u32 {
        self.list_len[ix(l.0)]
    }

    /// Element `i` of a list.
    #[inline(always)]
    pub fn list_get(&self, l: List, i: u32) -> Option<Arg> {
        self.list(l).get(ix(i)).copied()
    }

    /// The solver's marker bits of a type (`flags::markers`).
    #[inline(always)]
    pub fn markers(&self, t: Ty) -> u32 {
        self.markers[ix(t.0)]
    }

    /// Adds marker bits to a type.
    #[inline(always)]
    pub fn set_markers(&mut self, t: Ty, bits: u32) {
        self.markers[ix(t.0)] |= bits;
    }

    /// How many types (and predicates) the arena holds.
    pub fn type_count(&self) -> usize {
        self.ty.len()
    }

    /// Allocated column and index bytes, counting committed words for compact lists.
    pub fn bytes(&self) -> usize {
        self.ty.bytes()
            + self.props.bytes()
            + self.slice_index.bytes()
            + (self.slices.0.items_len() + self.ty_slice_count()) * 4
            + self.markers.capacity() * 4
            + self.re.bytes()
            + self.ct.bytes()
            + (self.list_start.capacity() + self.list_len.capacity() + self.pool.capacity()) * 4
            + self.list_flags.capacity() * 2
            + self.list_index.bytes()
            + self.items.capacity() * 32
            + self.item_index.bytes()
            + self.scalars.capacity() * 16
            + self.scalar_index.bytes()
    }

    /// A type, read back.
    pub fn ty_kind(&self, t: Ty) -> TyKind {
        let i = ix(t.0);
        let Row { kind: k, a, b, .. } = self.ty.at(i);
        Self::decode_ty(k, a, b, |index| self.scalar_value(index))
    }

    pub(crate) fn decode_ty(k: u8, a: u32, b: u32, scalar: impl FnOnce(u32) -> u128) -> TyKind {
        let na = Node(a);
        let nb = Node(b);
        match k {
            ty::BOOL => TyKind::Bool,
            ty::CHAR => TyKind::Char,
            ty::INT => match IntTy::of_code(a) {
                Some(x) => TyKind::Int(x),
                None => TyKind::NotAType,
            },
            ty::UINT => match UintTy::of_code(a) {
                Some(x) => TyKind::Uint(x),
                None => TyKind::NotAType,
            },
            ty::FLOAT => match FloatTy::of_code(a) {
                Some(x) => TyKind::Float(x),
                None => TyKind::NotAType,
            },
            ty::SUB_BYTE_INT => match crate::quant_ty::SubByteInt::of_code(a) {
                Some(x) => TyKind::SubByteInt(x),
                None => TyKind::NotAType,
            },
            ty::SMALL_FLOAT => match crate::quant_ty::SmallFloat::of_code(a) {
                Some(x) => TyKind::SmallFloat(x),
                None => TyKind::NotAType,
            },
            ty::STR => TyKind::Str,
            ty::NEVER => TyKind::Never,
            ty::ADT => TyKind::Adt(Def(a), nb.list()),
            ty::FOREIGN => TyKind::Foreign(Def(a)),
            ty::ARRAY => TyKind::Array(na.ty(), nb.konst()),
            ty::SLICE => TyKind::Slice(na.ty()),
            ty::PAT => TyKind::Pat(na.ty(), nb.list()),
            ty::PTR => TyKind::RawPtr(na.ty(), Mutability::Not),
            ty::PTR_MUT => TyKind::RawPtr(na.ty(), Mutability::Mut),
            ty::REF => TyKind::Ref(nb.region(), na.ty(), Mutability::Not),
            ty::REF_MUT => TyKind::Ref(nb.region(), na.ty(), Mutability::Mut),
            ty::OUT_REF => TyKind::OutRef(nb.region(), na.ty()),
            ty::FN_DEF => TyKind::FnDef(Def(a), nb.list()),
            ty::FN_PTR => TyKind::FnPtr(na.list(), FnHeader(b)),
            ty::DYNAMIC => TyKind::Dynamic(na.list(), nb.region()),
            ty::CLOSURE => TyKind::Closure(Def(a), nb.list()),
            ty::CORO_CLOSURE => TyKind::CoroutineClosure(Def(a), nb.list()),
            ty::COROUTINE => TyKind::Coroutine(Def(a), nb.list()),
            ty::CORO_WITNESS => TyKind::CoroutineWitness(Def(a), nb.list()),
            ty::TUPLE => TyKind::Tuple(na.list()),
            ty::RECORD => {
                let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = scalar(b).to_le_bytes();
                TyKind::Record(u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]), na.list())
            }
            ty::UNION => TyKind::Union(na.list()),
            ty::PARAM => TyKind::Param(a),
            ty::BOUND => TyKind::Bound(a, b),
            ty::CANONICAL => TyKind::Canonical(a),
            ty::PLACEHOLDER => TyKind::Placeholder(Universe(a), b),
            ty::TY_VAR => TyKind::TyVar(a),
            ty::INT_VAR => TyKind::IntVar(a),
            ty::FLOAT_VAR => TyKind::FloatVar(a),
            ty::ERROR => TyKind::Error,
            _ => match AliasKind::of_kind(k) {
                Some((kind, rigid)) => TyKind::Alias { kind, rigid, def: Def(a), args: nb.list() },
                None => TyKind::NotAType,
            },
        }
    }

    /// A region, read back.
    pub fn region_kind(&self, r: Region) -> RegionKind {
        let i = ix(r.0);
        let Row { kind: k, a, b, .. } = self.re.at(i);
        match k {
            re::EARLY_PARAM => RegionKind::EarlyParam(a),
            re::BOUND => RegionKind::Bound(a, b),
            re::LATE_PARAM => RegionKind::LateParam(Def(a), b),
            re::STATIC => RegionKind::Static,
            re::VAR => RegionKind::Var(a),
            re::PLACEHOLDER => RegionKind::Placeholder(Universe(a), b),
            re::ERASED => RegionKind::Erased,
            re::CANONICAL => RegionKind::Canonical(a),
            _ => RegionKind::Error,
        }
    }

    /// A const, read back.
    pub fn const_kind(&self, c: Const) -> ConstKind {
        let i = ix(c.0);
        let Row { kind: k, a, b, .. } = self.ct.at(i);
        Self::decode_const(k, a, b, |index| self.scalar_value(index))
    }

    pub(crate) fn decode_const(k: u8, a: u32, b: u32, scalar: impl FnOnce(u32) -> u128) -> ConstKind {
        match k {
            ct::PARAM => ConstKind::Param(a),
            ct::VAR => ConstKind::Var(a),
            ct::BOUND => ConstKind::Bound(a, b),
            ct::PLACEHOLDER => ConstKind::Placeholder(Universe(a), b),
            ct::VALUE => ConstKind::Value(Node(a).ty(), scalar(b)),
            ct::UNEVALUATED => ConstKind::Unevaluated(Def(a), Node(b).list()),
            ct::CANONICAL => ConstKind::Canonical(a),
            _ => ConstKind::Error,
        }
    }

    /// A predicate, read back.
    pub fn pred_kind(&self, p: Pred) -> PredKind {
        let i = ix(p.0);
        let Row { kind: k, a, b, .. } = self.ty.at(i);
        let (na, nb) = (Node(a), Node(b));
        let (aa, ab) = (Arg(a), Arg(b));
        match k {
            ty::P_TRAIT => PredKind::Trait(Def(a), nb.list()),
            ty::P_NOT_TRAIT => PredKind::NotTrait(Def(a), nb.list()),
            ty::P_PROJECTION => PredKind::Projection(aa, ab),
            ty::P_REGION_OUTLIVES => PredKind::RegionOutlives(na.region(), nb.region()),
            ty::P_TYPE_OUTLIVES => PredKind::TypeOutlives(na.ty(), nb.region()),
            ty::P_WELL_FORMED => PredKind::WellFormed(aa),
            ty::P_CONST_HAS_TYPE => PredKind::ConstHasType(na.konst(), nb.ty()),
            ty::P_CONST_EVALUATABLE => PredKind::ConstEvaluatable(na.konst()),
            ty::P_SUBTYPE => PredKind::Subtype(na.ty(), nb.ty()),
            ty::P_COERCE => PredKind::Coerce(na.ty(), nb.ty()),
            ty::P_ALIAS_EQ => PredKind::AliasEq(aa, ab),
            ty::P_ALIAS_SUB => PredKind::AliasSub(na.ty(), nb.ty()),
            ty::P_DYN_COMPATIBLE => PredKind::DynCompatible(Def(a)),
            ty::P_NORMALIZES_TO => PredKind::NormalizesTo(aa, ab),
            ty::P_CONST_EQUATE => PredKind::ConstEquate(na.konst(), nb.konst()),
            ty::P_AMBIGUOUS => PredKind::Ambiguous,
            ty::EX_TRAIT => PredKind::ExTrait(Def(a), nb.list()),
            ty::EX_PROJECTION => PredKind::ExProjection(Def(a), nb.list()),
            ty::EX_AUTO => PredKind::ExAuto(Def(a)),
            _ => PredKind::NotAPred,
        }
    }

    /// The predicate a type-arena row is, if it is one: a goal's predicate or a `dyn`'s
    /// existential one (`pred_kind` reads both).
    pub fn as_pred(&self, t: Ty) -> Option<Pred> {
        let k = self.kind_of(t);
        if kind::is_pred(k) || kind::is_existential(k) { Some(Pred(t.0)) } else { None }
    }

    // ---- types ---------------------------------------------------------------------------

    pub fn adt(&mut self, def: Def, args: List) -> Ty {
        self.intern_ty(ty::ADT, def.0, args.node().bits())
    }

    pub fn foreign(&mut self, def: Def) -> Ty {
        self.intern_ty(ty::FOREIGN, def.0, 0)
    }

    pub fn array(&mut self, elem: Ty, len: Const) -> Ty {
        self.intern_ty(ty::ARRAY, elem.node().bits(), len.node().bits())
    }

    /// `[elem; n]` with a `usize` length.
    pub fn array_n(&mut self, elem: Ty, n: u64) -> Ty {
        let len = self.const_value(Ty::uint(UintTy::Usize), u128::from(n));
        self.array(elem, len)
    }

    pub fn slice(&mut self, elem: Ty) -> Ty {
        self.intern_ty(ty::SLICE, elem.node().bits(), 0)
    }

    pub fn ptr(&mut self, pointee: Ty, m: Mutability) -> Ty {
        let k = match m {
            Mutability::Not => ty::PTR,
            Mutability::Mut => ty::PTR_MUT,
        };
        self.intern_ty(k, pointee.node().bits(), 0)
    }

    pub fn reference(&mut self, r: Region, pointee: Ty, m: Mutability) -> Ty {
        let k = match m {
            Mutability::Not => ty::REF,
            Mutability::Mut => ty::REF_MUT,
        };
        self.intern_ty(k, pointee.node().bits(), r.node().bits())
    }

    /// `&'r out pointee`: write-only definite-initialization output reference.
    pub fn out_ref(&mut self, r: Region, pointee: Ty) -> Ty {
        self.intern_ty(ty::OUT_REF, pointee.node().bits(), r.node().bits())
    }

    pub fn fn_def(&mut self, def: Def, args: List) -> Ty {
        self.intern_ty(ty::FN_DEF, def.0, args.node().bits())
    }

    /// A fn pointer: `sig` is the inputs then the output, under the pointer's binder.
    pub fn fn_ptr(&mut self, sig: List, header: FnHeader) -> Ty {
        self.intern_ty(ty::FN_PTR, sig.node().bits(), header.0)
    }

    /// A pattern type over `base` with `ranges`, already canonical (blaze-typeck's
    /// `PortableTys::pattern` makes the form).
    pub fn pat(&mut self, base: Ty, ranges: List) -> Ty {
        self.intern_ty(ty::PAT, base.node().bits(), ranges.node().bits())
    }

    /// `dyn ..`: `preds` are `EX_*` rows (`ex_trait`, `ex_projection`, `ex_auto`), principal
    /// first, in the order the front end sorts them.
    pub fn dynamic(&mut self, preds: List, r: Region) -> Ty {
        self.intern_ty(ty::DYNAMIC, preds.node().bits(), r.node().bits())
    }

    pub fn closure(&mut self, def: Def, args: List) -> Ty {
        self.intern_ty(ty::CLOSURE, def.0, args.node().bits())
    }

    pub fn coroutine_closure(&mut self, def: Def, args: List) -> Ty {
        self.intern_ty(ty::CORO_CLOSURE, def.0, args.node().bits())
    }

    pub fn coroutine(&mut self, def: Def, args: List) -> Ty {
        self.intern_ty(ty::COROUTINE, def.0, args.node().bits())
    }

    pub fn coroutine_witness(&mut self, def: Def, args: List) -> Ty {
        self.intern_ty(ty::CORO_WITNESS, def.0, args.node().bits())
    }

    /// A tuple of the list's types (the list must hold types only).
    pub fn tuple(&mut self, fields: List) -> Ty {
        self.intern_ty(ty::TUPLE, fields.node().bits(), 0)
    }

    /// A structural record of canonical schema hash `schema` and sorted field types `fields`.
    pub fn record(&mut self, schema: u64, fields: List) -> Ty {
        self.record_with_defaults(schema, 0, fields)
    }

    /// A structural record of canonical schema hash `schema`, optional owner-scoped defaults tag
    /// `defaults` (0 = anonymous / no owner-scoped defaults), and sorted field types `fields`.
    /// Structural equality and unification compare only `schema` and `fields`; `defaults` is
    /// carried through type inference so record literals inherit their expected alias's defaults.
    pub fn record_with_defaults(&mut self, schema: u64, defaults: u64, fields: List) -> Ty {
        let packed = u128::from(schema) | (u128::from(defaults) << 64);
        let s = self.scalar(packed);
        self.intern_ty(ty::RECORD, fields.node().bits(), s)
    }

    /// The owner-scoped defaults tag of a `ty::RECORD` (0 for non-records or untagged records).
    pub fn record_defaults_tag(&self, t: Ty) -> u64 {
        let i = ix(t.0);
        let Row { kind: k, b, .. } = self.ty.at(i);
        if k != ty::RECORD {
            return 0;
        }
        let [_, _, _, _, _, _, _, _, b8, b9, b10, b11, b12, b13, b14, b15] = self.scalar_value(b).to_le_bytes();
        u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15])
    }

    /// A structural tagged union of canonical member types `members`.
    pub fn union(&mut self, members: List) -> Ty {
        self.intern_ty(ty::UNION, members.node().bits(), 0)
    }

    pub fn tuple_of(&mut self, fields: &[Ty]) -> Ty {
        let l = self.mk_ty_list(fields);
        self.tuple(l)
    }

    /// An alias not known to be rigid.
    pub fn alias(&mut self, kind: AliasKind, def: Def, args: List) -> Ty {
        self.intern_ty(kind.kind(false), def.0, args.node().bits())
    }

    /// An alias known to be rigid (normalizing it gives itself).
    pub fn rigid_alias(&mut self, kind: AliasKind, def: Def, args: List) -> Ty {
        self.intern_ty(kind.kind(true), def.0, args.node().bits())
    }

    pub fn param(&mut self, index: u32) -> Ty {
        self.intern_ty(ty::PARAM, index, 0)
    }

    /// A bound type variable `debruijn` binders up.
    pub fn bound(&mut self, debruijn: u32, var: u32) -> Ty {
        self.intern_ty(ty::BOUND, debruijn, var)
    }

    pub fn placeholder(&mut self, u: Universe, var: u32) -> Ty {
        self.intern_ty(ty::PLACEHOLDER, u.0, var)
    }

    pub(crate) fn ty_var(&mut self, v: u32) -> Ty {
        self.intern_ty(ty::TY_VAR, v, 0)
    }

    pub(crate) fn int_var(&mut self, v: u32) -> Ty {
        self.intern_ty(ty::INT_VAR, v, 0)
    }

    pub(crate) fn float_var(&mut self, v: u32) -> Ty {
        self.intern_ty(ty::FLOAT_VAR, v, 0)
    }

    // ---- `dyn` predicates ----------------------------------------------------------------

    /// The principal trait of a `dyn`: its arguments without `Self`.
    pub fn ex_trait(&mut self, def: Def, args: List) -> Ty {
        self.intern_ty(ty::EX_TRAIT, def.0, args.node().bits())
    }

    /// `Assoc = term` of a `dyn`: the args without `Self`, then the term last.
    pub fn ex_projection(&mut self, def: Def, args_then_term: List) -> Ty {
        self.intern_ty(ty::EX_PROJECTION, def.0, args_then_term.node().bits())
    }

    pub fn ex_auto(&mut self, def: Def) -> Ty {
        self.intern_ty(ty::EX_AUTO, def.0, 0)
    }

    // ---- regions -------------------------------------------------------------------------

    pub fn re_early_param(&mut self, index: u32) -> Region {
        self.intern_re(re::EARLY_PARAM, index, 0)
    }

    pub fn re_bound(&mut self, debruijn: u32, var: u32) -> Region {
        self.intern_re(re::BOUND, debruijn, var)
    }

    pub fn re_late_param(&mut self, scope: Def, var: u32) -> Region {
        self.intern_re(re::LATE_PARAM, scope.0, var)
    }

    pub fn re_placeholder(&mut self, u: Universe, var: u32) -> Region {
        self.intern_re(re::PLACEHOLDER, u.0, var)
    }

    pub(crate) fn re_var(&mut self, v: u32) -> Region {
        self.intern_re(re::VAR, v, 0)
    }

    // ---- consts --------------------------------------------------------------------------

    pub fn const_param(&mut self, index: u32) -> Const {
        self.intern_ct(ct::PARAM, index, 0)
    }

    pub fn const_bound(&mut self, debruijn: u32, var: u32) -> Const {
        self.intern_ct(ct::BOUND, debruijn, var)
    }

    pub fn const_placeholder(&mut self, u: Universe, var: u32) -> Const {
        self.intern_ct(ct::PLACEHOLDER, u.0, var)
    }

    /// A value of a type: its bits, as the front end lays out a scalar (or the id of a
    /// value tree the front end keeps).
    pub fn const_value(&mut self, t: Ty, bits: u128) -> Const {
        let s = self.scalar(bits);
        self.intern_ct(ct::VALUE, t.node().bits(), s)
    }

    pub fn const_unevaluated(&mut self, def: Def, args: List) -> Const {
        self.intern_ct(ct::UNEVALUATED, def.0, args.node().bits())
    }

    pub(crate) fn const_var(&mut self, v: u32) -> Const {
        self.intern_ct(ct::VAR, v, 0)
    }

    // ---- predicates ----------------------------------------------------------------------

    fn pred(&mut self, kind: u8, a: u32, b: u32) -> Pred {
        Pred(self.intern_ty(kind, a, b).0)
    }

    /// `args[0]: Trait<args[1..]>`.
    pub fn pred_trait(&mut self, def: Def, args: List) -> Pred {
        self.pred(ty::P_TRAIT, def.0, args.node().bits())
    }

    pub fn pred_not_trait(&mut self, def: Def, args: List) -> Pred {
        self.pred(ty::P_NOT_TRAIT, def.0, args.node().bits())
    }

    /// `alias == term` as a clause (rustc's `ProjectionPredicate`); `alias` is an alias type
    /// or an unevaluated const.
    pub fn pred_projection(&mut self, alias: Arg, term: Arg) -> Pred {
        self.pred(ty::P_PROJECTION, alias.0, term.0)
    }

    /// `longer: shorter`.
    pub fn pred_region_outlives(&mut self, longer: Region, shorter: Region) -> Pred {
        self.pred(ty::P_REGION_OUTLIVES, longer.node().bits(), shorter.node().bits())
    }

    pub fn pred_type_outlives(&mut self, t: Ty, r: Region) -> Pred {
        self.pred(ty::P_TYPE_OUTLIVES, t.node().bits(), r.node().bits())
    }

    pub fn pred_well_formed(&mut self, a: Arg) -> Pred {
        self.pred(ty::P_WELL_FORMED, a.0, 0)
    }

    pub fn pred_const_has_type(&mut self, c: Const, t: Ty) -> Pred {
        self.pred(ty::P_CONST_HAS_TYPE, c.node().bits(), t.node().bits())
    }

    pub fn pred_const_evaluatable(&mut self, c: Const) -> Pred {
        self.pred(ty::P_CONST_EVALUATABLE, c.node().bits(), 0)
    }

    /// `a <: b`.
    pub fn pred_subtype(&mut self, a: Ty, b: Ty) -> Pred {
        self.pred(ty::P_SUBTYPE, a.node().bits(), b.node().bits())
    }

    pub fn pred_coerce(&mut self, a: Ty, b: Ty) -> Pred {
        self.pred(ty::P_COERCE, a.node().bits(), b.node().bits())
    }

    pub fn pred_alias_eq(&mut self, a: Arg, b: Arg) -> Pred {
        self.pred(ty::P_ALIAS_EQ, a.0, b.0)
    }

    pub fn pred_alias_sub(&mut self, a: Ty, b: Ty) -> Pred {
        self.pred(ty::P_ALIAS_SUB, a.node().bits(), b.node().bits())
    }

    pub fn pred_dyn_compatible(&mut self, def: Def) -> Pred {
        self.pred(ty::P_DYN_COMPATIBLE, def.0, 0)
    }

    pub fn pred_normalizes_to(&mut self, alias: Arg, term: Arg) -> Pred {
        self.pred(ty::P_NORMALIZES_TO, alias.0, term.0)
    }

    pub fn pred_const_equate(&mut self, a: Const, b: Const) -> Pred {
        self.pred(ty::P_CONST_EQUATE, a.node().bits(), b.node().bits())
    }

    pub fn pred_ambiguous(&mut self) -> Pred {
        self.pred(ty::P_AMBIGUOUS, 0, 0)
    }
}

#[cfg(test)]
#[test]
#[should_panic(expected = "invalid integer payload")]
fn raw_integer_rows_must_have_a_nonstandard_width() {
    let mut tys = Tys::new_in(blaze_own::testing::heap().alloc());
    tys.intern_ty(ty::SUB_BYTE_INT, 8, 0);
}

#[cfg(test)]
#[test]
fn item_hash_uses_the_crate_prefix_and_suffix() {
    let base = item_hash(&ItemKey(blaze_id::ContentId([0; 32])));
    for i in 0..32 {
        let mut bytes = [0; 32];
        bytes[i] = 1;
        assert_ne!(item_hash(&ItemKey(blaze_id::ContentId(bytes))), base);
    }
}

#[cfg(test)]
#[test]
#[should_panic(expected = "invalid type slice member")]
fn homogeneous_slices_reject_missing_rows() {
    let mut tys = Tys::new_in(blaze_own::testing::heap().alloc());
    tys.intern_ty_slice(&[Ty(Ty::PRESET)]);
}

#[cfg(test)]
#[test]
#[should_panic(expected = "blaze-ty: invalid list mark")]
fn stale_mark_cannot_truncate_an_interned_list() {
    let mut tys = Tys::new_in(blaze_own::testing::heap().alloc());
    let mark = tys.list_mark();
    tys.list_push(Ty::BOOL.arg());
    tys.list_finish(mark);
    tys.list_finish(mark);
}

#[cfg(test)]
mod fn_header_tests {
    use super::{BoundVarsOverflow, FnHeader};
    use crate::effect_ty::EffectSet;

    #[test]
    fn checked_header_preserves_the_largest_binder_and_reports_overflow() {
        const MAX: Result<FnHeader, BoundVarsOverflow> = FnHeader::try_new(0, false, false, 0x07ff);
        assert_eq!(MAX.map(FnHeader::bound_vars), Ok(0x07ff));
        for bound_vars in [0x0800, u16::MAX] {
            assert_eq!(FnHeader::try_new(0, false, false, bound_vars), Err(BoundVarsOverflow { bound_vars }));
        }
    }

    /// Every one of the 1024 rows round-trips, a row replaces the one before it whole (bits
    /// 11..21 including `device`, `convergent`, `fs`, and `net`), and no other field moves.
    #[test]
    fn every_row_round_trips_and_replaces_the_last() {
        let base = FnHeader::new(0xA5, true, true, 0x06EF);
        for bits in 0u16..=EffectSet::ALL_HOST_AND_DEVICE.bits() {
            let row = EffectSet::from_bits(bits);
            let h = base.with_effects(EffectSet::ALL_HOST_AND_DEVICE).with_effects(row);
            assert_eq!(h.declared_effects(), Some(row), "row {bits:#012b}");
            assert_eq!((h.abi(), h.is_unsafe(), h.c_variadic(), h.bound_vars()), (0xA5, true, true, 0x06EF));
        }
        // An unmarked header is the word it always was.
        assert_eq!(FnHeader::new(0xA5, true, true, 0x06EF).declared_effects(), None);
        assert_eq!(FnHeader::RUST.with_effects(EffectSet::PURE).0, 1 << 10);
    }
}
