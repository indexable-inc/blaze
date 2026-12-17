//! blaze-solve's `Tys` over blaze-ty's arena: the one term store of a body's check.
//!
//! Handles: a solver `Ty` is a blaze-ty node's bits (its class in the low two bits: type,
//! region, const), so `kind` reads the row its class names. A solver `List` is a span of
//! blaze-ty's list pool, `start` the pool position (`Tys::list_span`), so a list's tail (a
//! closure's or a `dyn` projection's) is a span too and is never interned to be named. A solver
//! `Def` is the item's 128-bit key; blaze-ty's item column holds it in bytes 0..16 of its
//! `ItemKey`, the rest zero ([`item_key`], [`def_of`]).
//!
//! Sorts: the solver's terms are one sort, blaze-ty's three. Higher-ranked lifetimes
//! instantiate as rigid region placeholders in goals and region variables in candidates.
//! Invariant relations emit outlives edges, which we solve as equalities under the same
//! snapshot as the arena's type and const bindings. A child of the wrong
//! sort (a type as a reference's region) is `Malformed::Sort`, never coerced (rule 3).
//!
//! Variables: the solver's variable index is unique across kinds: blaze-ty's index times 8
//! plus the kind's code ([`var_index`]). Region bindings record their positions interleaved
//! with blaze-ty's binding log, so fulfillment cursors remain valid across later bindings.

use blaze_own::{Alloc, Vec};
use blaze_solve::error::{Malformed, Met, SolveError};
use blaze_solve::term::{
    self as s, AliasKind as SAlias, Def as SDef, Flags as SFlags, List as SList, Markers, Rigid, Ty as STy,
    TyKind as K, Var as SVar, VarKind as SVarKind,
};
use blaze_solve::tys::Relate;
use blaze_ty::{
    AliasKind, AllInvariant, Arg, Const, ConstKind, FloatTy, FnHeader, IntTy, List, Mutability, Node, PredKind,
    Region, RegionKind, Ty, TyCx, TyKind, UintTy, Universe, VarId, VarKind,
};

impl super::InferCtxIn<'_, '_> {
    /// Retain the binder so each use of a higher-ranked assumption gets fresh regions.
    pub(crate) fn assume_bound(&mut self, goal: crate::ty::Goal, binders: u32) {
        let pred = self.pred(goal);
        self.env_clauses.push(blaze_solve::assembly::Clause { pred, bound: binders });
        self.env = None;
    }
}

// Solver-created slots are dense, starting at zero. Keep them verbatim so
// assembly and fold can index their binder lists. Canonical words include
// the entire slot but interpret the universe and depth independently.
use s::CONST_SLOT;
const INDIRECT: u32 = 1 << 30;
const _: () = assert!(blaze_solve::canon::MAX_VARS < INDIRECT);

// ReParam has no field for a late parameter's defining scope. Keep its
// whole interned identity in a separate range from ordinary early slots.
const SCOPED_PARAM: u32 = 1 << 31;

// A raw arena slot may use all 32 bits. Escape only those oversized slots
// via the arena's 30-bit row index, retaining the sort in either encoding.
fn slot(n: Node, v: u32) -> u32 {
    let sort = if n.as_const().is_some() { CONST_SLOT } else { 0 };
    sort | if v < INDIRECT { v } else { INDIRECT | n.index() }
}

/// The solver's view of one task's blaze-ty context.
pub struct Terms<'a> {
    pub cx: TermCx<'a>,
    /// List interning scratch shared with typeck. Each writer clears it before use.
    pub(super) args: Vec<Arg, Alloc<'a>>,
    /// Scratch: the goals relating emitted.
    goals: Vec<blaze_ty::Pred, Alloc<'a>>,
}

/// Track typeck and solver probes together so only live marks reach the arena.
pub struct TermCx<'a> {
    arena: TyCx<'a>,
    probes: Vec<TermsSnapshot, Alloc<'a>>,
    re_binds: Vec<RegionClass, Alloc<'a>>,
    /// (position in the combined binding log, former region root). Commit retains
    /// these entries for wakeups even after the outermost snapshot closes.
    re_log: Vec<(u32, u32), Alloc<'a>>,
}

#[derive(Clone, Copy)]
struct RegionClass {
    link: Option<Region>,
    size: u32,
}

#[derive(Clone, Copy)]
pub struct TermsSnapshot {
    ty: blaze_ty::Snapshot,
    re_log: usize,
    probes: usize,
}

impl<'a> core::ops::Deref for TermCx<'a> {
    type Target = TyCx<'a>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl<'a> core::ops::DerefMut for TermCx<'a> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.arena
    }
}

impl TermCx<'_> {
    fn mark(&mut self) -> TermsSnapshot {
        let s = TermsSnapshot { ty: self.arena.snapshot(), re_log: self.re_log.len(), probes: self.probes.len() };
        self.probes.push(s);
        s
    }

    fn rewind(&mut self, s: TermsSnapshot) {
        if self.probes.get(s.probes).map(|p| p.ty) != Some(s.ty) {
            return;
        }
        self.arena.rollback_to(s.ty);
        self.probes.truncate(s.probes);
        for &(_, v) in self.re_log.iter().skip(s.re_log).rev() {
            let Some(class) = self.re_binds.get_mut(crate::u32_to_usize(v)) else { continue };
            let Some(link) = class.link.take() else { continue };
            let size = class.size;
            if let RegionKind::Var(root) = self.arena.tys.region_kind(link) {
                if let Some(parent) = self.re_binds.get_mut(crate::u32_to_usize(root)) {
                    parent.size = parent.size.saturating_sub(size);
                }
            }
        }
        self.re_log.truncate(s.re_log);
    }

    fn keep(&mut self, s: TermsSnapshot) {
        if self.probes.last().map(|p| p.ty) != Some(s.ty) {
            return;
        }
        self.arena.commit(s.ty);
        self.probes.truncate(s.probes);
    }

    pub fn snapshot(&mut self) -> blaze_ty::Snapshot {
        self.mark().ty
    }

    pub fn rollback_to(&mut self, ty: blaze_ty::Snapshot) -> bool {
        if let Some(&s) = self.probes.iter().rev().find(|s| s.ty == ty) {
            self.rewind(s);
            true
        } else {
            false
        }
    }

    pub fn commit(&mut self, ty: blaze_ty::Snapshot) {
        if let Some(&s) = self.probes.last().filter(|s| s.ty == ty) {
            self.keep(s);
        }
    }
}

/// The arena key of a solver def.
pub fn item_key(d: u128) -> blaze_id::ItemKey {
    let mut b = [0u8; 32];
    for (byte, src) in b.iter_mut().zip(d.to_le_bytes()) {
        *byte = src;
    }
    blaze_id::ItemKey(blaze_ids::ContentId(b))
}

/// The solver def of an arena key (bytes 0..16).
pub fn def_of(k: blaze_id::ItemKey) -> u128 {
    let mut lo = [0u8; 16];
    for (byte, src) in lo.iter_mut().zip(k.0.0) {
        *byte = src;
    }
    u128::from_le_bytes(lo)
}

const fn kind_code(k: VarKind) -> u32 {
    match k {
        VarKind::Ty => 0,
        VarKind::Int => 1,
        VarKind::Float => 2,
        VarKind::Region => 3,
        VarKind::Const => 4,
    }
}

/// Unique across kinds. The reserved kind code 7 marks an unrepresentable index.
pub const fn var_index(v: VarId) -> u32 {
    if v.index > u32::MAX / 8 {
        return u32::MAX;
    }
    v.index * 8 + kind_code(v.kind)
}

/// The blaze-ty variable of a solver index.
pub const fn var_of_index(i: u32) -> Option<VarId> {
    let kind = match i % 8 {
        0 => VarKind::Ty,
        1 => VarKind::Int,
        2 => VarKind::Float,
        3 => VarKind::Region,
        4 => VarKind::Const,
        _ => return None,
    };
    Some(VarId { kind, index: i / 8 })
}

fn svar(kind: VarKind, index: u32) -> K {
    let sk = match kind {
        VarKind::Ty => SVarKind::Ty,
        VarKind::Int => SVarKind::Int,
        VarKind::Float => SVarKind::Float,
        VarKind::Region => SVarKind::Region,
        VarKind::Const => SVarKind::Const,
    };
    let index = var_index(VarId { kind, index });
    if index == u32::MAX { K::Error } else { K::Infer(SVar { kind: sk, index }) }
}

pub(crate) fn s_int(i: IntTy) -> s::IntTy {
    match i {
        IntTy::Isize => s::IntTy::Isize,
        IntTy::I8 => s::IntTy::I8,
        IntTy::I16 => s::IntTy::I16,
        IntTy::I32 => s::IntTy::I32,
        IntTy::I64 => s::IntTy::I64,
        IntTy::I128 => s::IntTy::I128,
    }
}

pub(crate) fn mk_int(tys: &mut blaze_ty::Tys<'_>, i: s::IntTy) -> Ty {
    match i {
        s::IntTy::Isize => Ty::int(IntTy::Isize),
        s::IntTy::I8 => Ty::int(IntTy::I8),
        s::IntTy::I16 => Ty::int(IntTy::I16),
        s::IntTy::I32 => Ty::int(IntTy::I32),
        s::IntTy::I64 => Ty::int(IntTy::I64),
        s::IntTy::I128 => Ty::int(IntTy::I128),
        s::IntTy::Bits(w) => match blaze_ty::SubByteInt::signed(w.get()) {
            Some(sb) => tys.sub_byte_int(sb),
            None => Ty::ERROR,
        },
    }
}

pub(crate) fn s_uint(i: UintTy) -> s::UintTy {
    match i {
        UintTy::Usize => s::UintTy::Usize,
        UintTy::U8 => s::UintTy::U8,
        UintTy::U16 => s::UintTy::U16,
        UintTy::U32 => s::UintTy::U32,
        UintTy::U64 => s::UintTy::U64,
        UintTy::U128 => s::UintTy::U128,
    }
}

pub(crate) fn mk_uint(tys: &mut blaze_ty::Tys<'_>, i: s::UintTy) -> Ty {
    match i {
        s::UintTy::Usize => Ty::uint(UintTy::Usize),
        s::UintTy::U8 => Ty::uint(UintTy::U8),
        s::UintTy::U16 => Ty::uint(UintTy::U16),
        s::UintTy::U32 => Ty::uint(UintTy::U32),
        s::UintTy::U64 => Ty::uint(UintTy::U64),
        s::UintTy::U128 => Ty::uint(UintTy::U128),
        s::UintTy::Bits(w) => match blaze_ty::SubByteInt::unsigned(w.get()) {
            Some(sb) => tys.sub_byte_int(sb),
            None => Ty::ERROR,
        },
    }
}

pub(crate) fn s_float(f: FloatTy) -> s::FloatTy {
    match f {
        FloatTy::F16 => s::FloatTy::F16,
        FloatTy::F32 => s::FloatTy::F32,
        FloatTy::F64 => s::FloatTy::F64,
        FloatTy::F128 => s::FloatTy::F128,
    }
}

pub(crate) fn b_float(f: s::FloatTy) -> FloatTy {
    match f {
        s::FloatTy::F16 => FloatTy::F16,
        s::FloatTy::F32 => FloatTy::F32,
        s::FloatTy::F64 => FloatTy::F64,
        s::FloatTy::F128 => FloatTy::F128,
    }
}

/// The solver's type of a const value of type `t`; `None` when `t` is not one a const generic
/// may have (the Reference, "Const generics": integers, `char` and `bool`).
pub(crate) fn s_val_ty(t: TyKind) -> Option<s::ValTy> {
    match t {
        TyKind::Bool => Some(s::ValTy::Bool),
        TyKind::Char => Some(s::ValTy::Char),
        TyKind::Int(i) => Some(s::ValTy::Int(s_int(i))),
        TyKind::Uint(u) => Some(s::ValTy::Uint(s_uint(u))),
        TyKind::SubByteInt(sb) => {
            if sb.is_signed() {
                s::IntTy::bits(sb.bit_width()).map(s::ValTy::Int)
            } else {
                s::UintTy::bits(sb.bit_width()).map(s::ValTy::Uint)
            }
        }
        TyKind::Float(_) | TyKind::SmallFloat(_) | TyKind::Str | TyKind::Never
        | TyKind::Adt(..) | TyKind::Foreign(_) | TyKind::Array(..) | TyKind::Slice(_)
        | TyKind::Pat(..) | TyKind::RawPtr(..) | TyKind::Ref(..) | TyKind::OutRef(..)
        | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Dynamic(..) | TyKind::Closure(..)
        | TyKind::CoroutineClosure(..) | TyKind::Coroutine(..) | TyKind::CoroutineWitness(..)
        | TyKind::Tuple(_) | TyKind::Record(..) | TyKind::Union(_) | TyKind::Alias { .. }
        | TyKind::Param(_) | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Placeholder(..)
        | TyKind::TyVar(_) | TyKind::IntVar(_) | TyKind::FloatVar(_) | TyKind::Error
        | TyKind::NotAType => None,
    }
}

/// blaze-ty's type of a solver const value's type.
pub(crate) fn b_val_ty(tys: &mut blaze_ty::Tys<'_>, t: s::ValTy) -> Ty {
    match t {
        s::ValTy::Bool => Ty::BOOL,
        s::ValTy::Char => Ty::CHAR,
        s::ValTy::Int(i) => mk_int(tys, i),
        s::ValTy::Uint(u) => mk_uint(tys, u),
        // Interned with its definition by the one caller that sees one (`K::ConstValue`).
        s::ValTy::Enum(_) => Ty::ERROR,
    }
}

/// blaze-ty's fn pointer header from the solver's: the ABI's numbering is
/// `FnPtrHeader::bits`'s low six bits (blaze-ty: "the ABI's numbering is the front end's").
pub(super) fn b_header(h: s::FnPtrHeader, bound_vars: u16) -> FnHeader {
    FnHeader::new(h.bits() & 0x3f, h.safety == s::Safety::Unsafe, h.c_variadic, bound_vars)
}

/// The inverse of [`b_header`]. Unknown ABI codes have no solver representation.
pub(crate) fn s_header(h: FnHeader) -> Option<s::FnPtrHeader> {
    if h.abi() >= 0x40 {
        return None;
    }
    let bits = h.abi() | if h.c_variadic() { 0x40 } else { 0 } | if h.is_unsafe() { 0x80 } else { 0 };
    s::FnPtrHeader::from_bits(bits)
}

fn s_mut(m: Mutability) -> s::Mutbl {
    match m {
        Mutability::Not => s::Mutbl::Not,
        Mutability::Mut => s::Mutbl::Mut,
    }
}

fn b_mut(m: s::Mutbl) -> Mutability {
    match m {
        s::Mutbl::Not => Mutability::Not,
        s::Mutbl::Mut => Mutability::Mut,
    }
}

fn s_alias(k: AliasKind) -> SAlias {
    match k {
        AliasKind::Projection => SAlias::Projection,
        AliasKind::Inherent => SAlias::Inherent,
        AliasKind::Opaque => SAlias::Opaque,
        AliasKind::Free => SAlias::Free,
    }
}

/// `term` refused where another sort was wanted: `met` is what it held, the caller's line says
/// which question refused it (the solver's driver adds the goal).
#[track_caller]
fn sort(term: u32, met: Met) -> SolveError {
    SolveError::Malformed(Malformed::Sort { term, met, at: core::panic::Location::caller(), goal: None })
}

/// What a node is, for `Malformed::Sort`.
fn met(n: Node) -> Met {
    if n.as_ty().is_some() {
        Met::Ty
    } else if n.as_region().is_some() {
        Met::Region
    } else if n.as_const().is_some() {
        Met::Const
    } else {
        Met::List
    }
}

impl<'a> Terms<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Terms<'a> {
        Terms {
            cx: TermCx {
                arena: TyCx::new_in(alloc),
                probes: Vec::new_in(alloc),
                re_binds: Vec::new_in(alloc),
                re_log: Vec::new_in(alloc),
            },
            args: Vec::new_in(alloc),
            goals: Vec::new_in(alloc),
        }
    }

    pub(super) fn oversized(&self, max_bytes: usize, max_rows: usize) -> bool {
        self.cx.bytes() > max_bytes || self.args.capacity() > max_rows || self.goals.capacity() > max_rows
            || self.cx.re_binds.capacity() > max_rows || self.cx.re_log.capacity() > max_rows
            || self.cx.probes.capacity() > max_rows
    }

    /// Only the variable tables have a public rewind. Recreate the interner so even
    /// numeric node handles, item metadata and type properties match a fresh context.
    pub(super) fn reset_body(&mut self, alloc: Alloc<'a>, root: blaze_ty::VarSnapshot) {
        self.cx.vars.rollback_to(root);
        let mut fresh = TyCx::new_in(alloc);
        core::mem::swap(&mut fresh.vars, &mut self.cx.vars);
        self.cx.arena = fresh;
        self.args.clear();
        self.goals.clear();
        self.cx.probes.clear();
        self.cx.re_binds.clear();
        self.cx.re_log.clear();
    }

    #[track_caller]
    fn node(&self, t: STy) -> Result<Node, SolveError> {
        use blaze_ty::Flags;

        let Some(n) = self.cx.tys.node_at(t.0) else { return Err(sort(t.0, Met::Nothing)) };
        // A rollback drops variable slots but leaves the corresponding rows interned.
        // Reject stale handles before probe or unification indexes a variable table.
        if self.cx.tys.node_flags(n).has(Flags::TY_INFER | Flags::CT_INFER | Flags::RE_INFER) {
            let kind = blaze_solve::Tys::kind(self, t);
            if kind == K::Error {
                return Err(sort(t.0, met(n)));
            }
            if let K::Infer(v) = kind {
                let Some(id) = var_of_index(v.index) else { return Err(sort(t.0, Met::Nothing)) };
                if crate::u32_to_usize(id.index) >= self.cx.vars.var_count(id.kind) {
                    return Err(sort(t.0, Met::Nothing));
                }
            }
        }
        Ok(n)
    }

    /// Arena rows survive rollback. Check the entire inference-bearing DAG before
    /// letting blaze-ty follow any variable slots, including those under binders.
    pub(super) fn live_node(&self, t: STy) -> Result<Node, SolveError> {
        use blaze_solve::Tys as _;
        use blaze_ty::Flags;
        use s::Children;

        let root = self.node(t)?;
        let has_vars = |n| self.cx.tys.node_flags(n).has(Flags::TY_INFER | Flags::CT_INFER | Flags::RE_INFER);
        if !has_vars(root) || matches!(self.kind(t), K::Infer(_)) {
            return Ok(root);
        }
        let alloc = self.cx.tys.allocator();
        let mut work = crate::scratch_vec::<STy>(alloc);
        let mut seen = blaze_hash::HashSet::<u32, Alloc<'_>>::new_in(alloc);
        with alloc = alloc { work.push(t); }
        while let Some(term) = work.pop() {
            if !seen.insert(term.0) {
                continue;
            }
            let n = self.node(term)?;
            if !has_vars(n) {
                continue;
            }
            // Solver constants omit the arena's value type.
            if let Some(c) = n.as_const() {
                if let ConstKind::Value(ty, _) = self.cx.tys.const_kind(c) {
                    with alloc = alloc { work.push(STy(ty.node().bits())); }
                }
            }
            let children = s::children(self.kind(term));
            match children {
                Children::None => {}
                Children::One(x) => with alloc = alloc { work.push(x); },
                Children::Two(x, y) => {
                    with alloc = alloc { work.push(x); }
                    with alloc = alloc { work.push(y); }
                }
                Children::List(l) | Children::ListThen(l, _) => {
                    for i in 0..l.len {
                        with alloc = alloc { work.push(self.list_get(l, i)); }
                    }
                    if let Children::ListThen(_, x) = children {
                        with alloc = alloc { work.push(x); }
                    }
                }
            }
        }
        Ok(root)
    }

    /// The node of `t`, refused as `Sort` (naming what it held) unless `want` takes it.
    #[track_caller]
    fn node_as<X>(&self, t: STy, want: fn(Node) -> Option<X>) -> Result<X, SolveError> {
        let n = self.node(t)?;
        match want(n) {
            Some(x) => Ok(x),
            None => Err(sort(t.0, met(n))),
        }
    }

    #[track_caller]
    pub(crate) fn ty(&self, t: STy) -> Result<Ty, SolveError> {
        self.node_as(t, Node::as_ty)
    }

    #[track_caller]
    fn region(&self, t: STy) -> Result<Region, SolveError> {
        self.node_as(t, Node::as_region)
    }

    #[track_caller]
    fn konst(&self, t: STy) -> Result<Const, SolveError> {
        self.node_as(t, Node::as_const)
    }

    fn sdef(&self, d: blaze_ty::Def) -> SDef {
        SDef(def_of(self.cx.tys.item_key(d)))
    }

    pub(crate) fn bdef(&mut self, d: SDef) -> blaze_ty::Def {
        self.cx.tys.def(item_key(d.0))
    }

    pub(crate) fn slist(&self, l: List) -> SList {
        let (start, len) = self.cx.tys.list_span(l);
        if len == 0 { SList::EMPTY } else { SList { start, len } }
    }

    /// The arena list of a solver list (interned: equal elements give the arena's own list).
    pub(crate) fn blist(&mut self, l: SList) -> Result<List, SolveError> {
        self.read_args(l)?;
        Ok(self.cx.tys.mk_list(&self.args))
    }

    fn read_args(&mut self, l: SList) -> Result<(), SolveError> {
        self.args.clear();
        let end = l.start.checked_add(l.len).ok_or(sort(l.start, Met::Nothing))?;
        for at in l.start..end {
            let a = self.cx.tys.pool_get(at).ok_or(sort(at, Met::Nothing))?;
            self.args.push(a);
        }
        Ok(())
    }

    /// The list `l` without its last element, as a span.
    fn init(l: SList) -> SList {
        if l.len <= 1 { SList::EMPTY } else { SList { start: l.start, len: l.len - 1 } }
    }

    fn last(&self, l: SList) -> STy {
        match l.len.checked_sub(1).and_then(|i| l.start.checked_add(i)).and_then(|at| self.cx.tys.pool_get(at)) {
            Some(a) => STy(a.bits()),
            None => STy::NONE,
        }
    }

    /// Infer a portable signature's binder or validate an explicit one.
    /// A nested function or existential predicate introduces its own De Bruijn level.
    pub(super) fn fn_ptr(
        &mut self, io: List, h: s::FnPtrHeader, declared: Option<blaze_solve::tys::FnBinder>,
    ) -> Result<Ty, SolveError> {
        use blaze_solve::Tys as _;
        use s::Children;

        // Even nullary signatures contain an output. The shared list pool
        // also stores consts, regions and existential rows, none valid here.
        let args = self.cx.tys.list(io);
        if args.is_empty() {
            return Err(sort(io.node().bits(), Met::List));
        }
        for &arg in args {
            let Some(ty) = arg.ty() else { return Err(sort(arg.bits(), met(arg.node()))) };
            if self.cx.tys.as_pred(ty).is_some() {
                return Err(sort(arg.bits(), Met::Ty));
            }
        }
        let mut count = 0;
        if self.cx.tys.node_flags(io.node()).outer_binder() != 0 {
            let alloc = self.cx.tys.allocator();
            let mut seen = blaze_hash::HashSet::new_in(alloc);
            let mut work = crate::scratch_vec(alloc);
            let sig = self.slist(io);
            // Count scheduled edges as well as distinct nodes. Nested binders
            // can reach the same DAG node at many different depths.
            let limit = || SolveError::Limit(blaze_solve::error::Limit::Walk);
            let mut fuel = blaze_solve::fold::MAX_WALK.checked_sub(crate::u32_to_usize(sig.len)).ok_or_else(limit)?;
            for i in 0..sig.len {
                with alloc = alloc { work.push((self.list_get(sig, i), 0u32)); }
            }
            while let Some((t, depth)) = work.pop() {
                if !self.cx.tys.node_flags(self.node(t)?).escapes(depth) || !seen.insert((t.0, depth)) {
                    continue;
                }
                let k = self.kind(t);
                if let K::ReBound(d, v) | K::Bound(d, v) = k {
                    if d == depth {
                        let index = if matches!(k, K::Bound(..)) { self.raw_slot(v, true)? } else { v };
                        if index >= 0x07ff {
                            return Err(SolveError::Limit(blaze_solve::error::Limit::Arena));
                        }
                        let value = index + 1;
                        count = count.max(u16::try_from(value)
                            .map_err(|cause| SolveError::Malformed(Malformed::PortableWidth { value, cause }))?);
                    }
                }
                let next = depth.checked_add(u32::from(matches!(k, K::FnPtr(..) | K::ExTrait(..) | K::ExProj(..))))
                    .ok_or_else(limit)?;
                let children = s::children(k);
                match children {
                    Children::None => {}
                    Children::One(x) => {
                        fuel = fuel.checked_sub(1).ok_or_else(limit)?;
                        with alloc = alloc { work.push((x, next)); }
                    }
                    Children::Two(x, y) => {
                        fuel = fuel.checked_sub(2).ok_or_else(limit)?;
                        with alloc = alloc { work.push((x, next)); }
                        with alloc = alloc { work.push((y, next)); }
                    }
                    Children::List(l) | Children::ListThen(l, _) => {
                        fuel = fuel.checked_sub(crate::u32_to_usize(l.len)).ok_or_else(limit)?;
                        for i in 0..l.len {
                            with alloc = alloc { work.push((self.list_get(l, i), next)); }
                        }
                        if let Children::ListThen(_, x) = children {
                            fuel = fuel.checked_sub(1).ok_or_else(limit)?;
                            with alloc = alloc { work.push((x, next)); }
                        }
                    }
                }
            }
        }
        let Some(binder) = declared else {
            return Ok(self.cx.tys.fn_ptr(io, b_header(h, count)));
        };
        if binder.bound_vars > 0x7ff || binder.effects.is_some_and(|bits| bits > 0x3ff) {
            return Err(SolveError::Limit(blaze_solve::error::Limit::Arena));
        }
        if count > binder.bound_vars {
            return Err(SolveError::Malformed(Malformed::Param {
                index: u32::from(count - 1), args: u32::from(binder.bound_vars),
                at: core::panic::Location::caller(), goal: None, head: None,
            }));
        }
        let mut header = b_header(h, binder.bound_vars);
        if let Some(bits) = binder.effects {
            header = header.with_effects(blaze_ty::effect_ty::EffectSet::from_bits(bits));
        }
        Ok(self.cx.tys.fn_ptr(io, header))
    }

    /// Keep placeholder universes visible to subsequent fresh variables.
    /// Apply the same bound as canonical decode before walking intervening levels.
    fn enter_universe(&mut self, u: u32) -> Result<Universe, SolveError> {
        if crate::u32_to_usize(u) > blaze_solve::fold::MAX_WALK {
            return Err(SolveError::Limit(blaze_solve::error::Limit::Walk));
        }
        while self.cx.vars.universe().0 < u {
            self.cx.vars.create_next_universe();
        }
        Ok(Universe(u))
    }

    fn raw_slot(&self, slot: u32, bound: bool) -> Result<u32, SolveError> {
        if slot & INDIRECT == 0 {
            return Ok(slot & !CONST_SLOT);
        }
        let row = (slot & (INDIRECT - 1)) << 2;
        let value = if slot & CONST_SLOT == 0 {
            let t = self.ty(STy(row | Ty::BOOL.node().tag()))?;
            if let TyKind::Bound(_, v) = self.cx.tys.ty_kind(t) {
                if bound && v >= INDIRECT { return Ok(v); }
            }
            if let TyKind::Placeholder(_, v) = self.cx.tys.ty_kind(t) {
                if !bound && v >= INDIRECT { return Ok(v); }
            }
            Met::Ty
        } else {
            let c = self.konst(STy(row | Const::ERROR.node().tag()))?;
            if let ConstKind::Bound(_, v) = self.cx.tys.const_kind(c) {
                if bound && v >= INDIRECT { return Ok(v); }
            }
            if let ConstKind::Placeholder(_, v) = self.cx.tys.const_kind(c) {
                if !bound && v >= INDIRECT { return Ok(v); }
            }
            Met::Const
        };
        Err(sort(slot, value))
    }

    fn ty_kind(&self, t: Ty) -> K {
        match self.cx.tys.ty_kind(t) {
            TyKind::Bool => K::Bool,
            TyKind::Char => K::Char,
            TyKind::Int(i) => K::Int(s_int(i)),
            TyKind::Uint(u) => K::Uint(s_uint(u)),
            TyKind::Float(f) => K::Float(s_float(f)),
            TyKind::SubByteInt(sb) => {
                if sb.is_signed() {
                    match s::IntTy::bits(sb.bit_width()) {
                        Some(i) => K::Int(i),
                        None => K::Error,
                    }
                } else {
                    match s::UintTy::bits(sb.bit_width()) {
                        Some(u) => K::Uint(u),
                        None => K::Error,
                    }
                }
            }
            TyKind::SmallFloat(_) => K::Float(s::FloatTy::F16),
            TyKind::Str => K::Str,
            TyKind::Never => K::Never,
            TyKind::Adt(d, l) => K::Adt(self.sdef(d), self.slist(l)),
            TyKind::Foreign(d) => K::Foreign(self.sdef(d)),
            TyKind::Array(e, n) => K::Array(STy(e.node().bits()), STy(n.node().bits())),
            TyKind::Slice(e) => K::Slice(STy(e.node().bits())),
            TyKind::Pat(b, l) => K::Pat(STy(b.node().bits()), self.slist(l)),
            TyKind::RawPtr(p, m) => K::RawPtr(STy(p.node().bits()), s_mut(m)),
            TyKind::Ref(r, p, m) => K::Ref(STy(r.node().bits()), STy(p.node().bits()), s_mut(m)),
            TyKind::OutRef(r, p) => K::OutRef(STy(r.node().bits()), STy(p.node().bits())),
            TyKind::FnDef(d, l) => K::FnDef(self.sdef(d), self.slist(l)),
            TyKind::FnPtr(l, h) => match s_header(h) {
                Some(header) => K::FnPtr(self.slist(l), header),
                None => K::Error,
            },
            TyKind::Dynamic(l, r) => K::Dynamic(self.slist(l), STy(r.node().bits())),
            TyKind::Closure(d, l) => K::Closure(self.sdef(d), self.slist(l)),
            TyKind::Coroutine(d, l) => K::Coroutine(self.sdef(d), self.slist(l)),
            TyKind::Tuple(l) => K::Tuple(self.slist(l)),
            TyKind::Record(s, l) => K::Record(s, self.cx.tys.record_defaults_tag(t), self.slist(l)),
            TyKind::Union(l) => K::Union(self.slist(l)),
            TyKind::Alias { kind, rigid, def, args } => K::Alias(
                if rigid { Rigid::Yes } else { Rigid::No },
                s_alias(kind),
                self.sdef(def),
                self.slist(args),
            ),
            TyKind::Param(i) => K::Param(i),
            TyKind::Bound(d, v) => K::Bound(d, slot(t.node(), v)),
            TyKind::Canonical(_) => K::Canonical(t.node().bits()),
            TyKind::Placeholder(u, v) => K::Placeholder(u.0, slot(t.node(), v)),
            TyKind::TyVar(v) => svar(VarKind::Ty, v),
            TyKind::IntVar(v) => svar(VarKind::Int, v),
            TyKind::FloatVar(v) => svar(VarKind::Float, v),
            TyKind::Error => K::Error,
            TyKind::NotAType => match self.cx.tys.as_pred(t).map(|p| self.cx.tys.pred_kind(p)) {
                Some(PredKind::ExTrait(d, l)) => K::ExTrait(self.sdef(d), self.slist(l)),
                Some(PredKind::ExProjection(d, l)) => {
                    let l = self.slist(l);
                    let term = self.last(l);
                    if term == STy::NONE { K::Error } else { K::ExProj(self.sdef(d), Self::init(l), term) }
                }
                Some(PredKind::ExAuto(d)) => K::ExAuto(self.sdef(d)),
                None | Some(
                    PredKind::Trait(..) | PredKind::NotTrait(..) | PredKind::Projection(..)
                    | PredKind::RegionOutlives(..) | PredKind::TypeOutlives(..) | PredKind::WellFormed(_)
                    | PredKind::ConstHasType(..) | PredKind::ConstEvaluatable(_) | PredKind::Subtype(..)
                    | PredKind::Coerce(..) | PredKind::AliasEq(..) | PredKind::AliasSub(..)
                    | PredKind::DynCompatible(_) | PredKind::NormalizesTo(..) | PredKind::ConstEquate(..)
                    | PredKind::Ambiguous | PredKind::NotAPred
                ) => K::Error,
            },
            // Typeck makes only async blocks' coroutines (`TyView::Future`); an async closure is
            // a closure whose output is one, and the witness is the coroutine's interior tuple.
            TyKind::CoroutineClosure(..) | TyKind::CoroutineWitness(..) => K::Error,
        }
    }

    fn resolve_region(&self, mut r: Region) -> Region {
        // Links always join distinct roots. No path compression across snapshots.
        for _ in 0..self.cx.re_binds.len() {
            let RegionKind::Var(v) = self.cx.tys.region_kind(r) else { break };
            let Some(next) = self.cx.re_binds.get(crate::u32_to_usize(v)).and_then(|class| class.link) else { break };
            r = next;
        }
        r
    }

    fn equate_regions(&mut self, a: Region, b: Region) -> bool {
        use RegionKind::{Bound, Canonical, EarlyParam, Erased, Error, LateParam, Placeholder, Static, Var};

        let a = self.resolve_region(a);
        let b = self.resolve_region(b);
        for r in [a, b] {
            if let Var(v) = self.cx.tys.region_kind(r) {
                if crate::u32_to_usize(v) >= self.cx.vars.var_count(VarKind::Region) {
                    return false;
                }
            }
        }
        if a == b {
            return true;
        }
        let (v, value) = match (self.cx.tys.region_kind(a), self.cx.tys.region_kind(b)) {
            (Erased | Error, _) | (_, Erased | Error) => return true,
            (Bound(..) | Canonical(_), _) | (_, Bound(..) | Canonical(_)) => return false,
            (Placeholder(..) | Static | EarlyParam(_) | LateParam(..),
             Placeholder(..) | Static | EarlyParam(_) | LateParam(..)) => return false,
            (Var(x), Var(y)) => {
                // Keep the more restrictive universe. Within it, attach the
                // smaller tree to the larger one without snapshot-unsafe compression.
                let ux = self.cx.vars.region_universe(x);
                let uy = self.cx.vars.region_universe(y);
                let size = |v: u32| self.cx.re_binds.get(crate::u32_to_usize(v)).map_or(1, |c| c.size);
                if ux < uy || (ux == uy && size(x) > size(y)) {
                    (y, a)
                } else {
                    (x, b)
                }
            }
            (Var(x), Placeholder(u, _)) => {
                if !self.cx.vars.region_universe(x).can_name(u) {
                    return false;
                }
                (x, b)
            }
            (Placeholder(u, _), Var(y)) => {
                if !self.cx.vars.region_universe(y).can_name(u) {
                    return false;
                }
                (y, a)
            }
            (Var(v), Static | EarlyParam(_) | LateParam(..)) => (v, b),
            (Static | EarlyParam(_) | LateParam(..), Var(v)) => (v, a),
        };
        let i = crate::u32_to_usize(v);
        let root = if let Var(r) = self.cx.tys.region_kind(value) { Some(crate::u32_to_usize(r)) } else { None };
        let last = i.max(root.unwrap_or(i));
        if self.cx.re_binds.len() <= last {
            let Some(len) = last.checked_add(1) else { return false };
            self.cx.re_binds.resize(len, RegionClass { link: None, size: 1 });
        }
        let Some(class) = self.cx.re_binds.get(i) else { return false };
        if class.link.is_some() || root == Some(i) {
            return false;
        }
        let size = class.size;
        let pos = blaze_solve::Tys::bindings_len(self);
        if let Some(r) = root {
            let Some(parent) = self.cx.re_binds.get_mut(r) else { return false };
            let Some(combined) = parent.size.checked_add(size) else { return false };
            parent.size = combined;
        }
        let Some(class) = self.cx.re_binds.get_mut(i) else { return false };
        class.link = Some(value);
        self.cx.re_log.push((pos, v));
        true
    }

    /// Relates and hands back the alias pairs relating deferred.
    fn relate(
        &mut self,
        a: STy,
        b: STy,
        how: Relate,
        deferred: &mut Vec<(STy, STy), Alloc<'_>>,
    ) -> Result<bool, SolveError> {
        let (Some(x), Some(y)) = (self.live_node(a)?.arg(), self.live_node(b)?.arg()) else {
            return Err(sort(a.0, Met::List));
        };
        use blaze_solve::Tys as _;

        if x.node().tag() != y.node().tag() {
            return Ok(false);
        }
        let before = self.cx.vars.bindings().len();
        let snap = self.snapshot();
        let got = match how {
            Relate::Lazy => self.cx.eq(x, y, &mut AllInvariant),
            Relate::Structural => self.cx.unify_structurally(x, y, &mut AllInvariant),
        };
        if got.is_err() {
            self.rollback_to(snap);
            return Ok(false);
        }
        // Structural descent under a binder can expose an open term to
        // generalization. A free inference variable cannot capture that
        // binder. Inspect only roots changed by this relation.
        for &id in self.cx.vars.bindings().iter().skip(before) {
            let Some(n) = self.cx.var_node(id) else {
                self.rollback_to(snap);
                return Err(sort(id.index, Met::Nothing));
            };
            if self.flags(self.shallow_resolve(STy(n.bits()))).has(SFlags::HAS_BOUND) {
                self.rollback_to(snap);
                return Ok(false);
            }
        }
        for i in 0..self.cx.outlives().len() {
            let Some(&edge) = self.cx.outlives().get(i) else {
                self.rollback_to(snap);
                return Err(sort(a.0, Met::Nothing));
            };
            if !self.equate_regions(edge.longer, edge.shorter) {
                self.rollback_to(snap);
                return Ok(false);
            }
        }
        self.goals.clear();
        self.cx.take_goals(&mut self.goals);
        self.cx.clear_outlives();
        let start = deferred.len();
        for &g in self.goals.iter() {
            let PredKind::Projection(alias, term) = self.cx.tys.pred_kind(g) else {
                deferred.truncate(start);
                self.rollback_to(snap);
                return Err(SolveError::Malformed(Malformed::Pred {
                    at: core::panic::Location::caller(), goal: None, asked_by: None,
                }));
            };
            // Deferred pairs are registered outside the surrounding binder.
            if self.cx.tys.node_flags(alias.node()).escapes(0) || self.cx.tys.node_flags(term.node()).escapes(0) {
                deferred.truncate(start);
                self.rollback_to(snap);
                return Ok(false);
            }
            deferred.push((STy(alias.node().bits()), STy(term.node().bits())));
        }
        self.commit(snap);
        Ok(true)
    }
}

impl<'a> blaze_solve::Tys for Terms<'a> {
    type Snapshot = TermsSnapshot;
    const REGIONS_BIND: bool = true;

    fn kind(&self, t: STy) -> K {
        let Some(n) = self.cx.tys.node_at(t.0) else { return K::Error };
        if let Some(t) = n.as_ty() {
            return self.ty_kind(t);
        }
        if let Some(r) = n.as_region() {
            return match self.cx.tys.region_kind(r) {
                RegionKind::EarlyParam(i) if i < SCOPED_PARAM => K::ReParam(i),
                RegionKind::EarlyParam(_) | RegionKind::LateParam(..) => K::ReParam(SCOPED_PARAM | r.index()),
                RegionKind::Bound(d, v) => K::ReBound(d, v),
                RegionKind::Static => K::ReStatic,
                RegionKind::Var(v) => svar(VarKind::Region, v),
                RegionKind::Placeholder(u, v) => K::RePlaceholder(u.0, v),
                RegionKind::Erased => K::ReErased,
                RegionKind::Error => K::Error,
                RegionKind::Canonical(_) => K::Canonical(n.bits()),
            };
        }
        if let Some(c) = n.as_const() {
            return match self.cx.tys.const_kind(c) {
                ConstKind::Param(i) => K::ConstParam(i),
                ConstKind::Var(v) => svar(VarKind::Const, v),
                ConstKind::Bound(d, v) => K::Bound(d, slot(n, v)),
                ConstKind::Placeholder(u, v) => K::Placeholder(u.0, slot(n, v)),
                ConstKind::Value(t, bits) => match (s_val_ty(self.cx.tys.ty_kind(t)), self.cx.tys.ty_kind(t)) {
                    (Some(vt), _) => K::ConstValue(vt, bits),
                    (None, TyKind::Adt(d, _)) => K::ConstValue(s::ValTy::Enum(self.sdef(d)), bits),
                    // `InferCtx::mk` refuses a value of any other type (`Malformed::ConstValueType`).
                    (None, _) => K::Error,
                },
                ConstKind::Unevaluated(d, l) => K::Alias(Rigid::No, SAlias::Const, self.sdef(d), self.slist(l)),
                ConstKind::Error => K::Error,
                ConstKind::Canonical(_) => K::Canonical(n.bits()),
            };
        }
        K::Error
    }

    fn flags(&self, t: STy) -> SFlags {
        let Some(n) = self.cx.tys.node_at(t.0) else { return SFlags(SFlags::HAS_ERROR) };
        let f = self.cx.tys.node_flags(n);
        let map = [
            (blaze_ty::Flags::TY_INFER | blaze_ty::Flags::CT_INFER, SFlags::HAS_INFER),
            (blaze_ty::Flags::RE_INFER, SFlags::HAS_RE_INFER),
            (blaze_ty::Flags::PARAM, SFlags::HAS_PARAM),
            (blaze_ty::Flags::PLACEHOLDER, SFlags::HAS_PLACEHOLDER),
            (blaze_ty::Flags::ALIAS, SFlags::HAS_ALIAS),
            (blaze_ty::Flags::OPAQUE, SFlags::HAS_OPAQUE),
            (blaze_ty::Flags::ERROR, SFlags::HAS_ERROR),
            (blaze_ty::Flags::FREE_REGIONS, SFlags::HAS_FREE_REGION),
            (blaze_ty::Flags::CANONICAL, SFlags::HAS_CANONICAL),
            (blaze_ty::Flags::NEEDS_NORMALIZE, SFlags::HAS_NON_RIGID_ALIAS),
        ];
        let mut out = 0u16;
        for (b, s) in map {
            if f.has(b) {
                out |= s;
            }
        }
        if f.outer_binder() > 0 {
            out |= SFlags::HAS_BOUND;
        }
        SFlags(out)
    }

    fn slot_index(&self, original: STy, slot: u32) -> u32 {
        if slot & INDIRECT == 0 {
            return slot & !CONST_SLOT;
        }
        // Only kind(original) can issue an indirect slot to an arena walk.
        self.raw_slot(slot, matches!(self.kind(original), K::Bound(..))).unwrap_or(u32::MAX)
    }

    fn mk_slot(&mut self, bound: bool, level: u32, index: u32, konst: bool) -> Result<STy, SolveError> {
        let node = if bound {
            if konst { self.cx.tys.const_bound(level, index).node() } else { self.cx.tys.bound(level, index).node() }
        } else {
            let u = self.enter_universe(level)?;
            if konst { self.cx.tys.const_placeholder(u, index).node() } else { self.cx.tys.placeholder(u, index).node() }
        };
        Ok(STy(node.bits()))
    }

    fn region_param(&self, t: STy, index: u32) -> (Option<SDef>, u32) {
        if index < SCOPED_PARAM {
            return (None, index);
        }
        let Ok(r) = self.region(t) else { return (None, index) };
        match self.cx.tys.region_kind(r) {
            RegionKind::LateParam(d, i) => (Some(self.sdef(d)), i),
            RegionKind::EarlyParam(i) => (None, i),
            RegionKind::Bound(..) | RegionKind::Static | RegionKind::Var(_) | RegionKind::Placeholder(..)
            | RegionKind::Erased | RegionKind::Error | RegionKind::Canonical(_) => (None, index),
        }
    }

    fn mk_region_param(&mut self, scope: Option<SDef>, index: u32) -> Result<STy, SolveError> {
        let r = match scope {
            Some(d) => {
                let scope = self.bdef(d);
                self.cx.tys.re_late_param(scope, index)
            }
            None => self.cx.tys.re_early_param(index),
        };
        Ok(STy(r.node().bits()))
    }

    fn fn_binder(&self, ptr: STy) -> blaze_solve::tys::FnBinder {
        let Ok(ty) = self.ty(ptr) else { return blaze_solve::tys::FnBinder::default() };
        let TyKind::FnPtr(_, h) = self.cx.tys.ty_kind(ty) else { return blaze_solve::tys::FnBinder::default() };
        blaze_solve::tys::FnBinder {
            bound_vars: h.bound_vars(),
            effects: h.declared_effects().map(|row| row.bits()),
        }
    }

    fn mk_fn_ptr(&mut self, io: SList, h: s::FnPtrHeader, binder: blaze_solve::tys::FnBinder) -> Result<STy, SolveError> {
        let io = self.blist(io)?;
        Ok(STy(self.fn_ptr(io, h, Some(binder))?.node().bits()))
    }

    // Use Tys::shift_in's checked depth addition. The arena shifter saturates.
    fn reindex_bound(&mut self, original: STy, depth: u32, var: u32) -> Result<STy, SolveError> {
        let n = self.node(original)?;
        let var = if n.as_region().is_some() { var } else { self.raw_slot(var, true)? };
        let shifted = match met(n) {
            Met::Ty => self.cx.tys.bound(depth, var).node(),
            Met::Region => self.cx.tys.re_bound(depth, var).node(),
            Met::Const => self.cx.tys.const_bound(depth, var).node(),
            other @ (Met::Nothing | Met::List | Met::Canonical) => return Err(sort(original.0, other)),
        };
        Ok(STy(shifted.bits()))
    }

    /// The solver's own encoding, kept verbatim in blaze-ty's marker column (the solver is
    /// its only reader).
    fn markers(&self, t: STy) -> Markers {
        match self.cx.tys.node_at(t.0).and_then(Node::as_ty) {
            Some(ty) => {
                let [solver_bits, ..] = self.cx.tys.markers(ty).to_le_bytes();
                Markers(solver_bits)
            }
            None => Markers(0),
        }
    }

    fn set_markers(&mut self, t: STy, m: Markers) {
        if let Some(ty) = self.cx.tys.node_at(t.0).and_then(Node::as_ty) {
            self.cx.tys.set_markers(ty, u32::from(m.0));
        }
    }

    fn list_get(&self, l: SList, i: u32) -> STy {
        if i < l.len {
            if let Some(a) = l.start.checked_add(i).and_then(|at| self.cx.tys.pool_get(at)) {
                return STy(a.bits());
            }
        }
        STy(Ty::ERROR.node().bits())
    }

    fn mk(&mut self, k: K) -> Result<STy, SolveError> {
        let n: Node = match k {
            K::Bool => Ty::BOOL.node(),
            K::Char => Ty::CHAR.node(),
            K::Int(i) => mk_int(&mut self.cx.tys, i).node(),
            K::Uint(u) => mk_uint(&mut self.cx.tys, u).node(),
            K::Float(f) => Ty::float(b_float(f)).node(),
            K::Str => Ty::STR.node(),
            K::Never => Ty::NEVER.node(),
            K::Tuple(l) => {
                let l = self.blist(l)?;
                self.cx.tys.tuple(l).node()
            }
            K::Record(s, d, l) => {
                let l = self.blist(l)?;
                self.cx.tys.record_with_defaults(s, d, l).node()
            }
            K::Union(l) => {
                let l = self.blist(l)?;
                self.cx.tys.union(l).node()
            }
            K::Ref(r, p, m) => {
                let (r, p) = (self.region(r)?, self.ty(p)?);
                self.cx.tys.reference(r, p, b_mut(m)).node()
            }
            K::OutRef(r, p) => {
                let (r, p) = (self.region(r)?, self.ty(p)?);
                self.cx.tys.out_ref(r, p).node()
            }
            K::RawPtr(p, m) => {
                let p = self.ty(p)?;
                self.cx.tys.ptr(p, b_mut(m)).node()
            }
            K::Array(e, n) => {
                let (e, n) = (self.ty(e)?, self.konst(n)?);
                self.cx.tys.array(e, n).node()
            }
            K::Slice(e) => {
                let e = self.ty(e)?;
                self.cx.tys.slice(e).node()
            }
            K::Pat(b, l) => {
                let (b, l) = (self.ty(b)?, self.blist(l)?);
                self.cx.tys.pat(b, l).node()
            }
            K::Adt(d, l) => {
                let (d, l) = (self.bdef(d), self.blist(l)?);
                self.cx.tys.adt(d, l).node()
            }
            K::Foreign(d) => {
                let d = self.bdef(d);
                self.cx.tys.foreign(d).node()
            }
            K::FnDef(d, l) => {
                let (d, l) = (self.bdef(d), self.blist(l)?);
                self.cx.tys.fn_def(d, l).node()
            }
            K::FnPtr(l, h) => {
                let l = self.blist(l)?;
                self.fn_ptr(l, h, None)?.node()
            }
            K::Closure(d, l) => {
                let (d, l) = (self.bdef(d), self.blist(l)?);
                self.cx.tys.closure(d, l).node()
            }
            K::Coroutine(d, l) => {
                let (d, l) = (self.bdef(d), self.blist(l)?);
                self.cx.tys.coroutine(d, l).node()
            }
            K::Dynamic(l, r) => {
                let (l, r) = (self.blist(l)?, self.region(r)?);
                self.cx.tys.dynamic(l, r).node()
            }
            K::Alias(r, a, d, l) => {
                let (d, l) = (self.bdef(d), self.blist(l)?);
                let kind = match a {
                    SAlias::Projection => AliasKind::Projection,
                    SAlias::Inherent => AliasKind::Inherent,
                    SAlias::Opaque => AliasKind::Opaque,
                    SAlias::Free => AliasKind::Free,
                    SAlias::Const => return Ok(STy(self.cx.tys.const_unevaluated(d, l).node().bits())),
                };
                match r {
                    Rigid::Yes => self.cx.tys.rigid_alias(kind, d, l).node(),
                    Rigid::No => self.cx.tys.alias(kind, d, l).node(),
                }
            }
            K::Param(i) => self.cx.tys.param(i).node(),
            K::Placeholder(level, v) | K::Bound(level, v) => {
                let bound = matches!(k, K::Bound(..));
                let index = self.raw_slot(v, bound)?;
                return self.mk_slot(bound, level, index, v & CONST_SLOT != 0);
            }
            // Canon::term rejects raw canonical variables. Only the original
            // sorted arena node is valid here. Decode creates fresh variables.
            K::Canonical(bits) => {
                let n = self.node(STy(bits))?;
                if n.arg().is_none() || !self.cx.tys.node_flags(n).has(blaze_ty::Flags::CANONICAL)
                    || !matches!(self.kind(STy(bits)), K::Canonical(_)) {
                    return Err(sort(bits, Met::Canonical));
                }
                n
            }
            K::Infer(v) => {
                let id = var_of_index(v.index).ok_or(sort(v.index, Met::Nothing))?;
                if svar(id.kind, id.index) != K::Infer(v) {
                    return Err(sort(v.index, Met::Nothing));
                }
                self.cx.var_node(id).ok_or(sort(v.index, Met::Nothing))?
            }
            K::Error => Ty::ERROR.node(),
            K::ReStatic => Region::STATIC.node(),
            K::ReErased => Region::ERASED.node(),
            K::ReParam(i) if i < SCOPED_PARAM => self.cx.tys.re_early_param(i).node(),
            K::ReParam(i) => {
                let row = i & !SCOPED_PARAM;
                if row >= INDIRECT {
                    return Err(sort(i, Met::Nothing));
                }
                let t = STy((row << 2) | Region::STATIC.node().tag());
                let r = self.region(t)?;
                if self.kind(t) != K::ReParam(i) {
                    return Err(sort(i, Met::Region));
                }
                r.node()
            }
            K::ReBound(d, v) => self.cx.tys.re_bound(d, v).node(),
            K::RePlaceholder(u, v) => {
                let universe = self.enter_universe(u)?;
                self.cx.tys.re_placeholder(universe, v).node()
            }
            K::ConstValue(s::ValTy::Enum(d), v) => {
                let adt = self.bdef(d);
                let t = self.cx.tys.adt(adt, List::EMPTY);
                self.cx.tys.const_value(t, v).node()
            }
            K::ConstValue(t, v) => {
                let vt = b_val_ty(&mut self.cx.tys, t);
                self.cx.tys.const_value(vt, v).node()
            }
            K::ConstParam(i) => self.cx.tys.const_param(i).node(),
            K::ExTrait(d, l) => {
                let (d, l) = (self.bdef(d), self.blist(l)?);
                self.cx.tys.ex_trait(d, l).node()
            }
            K::ExProj(d, l, t) => {
                let d = self.bdef(d);
                let term = self.node(t)?.arg().ok_or(sort(t.0, Met::List))?;
                self.read_args(l)?;
                self.args.push(term);
                let l = self.cx.tys.mk_list(&self.args);
                self.cx.tys.ex_projection(d, l).node()
            }
            K::ExAuto(d) => {
                let d = self.bdef(d);
                self.cx.tys.ex_auto(d).node()
            }
        };
        Ok(STy(n.bits()))
    }

    fn mk_list(&mut self, items: &[STy]) -> Result<SList, SolveError> {
        self.args.clear();
        for &t in items {
            let a = self.node(t)?.arg().ok_or(sort(t.0, Met::List))?;
            self.args.push(a);
        }
        let l = self.cx.tys.mk_list(&self.args);
        Ok(self.slist(l))
    }

    fn fresh(&mut self, kind: SVarKind) -> Result<STy, SolveError> {
        let table = match kind {
            SVarKind::Ty => VarKind::Ty,
            SVarKind::Int => VarKind::Int,
            SVarKind::Float => VarKind::Float,
            SVarKind::Region => VarKind::Region,
            SVarKind::Const => VarKind::Const,
        };
        if self.cx.vars.var_count(table) > crate::u32_to_usize(u32::MAX / 8) {
            return Err(SolveError::Limit(blaze_solve::error::Limit::Arena));
        }
        let n = match kind {
            SVarKind::Ty => self.cx.next_ty_var().node(),
            SVarKind::Int => self.cx.next_int_var().node(),
            SVarKind::Float => self.cx.next_float_var().node(),
            SVarKind::Region => self.cx.next_region_var().node(),
            SVarKind::Const => self.cx.next_const_var().node(),
        };
        Ok(STy(n.bits()))
    }

    fn shallow_resolve(&self, t: STy) -> STy {
        match self.live_node(t) {
            Ok(n) => match (n.as_ty(), n.as_const()) {
                (Some(ty), _) => STy(self.cx.probe(ty).node().bits()),
                (_, Some(c)) => STy(self.cx.probe_const(c).node().bits()),
                (None, None) => match n.as_region() {
                    Some(r) => STy(self.resolve_region(r).node().bits()),
                    None => t,
                },
            },
            Err(_) => STy(Ty::ERROR.node().bits()),
        }
    }

    fn unify(&mut self, a: STy, b: STy, how: Relate, deferred: &mut Vec<(STy, STy), Alloc<'_>>) -> Result<bool, SolveError> {
        self.relate(a, b, how, deferred)
    }

    fn snapshot(&mut self) -> TermsSnapshot {
        self.cx.mark()
    }

    fn rollback_to(&mut self, s: TermsSnapshot) {
        self.cx.rewind(s);
    }

    fn commit(&mut self, s: TermsSnapshot) {
        self.cx.keep(s);
    }

    fn bindings_len(&self) -> u32 {
        u32::try_from(self.cx.vars.bindings().len().saturating_add(self.cx.re_log.len())).unwrap_or(u32::MAX)
    }

    fn binding(&self, i: u32) -> u32 {
        let regions = self.cx.re_log.partition_point(|&(pos, _)| pos < i);
        if let Some(&(pos, index)) = self.cx.re_log.get(regions) {
            if pos == i {
                return var_index(VarId { kind: VarKind::Region, index });
            }
        }
        crate::u32_to_usize(i).checked_sub(regions)
            .and_then(|at| self.cx.vars.bindings().get(at))
            .copied()
            .map_or(u32::MAX, var_index)
    }

    fn var_count(&self) -> u32 {
        [VarKind::Ty, VarKind::Int, VarKind::Float, VarKind::Region, VarKind::Const]
            .into_iter()
            .filter_map(|kind| {
                let index = self.cx.vars.var_count(kind).checked_sub(1)?;
                Some(var_index(VarId { kind, index: u32::try_from(index).unwrap_or(u32::MAX) }).saturating_add(1))
            })
            .max()
            .unwrap_or(0)
    }
}

#[cfg(test)]
#[test]
fn solver_indices_keep_their_kind_and_exact_high_water_mark() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let mut terms = Terms::new_in(blaze_own::testing::heap().alloc());
    assert_eq!(terms.var_count(), 0);
    for kind in [VarKind::Ty, VarKind::Int, VarKind::Float, VarKind::Region, VarKind::Const] {
        let last = VarId { kind, index: u32::MAX / 8 };
        assert_eq!(var_of_index(var_index(last)), Some(last));
    }
    assert_eq!(var_of_index(u32::MAX), None);
    let ty = terms.fresh(SVarKind::Ty)?;
    assert_eq!(terms.var_count(), 1);
    let K::Infer(v) = terms.kind(ty) else { panic!("expected a fresh variable") };
    assert!(terms.mk(K::Infer(SVar { kind: SVarKind::Const, index: v.index })).is_err());
    let snap = terms.snapshot();
    let _ = terms.fresh(SVarKind::Const)?;
    assert_eq!(terms.var_count(), 5);
    let _ = terms.fresh(SVarKind::Ty)?;
    assert_eq!(terms.var_count(), 9);
    terms.rollback_to(snap);
    assert_eq!(terms.var_count(), 1);
    Ok(())
}

#[cfg(test)]
#[test]
fn rollback_rejects_reused_marks_and_nested_stale_variables() {
    use blaze_solve::Tys as _;

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mark = terms.cx.snapshot();
    let var = terms.cx.next_ty_var();
    let slice = terms.cx.tys.slice(var);
    let tuple = terms.cx.tys.tuple_of(&[slice]);
    let t = STy(tuple.node().bits());
    assert!(terms.live_node(t).is_ok());
    assert!(terms.cx.rollback_to(mark));
    let fresh = terms.cx.snapshot();
    assert!(!terms.cx.rollback_to(mark));
    assert_eq!(terms.shallow_resolve(t), STy(Ty::ERROR.node().bits()));
    let mut deferred = Vec::new_in(alloc);
    assert!(terms.relate(t, t, Relate::Structural, &mut deferred).is_err());
    assert!(terms.cx.rollback_to(fresh));
}

#[cfg(test)]
#[test]
fn unknown_abi_cannot_alias_rust_or_header_flags() {
    for abi in [0x3f, 0x40, 0x80] {
        assert!(s_header(FnHeader::new(abi, false, false, 0)).is_none());
    }
}

#[cfg(test)]
#[test]
fn wake_cursor_sees_interleaved_region_and_type_bindings() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let r = terms.fresh(SVarKind::Region)?;
    let s = terms.fresh(SVarKind::Region)?;
    let t = terms.fresh(SVarKind::Ty)?;
    let static_r = terms.mk(K::ReStatic)?;
    let bool_ty = terms.mk(K::Bool)?;
    assert!(terms.unify(r, static_r, Relate::Structural, &mut deferred)?);
    assert_eq!(terms.bindings_len(), 1);
    let probe = terms.cx.snapshot();
    assert!(terms.unify(t, bool_ty, Relate::Structural, &mut deferred)?);
    assert!(terms.unify(s, static_r, Relate::Structural, &mut deferred)?);
    assert_eq!(terms.bindings_len(), 3);
    for (i, term) in (0u32..).zip([r, t, s]) {
        let K::Infer(v) = terms.kind(term) else { panic!("expected an unresolved kind") };
        assert_eq!(terms.binding(i), v.index);
    }
    terms.cx.rollback_to(probe);
    assert_eq!(terms.bindings_len(), 1);
    assert_eq!(terms.shallow_resolve(r), static_r);
    assert_eq!(terms.shallow_resolve(s), s);
    assert_eq!(terms.shallow_resolve(t), t);
    Ok(())
}

#[cfg(test)]
#[test]
fn region_union_balances_a_chain_and_undo_restores_sizes() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let mut terms = Terms::new_in(blaze_own::testing::heap().alloc());
    let first = terms.fresh(SVarKind::Region)?;
    let snap = terms.snapshot();
    let mut previous = first;
    for _ in 0..64 {
        let next = terms.fresh(SVarKind::Region)?;
        assert!(terms.equate_regions(terms.region(previous)?, terms.region(next)?));
        previous = next;
    }
    let root = terms.shallow_resolve(first);
    assert_eq!(root, terms.shallow_resolve(previous));
    assert_eq!(terms.cx.re_binds[0].link, Some(terms.region(root)?));
    terms.rollback_to(snap);
    assert_eq!(terms.bindings_len(), 0);
    assert!(terms.cx.re_binds.iter().all(|class| class.link.is_none() && class.size == 1));
    Ok(())
}

#[cfg(test)]
#[test]
fn repeated_region_is_one_binding_across_relations_and_probes() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let a = terms.mk(K::RePlaceholder(1, 0))?;
    let b = terms.mk(K::RePlaceholder(1, 1))?;
    let r = terms.fresh(SVarKind::Region)?;
    let repeated = terms.mk_list(&[r, r])?;
    let distinct = terms.mk_list(&[a, b])?;
    let lhs = terms.mk(K::Adt(SDef(1), repeated))?;
    let rhs = terms.mk(K::Adt(SDef(1), distinct))?;
    assert!(!terms.relate(lhs, rhs, Relate::Lazy, &mut deferred)?);
    assert_eq!(terms.shallow_resolve(r), r);

    let snap = terms.snapshot();
    assert!(terms.relate(r, a, Relate::Lazy, &mut deferred)?);
    assert!(!terms.relate(b, r, Relate::Lazy, &mut deferred)?);
    assert_eq!(terms.shallow_resolve(r), a);
    terms.rollback_to(snap);
    assert_eq!(terms.shallow_resolve(r), r);

    let probe = terms.cx.snapshot();
    let snap = terms.snapshot();
    assert!(terms.relate(b, r, Relate::Structural, &mut deferred)?);
    terms.commit(snap);
    assert_eq!(terms.shallow_resolve(r), b);
    terms.cx.rollback_to(probe);
    assert_eq!(terms.shallow_resolve(r), r);
    Ok(())
}

#[cfg(test)]
#[test]
fn region_union_cannot_leak_a_newer_placeholder() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let outer = terms.fresh(SVarKind::Region)?;
    let a = terms.mk(K::RePlaceholder(1, 0))?;
    let inner = terms.fresh(SVarKind::Region)?;
    let erased = terms.mk(K::ReErased)?;
    let static_r = terms.mk(K::ReStatic)?;
    assert!(terms.relate(outer, inner, Relate::Lazy, &mut deferred)?);
    assert!(terms.relate(inner, erased, Relate::Lazy, &mut deferred)?);
    assert!(!terms.relate(inner, a, Relate::Lazy, &mut deferred)?);
    assert!(terms.relate(static_r, inner, Relate::Lazy, &mut deferred)?);
    assert_eq!(terms.shallow_resolve(outer), static_r);
    assert!(!terms.relate(a, inner, Relate::Lazy, &mut deferred)?);
    Ok(())
}

#[cfg(test)]
#[test]
fn reindexing_a_bound_variable_preserves_its_sort() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let mut terms = Terms::new_in(blaze_own::testing::heap().alloc());
    let old = [
        terms.cx.tys.bound(2, 3).node(),
        terms.cx.tys.re_bound(2, 3).node(),
        terms.cx.tys.const_bound(2, 3).node(),
    ];
    let expected = [
        terms.cx.tys.bound(1, 3).node(),
        terms.cx.tys.re_bound(1, 3).node(),
        terms.cx.tys.const_bound(1, 3).node(),
    ];
    for (var, shifted) in old.into_iter().zip(expected) {
        assert_eq!(terms.reindex_bound(STy(var.bits()), 1, 3)?, STy(shifted.bits()));
    }
    Ok(())
}

#[cfg(test)]
fn rigid_round_trip(terms: &mut Terms<'_>, t: STy) -> Result<Vec<u32, Alloc<'static>>, SolveError> {
    use blaze_solve::Tys as _;
    use blaze_solve::canon::{Canon, Decode};

    let alloc = blaze_own::testing::heap().alloc();
    let kind = terms.kind(t);
    let rebuilt = if let K::FnPtr(io, h) = kind {
        terms.mk_fn_ptr(io, h, terms.fn_binder(t))?
    } else {
        terms.mk(kind)?
    };
    assert_eq!(rebuilt, t);
    let mut words = Vec::new_in(alloc);
    Canon::new_in(alloc).term(terms, &mut words, t)?;
    let mut decode = Decode::new_in(alloc);
    assert!(decode.run(terms, &words)?.is_none());
    assert_eq!(decode.take_ty(), Some(t));
    assert_eq!(decode.take_ty(), None);
    Ok(words)
}

#[cfg(test)]
#[test]
fn type_and_const_slots_are_distinct_in_terms_and_canonical_keys() -> Result<(), SolveError> {
    use blaze_solve::{Tys as _, fold};

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let mut scratch = fold::Scratch::new_in(alloc);
    let wide = terms.cx.tys.const_placeholder(Universe(1), u32::MAX);
    let wide_ty = terms.cx.tys.placeholder(Universe(1), u32::MAX);
    let wide_bound = terms.cx.tys.const_bound(1, u32::MAX);
    let mut other = Terms::new_in(alloc);
    let _ = other.cx.tys.const_bound(0, 1);
    for node in [wide.node(), wide_ty.node(), wide_bound.node()] {
        let words = rigid_round_trip(&mut terms, STy(node.bits()))?;
        let mut decode = blaze_solve::canon::Decode::new_in(alloc);
        assert!(decode.run(&mut other, &words)?.is_none());
        let Some(rebuilt) = decode.take_ty() else { panic!("wide slot in a different arena") };
        assert_eq!(&rigid_round_trip(&mut other, rebuilt)?[..], &words[..]);
    }
    let bound = STy(wide_bound.node().bits());
    let shifted = terms.shift_in(&mut scratch, bound, 1)?;
    assert_eq!(terms.konst(shifted)?, terms.cx.tys.const_bound(2, u32::MAX));
    assert!(matches!(terms.shift_in(&mut scratch, bound, u32::MAX),
        Err(SolveError::Limit(blaze_solve::error::Limit::Walk))));
    let t = terms.cx.tys.placeholder(Universe(1), 7);
    let n = terms.cx.tys.const_placeholder(Universe(1), 7);
    let bt = terms.cx.tys.bound(0, 7);
    let bn = terms.cx.tys.const_bound(0, 7);
    // An indirect word naming a direct row must not alias its canonical slot.
    assert!(terms.mk(K::Placeholder(1, INDIRECT | t.node().index())).is_err());
    assert!(terms.mk(K::Placeholder(1, CONST_SLOT | INDIRECT | n.node().index())).is_err());
    assert!(terms.mk(K::Bound(0, INDIRECT | bt.node().index())).is_err());
    assert!(terms.mk(K::Bound(0, CONST_SLOT | INDIRECT | bn.node().index())).is_err());
    for (ty, ct) in [(t, n), (bt, bn)] {
        let a = STy(ty.node().bits());
        let b = STy(ct.node().bits());
        assert_ne!(terms.kind(a), terms.kind(b));
        assert_ne!(&rigid_round_trip(&mut terms, a)?[..], &rigid_round_trip(&mut terms, b)?[..]);
        assert!(!terms.unify(a, b, Relate::Lazy, &mut deferred)?);
        assert!(!terms.unify(b, a, Relate::Structural, &mut deferred)?);
        assert!(deferred.is_empty());
        assert_eq!(terms.bindings_len(), 0);

        let array = terms.mk(K::Array(a, b))?;
        let args = terms.mk_list(&[a, b, array])?;
        let adt = terms.mk(K::Adt(SDef(1), args))?;
        let alias = terms.mk(K::Alias(Rigid::Yes, SAlias::Projection, SDef(2), args))?;
        let replacement = terms.mk(K::Bool)?;
        let new_array = terms.mk(K::Array(replacement, b))?;
        let new_args = terms.mk_list(&[replacement, b, new_array])?;
        let new_adt = terms.mk(K::Adt(SDef(1), new_args))?;
        let new_alias = terms.mk(K::Alias(Rigid::Yes, SAlias::Projection, SDef(2), new_args))?;
        for (root, expected) in [(array, new_array), (adt, new_adt), (alias, new_alias)] {
            let _ = rigid_round_trip(&mut terms, root)?;
            let folded = fold::fold(&mut terms, &mut scratch, root, |_, x| Ok((x == a).then_some(replacement)))?;
            assert_eq!(folded, expected);
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn rigid_regions_and_object_bounds_keep_their_scope_and_slot() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let f = terms.bdef(SDef(1));
    let g = terms.bdef(SDef(2));
    let regions = [
        Region::STATIC,
        terms.cx.tys.re_early_param(0),
        terms.cx.tys.re_early_param(1),
        terms.cx.tys.re_late_param(f, 0),
        terms.cx.tys.re_late_param(f, 1),
        terms.cx.tys.re_late_param(g, 0),
        terms.cx.tys.re_placeholder(Universe(1), 0),
        terms.cx.tys.re_placeholder(Universe(2), 0),
        terms.cx.tys.re_bound(0, 0),
        terms.cx.tys.re_bound(1, 0),
    ];
    let local = terms.mk(K::ReBound(0, 0))?;
    let args = terms.mk_list(&[local])?;
    let principal = terms.mk(K::ExTrait(SDef(3), args))?;
    let preds = terms.mk_list(&[principal])?;
    for (i, &r) in regions.iter().enumerate() {
        let a = STy(r.node().bits());
        let object = terms.mk(K::Dynamic(preds, a))?;
        let _ = rigid_round_trip(&mut terms, a)?;
        let _ = rigid_round_trip(&mut terms, object)?;
        for &other in &regions[..i] {
            let b = STy(other.node().bits());
            let other_object = terms.mk(K::Dynamic(preds, b))?;
            assert_ne!(terms.kind(a), terms.kind(b));
            assert!(!terms.unify(a, b, Relate::Structural, &mut deferred)?);
            assert!(!terms.unify(other_object, object, Relate::Lazy, &mut deferred)?);
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn higher_ranked_signatures_survive_canonical_decode_and_changed_children() -> Result<(), SolveError> {
    use blaze_solve::{Tys as _, fold};

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let mut scratch = fold::Scratch::new_in(alloc);
    let a = terms.cx.tys.re_bound(0, 0);
    let b = terms.cx.tys.re_bound(0, 1);
    let input = terms.cx.tys.reference(a, Ty::BOOL, Mutability::Not);
    let new_input = terms.cx.tys.reference(a, Ty::CHAR, Mutability::Not);
    let io = terms.mk_list(&[STy(input.node().bits())])?;
    let short = terms.mk_fn_ptr(io, s::FnPtrHeader::RUST, blaze_solve::tys::FnBinder::default());
    assert!(matches!(short, Err(SolveError::Malformed(Malformed::Param { index: 0, args: 0, .. }))));
    let invalid = terms.mk_list(&[STy(a.node().bits())])?;
    for io in [SList::EMPTY, invalid] {
        let bad = terms.mk_fn_ptr(io, s::FnPtrHeader::RUST, blaze_solve::tys::FnBinder::default());
        assert!(matches!(bad, Err(SolveError::Malformed(Malformed::Sort { .. }))));
    }
    let mut previous = None;
    for (count, region) in [(1, a), (2, a), (2, b)] {
        let header = FnHeader::new(0, false, false, count);
        let output = terms.cx.tys.reference(region, Ty::BOOL, Mutability::Not);
        let sig = terms.cx.tys.mk_list(&[input.arg(), output.arg()]);
        let ptr = STy(terms.cx.tys.fn_ptr(sig, header).node().bits());
        let _ = rigid_round_trip(&mut terms, ptr)?;
        if let Some(other) = previous {
            assert!(!terms.unify(other, ptr, Relate::Structural, &mut deferred)?);
        }
        previous = Some(ptr);
        let folded = fold::fold(&mut terms, &mut scratch, ptr, |_, x| {
            Ok((x == STy(Ty::BOOL.node().bits())).then_some(STy(Ty::CHAR.node().bits())))
        })?;
        let new_output = terms.cx.tys.reference(region, Ty::CHAR, Mutability::Not);
        let new_sig = terms.cx.tys.mk_list(&[new_input.arg(), new_output.arg()]);
        let expected = terms.cx.tys.fn_ptr(new_sig, header);
        assert_eq!(terms.ty(folded)?, expected);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn canonical_regions_use_the_defining_item_across_arenas() -> Result<(), SolveError> {
    use blaze_solve::{Tys as _, canon::Decode};

    let alloc = blaze_own::testing::heap().alloc();
    let mut source = Terms::new_in(alloc);
    let mut target = Terms::new_in(alloc);
    let _ = target.mk_region_param(Some(SDef(92)), 4)?;
    for scope in [None, Some(SDef(91))] {
        let original = source.mk_region_param(scope, u32::MAX)?;
        let words = rigid_round_trip(&mut source, original)?;
        let mut decode = Decode::new_in(alloc);
        assert!(decode.run(&mut target, &words)?.is_none());
        let expected = target.mk_region_param(scope, u32::MAX)?;
        assert_eq!(decode.take_ty(), Some(expected));
        assert_eq!(&rigid_round_trip(&mut target, expected)?[..], &words[..]);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn portable_const_and_region_slots_open_in_their_own_sorts() -> Result<(), SolveError> {
    use blaze_solve::{Tys as _, facts::Portable, fold};

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut scratch = fold::Scratch::new_in(alloc);
    let nodes = [
        K::ReParam(0), K::Param(0), K::Bound(0, CONST_SLOT),
        K::Array(STy(1), STy(2)), K::Ref(STy(0), STy(3), s::Mutbl::Not),
    ];
    let table = Portable { nodes: &nodes, lists: &[] };
    let r = terms.mk(K::ReStatic)?;
    let t = terms.mk(K::Bool)?;
    let seed = terms.mk(K::Placeholder(1, 0))?;
    let inst = fold::Inst { args: &[r, t], bound: &[seed] };
    let root = fold::import(&mut terms, &mut scratch, table, STy(4), inst)?;
    let n = terms.cx.tys.const_placeholder(Universe(1), 0);
    let array = terms.cx.tys.array(Ty::BOOL, n);
    let expected = terms.cx.tys.reference(Region::STATIC, array, Mutability::Not);
    assert_eq!(terms.ty(root)?, expected);
    Ok(())
}

#[cfg(test)]
#[test]
fn canonical_slots_decode_as_fresh_variables_of_their_original_sort() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;
    use blaze_solve::canon::{Canon, Decode};

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let t = terms.fresh(SVarKind::Ty)?;
    let n = terms.fresh(SVarKind::Const)?;
    let r = terms.fresh(SVarKind::Region)?;
    let array = terms.mk(K::Array(t, n))?;
    let reference = terms.mk(K::Ref(r, array, s::Mutbl::Not))?;
    let mut words = Vec::new_in(alloc);
    let mut canon = Canon::new_in(alloc);
    canon.term(&terms, &mut words, reference)?;
    assert_eq!(&canon.orig[..], &[r, t, n]);
    let mut decode = Decode::new_in(alloc);
    assert!(decode.run(&mut terms, &words)?.is_none());
    let Some(rebuilt) = decode.take_ty() else { panic!("decoded reference") };
    let K::Ref(rr, arr, s::Mutbl::Not) = terms.kind(rebuilt) else { panic!("lost reference") };
    let K::Array(tt, nn) = terms.kind(arr) else { panic!("lost array") };
    for (original, fresh, expected) in [(r, rr, SVarKind::Region), (t, tt, SVarKind::Ty), (n, nn, SVarKind::Const)] {
        assert_ne!(original, fresh);
        let K::Infer(v) = terms.kind(fresh) else { panic!("lost canonical variable") };
        assert_eq!(v.kind, expected);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn free_variables_cannot_capture_a_signature_binder() -> Result<(), SolveError> {
    use blaze_solve::Tys as _;

    let alloc = blaze_own::testing::heap().alloc();
    let mut terms = Terms::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let var = terms.fresh(SVarKind::Ty)?;
    let r = terms.mk(K::ReBound(0, 0))?;
    let elem = terms.mk(K::Bool)?;
    let input = terms.mk(K::Ref(r, elem, s::Mutbl::Not))?;
    let left = terms.mk_list(&[input, var])?;
    let right = terms.mk_list(&[input, input])?;
    let a = terms.mk(K::FnPtr(left, s::FnPtrHeader::RUST))?;
    let b = terms.mk(K::FnPtr(right, s::FnPtrHeader::RUST))?;
    assert!(!terms.unify(a, b, Relate::Lazy, &mut deferred)?);
    assert_eq!(terms.shallow_resolve(var), var);
    assert_eq!(terms.bindings_len(), 0);
    assert!(terms.unify(var, b, Relate::Lazy, &mut deferred)?);
    Ok(())
}
