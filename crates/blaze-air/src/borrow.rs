//! Stage A borrow and move IR: flat body tables, typed IDs, a builder and a stable text format.

use blaze_own::Vec;
use core::{alloc::Allocator, fmt};

use crate::{AirFunc, Op, StageA, Ty, verifier};

/// Compact 256-bit field/column mask (`Copy`, zero allocation) covering up to 256 struct fields
/// or `Soa<T>` columns (`0..=255`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct FieldMask(pub [u64; 4]);

impl FieldMask {
    /// Empty mask: borrows/touches no fields.
    pub const EMPTY: Self = Self([0, 0, 0, 0]);

    /// Full mask: borrows/touches all 256 fields/columns (conservative whole-struct borrow).
    pub const ALL: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    /// Maximum number of distinct fields/columns represented directly.
    pub const MAX_FIELDS: u16 = 256;

    /// Single-field mask for `field` (`0..=255`).
    #[inline]
    pub const fn bit(field: u8) -> Self {
        let shift = field & 63;
        let bit = 1u64 << shift;
        match field >> 6 {
            0 => Self([bit, 0, 0, 0]),
            1 => Self([0, bit, 0, 0]),
            2 => Self([0, 0, bit, 0]),
            _ => Self([0, 0, 0, bit]),
        }
    }

    /// Single-field mask from a `u32` field/column index (e.g. `Proj::Field(u32)`), returning
    /// `None` if `field >= 256` so the caller can conservatively widen to [`Self::ALL`].
    #[inline]
    pub const fn try_bit(field: u32) -> Option<Self> {
        if field < 256 {
            let [lo, _, _, _] = field.to_le_bytes();
            Some(Self::bit(lo))
        } else {
            None
        }
    }

    /// Raw `[u64; 4]` backing words.
    #[inline]
    pub const fn words(self) -> [u64; 4] {
        self.0
    }

    /// True if no field bits are set.
    #[inline]
    pub const fn is_empty(self) -> bool {
        let [a0, a1, a2, a3] = self.0;
        (a0 | a1 | a2 | a3) == 0
    }

    /// True if `field` is present in this mask.
    #[inline]
    pub const fn contains(self, field: u8) -> bool {
        !self.is_disjoint(Self::bit(field))
    }

    /// Bitwise union (`self | other`).
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        Self([a0 | b0, a1 | b1, a2 | b2, a3 | b3])
    }

    /// Bitwise intersection (`self & other`).
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        Self([a0 & b0, a1 & b1, a2 & b2, a3 & b3])
    }

    /// Bitwise difference (`self & !other`): fields in `self` that are NOT in `other`.
    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        Self([a0 & !b0, a1 & !b1, a2 & !b2, a3 & !b3])
    }

    /// True if `self` and `other` share no fields.
    #[inline]
    pub const fn is_disjoint(self, other: Self) -> bool {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        ((a0 & b0) | (a1 & b1) | (a2 & b2) | (a3 & b3)) == 0
    }

    /// True if every field in `self` is also in `other`.
    #[inline]
    pub const fn is_subset_of(self, other: Self) -> bool {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        ((a0 & !b0) | (a1 & !b1) | (a2 & !b2) | (a3 & !b3)) == 0
    }

    /// Lowest set field index (`0..=255`), or `None` if empty.
    #[inline]
    pub const fn first_set(self) -> Option<u8> {
        let [w0, w1, w2, w3] = self.0;
        if w0 != 0 {
            let [lo, _, _, _] = w0.trailing_zeros().to_le_bytes();
            return Some(lo);
        }
        if w1 != 0 {
            let [lo, _, _, _] = w1.trailing_zeros().to_le_bytes();
            return Some(64 + lo);
        }
        if w2 != 0 {
            let [lo, _, _, _] = w2.trailing_zeros().to_le_bytes();
            return Some(128 + lo);
        }
        if w3 != 0 {
            let [lo, _, _, _] = w3.trailing_zeros().to_le_bytes();
            return Some(192 + lo);
        }
        None
    }

    /// Lowest field index present in both `self` and `other`, or `None` if disjoint.
    #[inline]
    pub const fn first_overlap(self, other: Self) -> Option<u8> {
        self.intersect(other).first_set()
    }

    /// Number of fields set in this mask (`0..=256`).
    #[inline]
    pub const fn count(self) -> u32 {
        let [w0, w1, w2, w3] = self.0;
        w0.count_ones() + w1.count_ones() + w2.count_ones() + w3.count_ones()
    }
}

macro_rules! ids {
    ($($(#[$m:meta])* $name:ident = $tag:literal;)*) => {$(
        $(#[$m])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(pub u32);
        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!($tag, "{}"), self.0)
            }
        }
    )*};
}

ids! {
    /// A local of the body; `Local(0)` is the return place, `1..=args` the arguments.
    Local = "_";
    /// A row of the place table: a local, or a parent place and one projection.
    Place = "p";
    /// A row of the statement array (terminators included).
    Stmt = "s";
    /// A block: a range of the statement array whose last row is its terminator.
    Block = "bb";
    /// A loan: one borrow statement's borrow.
    Loan = "L";
    /// An origin: a set of loans a reference may hold (Polonius' "origin").
    Origin = "'o";
}

/// A point: a statement's Start (accesses, kills) or its Mid (issues, `subset_base`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Point(pub u32);

impl Point {
    pub fn start(s: Stmt) -> Point {
        Point(s.0 * 2)
    }
    pub fn mid(s: Stmt) -> Point {
        Point(s.0 * 2 + 1)
    }
    pub fn stmt(self) -> Stmt {
        Stmt(self.0 / 2)
    }
    pub fn is_mid(self) -> bool {
        self.0 % 2 == 1
    }
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let half = if self.is_mid() { "mid" } else { "start" };
        write!(f, "{}.{half}", self.stmt())
    }
}

/// An item-relative byte range: where in its item a statement came from (rule 71).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}

/// One projection of a place.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Proj {
    Field(u32),
    /// Partial-borrow view projection covering a set of struct fields (`&S.{a, b}`), indexed
    /// into [`BorrowAir::field_masks`]. Disjoint from any `Proj::Field(i)` or `Proj::Fields(j)` whose
    /// bitmask does not intersect; an empty mask overlaps nothing.
    Fields(u32),
    /// Through a reference or a raw pointer: not owned.
    Deref,
    /// Through a `Box`: owned, so moves through it are allowed (the Reference).
    DerefBox,
    /// Any index: two indices may overlap.
    Index,
    /// rustc's `ConstantIndex`: the element `offset` from the start (`from_end`: from the end,
    /// 1 the last) of a value at least `min_length` long.
    ConstantIndex {
        offset: u32,
        min_length: u32,
        from_end: bool,
    },
    /// rustc's `Subslice`: elements `from..to` (`from_end`: `from..len - to`).
    Subslice {
        from: u32,
        to: u32,
        from_end: bool,
    },
    Downcast(u32),
}

/// A row of the place table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlaceRow {
    pub local: Local,
    pub parent: Option<Place>,
    pub proj: Option<Proj>,
    /// Projections from the local: 0 for the local itself.
    pub depth: u32,
    /// A `Field` of a type that implements `Drop`: not movable out of (the Reference).
    pub of_drop_type: bool,
    /// An element or subslice of an UNSIZED `[T]` (a slice pattern under a reference or a
    /// `Box<[T]>`): not movable out of (E0508, "cannot move out of type `[T]`, a non-copy
    /// slice"), where the same projection of an array `[T; N]` is. Its own fact, never read
    /// from [`Self::of_drop_type`] (lane B12 item 6).
    pub of_slice: bool,
    /// A `Proj::Deref` of a shared reference (`&T`) or raw pointer (`*const T` / `*mut T`):
    /// a loan behind this deref does not lock prefixes above it (rustc `places_conflict`:
    /// supporting prefixes stop at a shared-ref or raw-ptr deref).
    pub of_shared_ref: bool,
}

/// What a place made by [`BorrowAirBuilder::project_in`] is marked as: one fact per row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlaceMark {
    None,
    /// [`PlaceRow::of_drop_type`].
    DropField,
    /// [`PlaceRow::of_slice`].
    SliceElement,
    /// [`PlaceRow::of_shared_ref`].
    SharedDeref,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Const,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BorrowKind {
    Shared,
    Mut,
    /// Reserved (acts as shared) until its `Activate` (RFC 2025).
    TwoPhase,
    /// A guard's fake borrow: shallow, conflicts only with writes.
    Shallow,
    /// Write-only definite-initialization borrow (`&out place`).
    Out,
}

/// A range of the operand array.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ops {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Value {
    Use(Operand),
    Borrow { kind: BorrowKind, place: Place, loan: Loan },
    Aggregate(Ops),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StmtKind {
    Assign {
        dest: Place,
        value: Value,
    },
    /// No unwind edge: the rebuilt path aborts on panic (flow.md section 1).
    Call {
        args: Ops,
        dest: Place,
    },
    StorageLive(Local),
    StorageDead(Local),
    Drop(Place),
    Activate(Loan),
    /// A place MENTIONED, neither read nor moved (`let _ = place;`, `_ = place;`; rustc's
    /// `PlaceMention`). The Reference, "Wildcard pattern": it "does not copy, move or borrow
    /// the value it matches"; but the place expression is evaluated, and evaluating `*r`
    /// dereferences `r`, which must then be a live reference. So: no access (it conflicts with
    /// no loan, `let m = &mut x; let _ = x; *m = 1;` is accepted) and no move; for liveness,
    /// a use of the place's local exactly when the place passes through a `Deref`
    /// ([`BorrowAir::mention_use`]): `let _ = *r;` keeps `r` live there, `let _ = r;` does not.
    Mention(Place),
    Goto(Block),
    /// A switch on a place's discriminant; targets are a range of the successor array.
    Switch {
        on: Place,
        targets: Ops,
    },
    Return,
    Unreachable,
    /// An `.await`'s suspension: polled again, go on at `resume`; dropped while parked here, go
    /// to `cancel` (coroutines.md D2). A terminator.
    Suspend {
        resume: Block,
        cancel: Block,
    },
}

impl StmtKind {
    pub fn is_terminator(self) -> bool {
        matches!(
            self,
            StmtKind::Goto(_)
                | StmtKind::Switch { .. }
                | StmtKind::Return
                | StmtKind::Unreachable
                | StmtKind::Suspend { .. }
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StmtRow {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoanRow {
    pub place: Place,
    pub kind: BorrowKind,
    pub origin: Origin,
    pub at: Stmt,
}

/// A dataflow exceeded its convergence bound or tier two exhausted its work budget.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bound<N = ()> {
    Passes { what: &'static str, limit: u64 },
    TierTwo { function: N, points: usize, origins: usize, loans: usize, budget: u64 },
}

impl<F> Bound<F> {
    /// The flow tables are anonymous. The driver owns the function's spelling and
    /// can attach it without copying, truncating, or interning diagnostic text.
    pub fn in_function<N>(self, name: N) -> Bound<N> {
        match self {
            Self::Passes { what, limit } => Bound::Passes { what, limit },
            Self::TierTwo { points, origins, loans, budget, .. } => {
                Bound::TierTwo { function: name, points, origins, loans, budget }
            }
        }
    }
}

impl<N: fmt::Display> fmt::Display for Bound<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Passes { what, limit } => write!(f, "{what} exceeded the limit of {limit}"),
            Self::TierTwo { function, points, origins, loans, budget } => {
                write!(f, "tier two exceeded {budget} steps in function `")?;
                write!(f, "{function}` ({points} points, {origins} origins, {loans} loans)")
            }
        }
    }
}

/// A malformed hand-built flow.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlowError {
    /// A block was reserved and never filled.
    UnfilledBlock(Block),
    /// A statement was added with no block started, or a block started inside another.
    NotInBlock,
    /// A block was left without a terminator.
    Unterminated(Block),
    /// The body has no block.
    Empty,
    /// The Stage A columns are malformed or exceed the borrow IR's ID space.
    InvalidStageA,
    /// A subset constraint names a statement that has not been emitted.
    InvalidSubsetStatement(Stmt),
}

/// One body's flow: every table flat, every id an index into one of them.
pub struct BorrowAir<A: Allocator> {
    pub locals: u32,
    pub args: u32,
    pub places: Vec<PlaceRow, A>,
    pub stmts: Vec<StmtRow, A>,
    /// Block `b` is `stmts[blocks[b].start..blocks[b].end]`; the last row is its terminator.
    pub blocks: Vec<Ops, A>,
    pub stmt_block: Vec<Block, A>,
    pub operands: Vec<Operand, A>,
    pub succ: Vec<Block, A>,
    pub loans: Vec<LoanRow, A>,
    /// `subset_base(from, into, Mid(stmt))`: the facts a statement makes (an assignment's,
    /// a reborrow's or a call's constraints), in statement order.
    pub subsets: Vec<(Stmt, Origin, Origin), A>,
    pub origins: u32,
    pub placeholder: Vec<bool, A>,
    /// `(local, origin)`: the local's type mentions the origin. Sorted.
    pub local_origins: Vec<(Local, Origin), A>,
    /// Subset of `local_origins` whose positions do NOT run a destructor on `StmtKind::Drop`
    /// (RFC 1327 / dropck: e.g. `&'a mut U` inside `Result<&'a mut U, E>`). Sorted.
    pub local_no_drop_origins: Vec<(Local, Origin), A>,
    /// Known `from: into` between placeholders (the signature's bounds).
    pub known: Vec<(Origin, Origin), A>,
    /// Parameters of type `&out T`: the pointer local itself starts initialized, while its
    /// dereferenced pointee `(*arg)` starts uninitialized at function entry.
    pub out_params: Vec<Local, A>,
    /// Each local's own place: `Place(l)` for the locals the builder was made with, a later row
    /// for a local added while lowering ([`BorrowAirBuilder::add_local`]).
    pub local_places: Vec<Place, A>,
    /// Field bitmasks for [`Proj::Fields`] projections (empty for bodies without view borrows).
    pub field_masks: Vec<FieldMask, A>,
}

impl<A: Allocator> BorrowAir<A> {
    /// Returns the 256-bit [`FieldMask`] for `Proj::Fields(idx)` (or [`FieldMask::ALL`] if out of range).
    #[inline]
    pub fn field_mask(&self, idx: u32) -> FieldMask {
        self.field_masks.get(idx as usize).copied().unwrap_or(FieldMask::ALL)
    }
    pub fn place(&self, p: Place) -> PlaceRow {
        self.places[p.index()]
    }

    /// The place that is local `l` itself.
    pub fn local_place(&self, l: Local) -> Place {
        self.local_places[l.index()]
    }

    /// Whether `l` is an `&out T` parameter whose pointee `(*l)` starts uninitialized.
    #[inline]
    pub fn is_out_param(&self, l: Local) -> bool {
        self.out_params.iter().any(|&x| x == l)
    }

    pub fn stmt(&self, s: Stmt) -> StmtRow {
        self.stmts[s.index()]
    }

    pub fn loan(&self, l: Loan) -> LoanRow {
        self.loans[l.index()]
    }

    pub fn ops(&self, o: Ops) -> &[Operand] {
        &self.operands[o.start as usize..o.end as usize]
    }

    /// The prefix of `p` at `depth` (0 is the local's place).
    pub fn ancestor(&self, mut p: Place, depth: u32) -> Place {
        while self.place(p).depth > depth {
            p = self.place(p).parent.unwrap_or(p);
        }
        p
    }

    /// `a` is `b` or a prefix of `b`.
    pub fn is_prefix(&self, a: Place, b: Place) -> bool {
        let (ra, rb) = (self.place(a), self.place(b));
        ra.local == rb.local && ra.depth <= rb.depth && self.ancestor(b, ra.depth) == a
    }

    /// Whether the projections of `p` below depth `from` include a `Deref`.
    pub fn deref_below(&self, mut p: Place, from: u32) -> bool {
        while self.place(p).depth > from {
            if self.place(p).proj == Some(Proj::Deref) {
                return true;
            }
            p = self.place(p).parent.unwrap_or(p);
        }
        false
    }

    /// The local a [`StmtKind::Mention`] of `p` uses (liveness): `p`'s local when `p` passes
    /// through a `Deref` (each reference dereferenced on the way must be live at the mention;
    /// liveness is per local, so the whole local's origins are), `None` when it does not
    /// (naming a place reads nothing of it).
    pub fn mention_use(&self, p: Place) -> Option<Local> {
        if self.deref_below(p, 0) { Some(self.place(p).local) } else { None }
    }

    pub fn entry(&self) -> Stmt {
        Stmt(self.blocks[0].start)
    }

    /// Calls `f` on each successor statement of `s`.
    pub fn for_each_succ(&self, s: Stmt, mut f: impl FnMut(Stmt)) {
        match self.stmt(s).kind {
            StmtKind::Goto(b) => f(Stmt(self.blocks[b.index()].start)),
            StmtKind::Switch { targets, .. } => {
                for b in &self.succ[targets.start as usize..targets.end as usize] {
                    f(Stmt(self.blocks[b.index()].start));
                }
            }
            StmtKind::Suspend { resume, cancel } => {
                f(Stmt(self.blocks[resume.index()].start));
                f(Stmt(self.blocks[cancel.index()].start));
            }
            StmtKind::Return | StmtKind::Unreachable => {}
            StmtKind::Assign { .. }
            | StmtKind::Call { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::Drop(_)
            | StmtKind::Activate(_)
            | StmtKind::Mention(_) => f(Stmt(s.0 + 1)),
        }
    }

    /// Calls `f` on each successor block of block `b`.
    #[inline]
    pub fn for_each_block_succ(&self, b: Block, mut f: impl FnMut(Block)) {
        let range = self.blocks[b.index()];
        if range.end <= range.start {
            return;
        }
        match self.stmt(Stmt(range.end - 1)).kind {
            StmtKind::Goto(t) => f(t),
            StmtKind::Switch { targets, .. } => {
                for &t in &self.succ[targets.start as usize..targets.end as usize] {
                    f(t);
                }
            }
            StmtKind::Suspend { resume, cancel } => {
                f(resume);
                f(cancel);
            }
            StmtKind::Return | StmtKind::Unreachable => {}
            StmtKind::Assign { .. }
            | StmtKind::Call { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::Drop(_)
            | StmtKind::Activate(_)
            | StmtKind::Mention(_) => {
                if let Some(&t) = self.stmt_block.get(range.end as usize) {
                    f(t);
                }
            }
        }
    }

    /// Returns the `idx`-th successor block of block `b`, or `None`.
    #[inline]
    pub fn nth_block_succ(&self, b: Block, idx: u32) -> Option<Block> {
        let range = self.blocks[b.index()];
        if range.end <= range.start {
            return None;
        }
        match self.stmt(Stmt(range.end - 1)).kind {
            StmtKind::Goto(t) => (idx == 0).then_some(t),
            StmtKind::Switch { targets, .. } => {
                let i = targets.start.checked_add(idx)?;
                (i < targets.end).then(|| self.succ[i as usize])
            }
            StmtKind::Suspend { resume, cancel } => match idx {
                0 => Some(resume),
                1 => Some(cancel),
                _ => None,
            },
            StmtKind::Return | StmtKind::Unreachable => None,
            StmtKind::Assign { .. }
            | StmtKind::Call { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::Drop(_)
            | StmtKind::Activate(_)
            | StmtKind::Mention(_) => {
                (idx == 0).then(|| self.stmt_block.get(range.end as usize).copied()).flatten()
            }
        }
    }

    pub fn origin_live_mentions(&self, l: Local) -> impl Iterator<Item = Origin> + '_ {
        self.local_origins.iter().filter(move |(x, _)| *x == l).map(|(_, o)| *o)
    }

    /// Writes `p` in the stable text form: `_1.0.*[_].box as 2`.
    pub fn write_place(&self, p: Place, f: &mut impl fmt::Write) -> fmt::Result {
        let row = self.place(p);
        write!(f, "{}", row.local)?;
        for d in 1..=row.depth {
            match self.place(self.ancestor(p, d)).proj {
                Some(Proj::Field(i)) => write!(f, ".{i}")?,
                Some(Proj::Fields(m)) => {
                    let words = self.field_mask(m).words();
                    let top = words.iter().rposition(|&word| word != 0).unwrap_or(0);
                    write!(f, ".{{{:#x}", words[top])?;
                    for word in words[..top].iter().rev() {
                        write!(f, "{word:016x}")?;
                    }
                    f.write_str("}")?;
                }
                Some(Proj::Deref) => write!(f, ".*")?,
                Some(Proj::DerefBox) => write!(f, ".box")?,
                Some(Proj::Index) => write!(f, "[_]")?,
                Some(Proj::ConstantIndex { offset, from_end: false, .. }) => {
                    write!(f, "[{offset}]")?
                }
                Some(Proj::ConstantIndex { offset, from_end: true, .. }) => {
                    write!(f, "[-{offset}]")?
                }
                Some(Proj::Subslice { from, to, from_end: false }) => write!(f, "[{from}..{to}]")?,
                Some(Proj::Subslice { from, to, from_end: true }) => write!(f, "[{from}..-{to}]")?,
                Some(Proj::Downcast(v)) => write!(f, " as {v}")?,
                None => {}
            }
        }
        Ok(())
    }

    fn write_operand(&self, o: Operand, f: &mut impl fmt::Write) -> fmt::Result {
        match o {
            Operand::Copy(p) => {
                f.write_str("copy ")?;
                self.write_place(p, f)
            }
            Operand::Move(p) => {
                f.write_str("move ")?;
                self.write_place(p, f)
            }
            Operand::Const => f.write_str("const"),
        }
    }

    fn write_ops(&self, o: Ops, f: &mut impl fmt::Write) -> fmt::Result {
        for (i, op) in self.ops(o).iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            self.write_operand(*op, f)?;
        }
        Ok(())
    }

    /// The whole flow in the stable text form test expectations use.
    pub fn print(&self, f: &mut impl fmt::Write) -> fmt::Result {
        for (b, range) in self.blocks.iter().enumerate() {
            writeln!(f, "bb{b}:")?;
            for s in range.start..range.end {
                write!(f, "  s{s} ")?;
                match self.stmts[s as usize].kind {
                    StmtKind::Assign { dest, value } => {
                        self.write_place(dest, f)?;
                        f.write_str(" = ")?;
                        match value {
                            Value::Use(o) => self.write_operand(o, f)?,
                            Value::Borrow { kind, place, loan } => {
                                let k = match kind {
                                    BorrowKind::Shared => "&",
                                    BorrowKind::Mut => "&mut ",
                                    BorrowKind::TwoPhase => "&2ph ",
                                    BorrowKind::Shallow => "&shallow ",
                                    BorrowKind::Out => "&out ",
                                };
                                f.write_str(k)?;
                                self.write_place(place, f)?;
                                let o = self.loan(loan).origin;
                                write!(f, " [{loan} in {o}]")?;
                            }
                            Value::Aggregate(ops) => {
                                f.write_str("(")?;
                                self.write_ops(ops, f)?;
                                f.write_str(")")?;
                            }
                        }
                    }
                    StmtKind::Call { args, dest } => {
                        self.write_place(dest, f)?;
                        f.write_str(" = call(")?;
                        self.write_ops(args, f)?;
                        f.write_str(")")?;
                    }
                    StmtKind::StorageLive(l) => write!(f, "live {l}")?,
                    StmtKind::StorageDead(l) => write!(f, "dead {l}")?,
                    StmtKind::Drop(p) => {
                        f.write_str("drop ")?;
                        self.write_place(p, f)?;
                    }
                    StmtKind::Activate(l) => write!(f, "activate {l}")?,
                    StmtKind::Mention(p) => {
                        f.write_str("mention ")?;
                        self.write_place(p, f)?;
                    }
                    StmtKind::Goto(b) => write!(f, "goto {b}")?,
                    StmtKind::Switch { on, targets } => {
                        f.write_str("switch ")?;
                        self.write_place(on, f)?;
                        f.write_str(" ->")?;
                        for t in &self.succ[targets.start as usize..targets.end as usize] {
                            write!(f, " {t}")?;
                        }
                    }
                    StmtKind::Return => f.write_str("return")?,
                    StmtKind::Unreachable => f.write_str("unreachable")?,
                    StmtKind::Suspend { resume, cancel } => {
                        write!(f, "suspend -> {resume}, cancel {cancel}")?
                    }
                }
                for &(at, from, into) in self.subsets.iter() {
                    if at.0 == s {
                        write!(f, "; {from}: {into}")?;
                    }
                }
                f.write_str("\n")?;
            }
        }
        Ok(())
    }
}

const NO_CHILD: u32 = u32::MAX;

/// Builds a flow by hand: reserve blocks, then fill each in turn, ending it with a terminator.
pub struct BorrowAirBuilder<A: Allocator + Copy> {
    flow: BorrowAir<A>,
    filled: Vec<bool, A>,
    /// Intrusive linked list of direct children per place (`NO_CHILD` = end).
    first_child: Vec<u32, A>,
    next_sibling: Vec<u32, A>,
    /// True when `flow.local_origins` has received an out-of-order entry and needs sort+dedup at `finish`.
    local_origins_dirty: bool,
    /// True when `flow.subsets` has received an out-of-order entry and needs stable sort by `Stmt` at `finish`.
    subsets_dirty: bool,
    open: Option<Block>,
    error: Option<FlowError>,
}

impl<A: Allocator + Copy> BorrowAirBuilder<A> {
    /// A body of `locals` locals, of which `1..=args` are arguments (`Local(0)` returns).
    pub fn new_in(locals: u32, args: u32, alloc: A) -> BorrowAirBuilder<A> {
        let cap = locals as usize;
        let mut places = Vec::with_capacity_in(cap, alloc);
        let mut local_places = Vec::with_capacity_in(cap, alloc);
        let mut first_child = Vec::with_capacity_in(cap, alloc);
        let mut next_sibling = Vec::with_capacity_in(cap, alloc);
        for l in 0..locals {
            local_places.push(Place(l));
            places.push(PlaceRow {
                local: Local(l),
                parent: None,
                proj: None,
                depth: 0,
                of_drop_type: false,
                of_slice: false,
                of_shared_ref: false,
            });
            first_child.push(NO_CHILD);
            next_sibling.push(NO_CHILD);
        }
        let stmt_cap = cap.saturating_mul(2).max(16);
        let block_cap = (cap / 2).max(8);
        BorrowAirBuilder {
            flow: BorrowAir {
                locals,
                args,
                places,
                stmts: Vec::with_capacity_in(stmt_cap, alloc),
                blocks: Vec::with_capacity_in(block_cap, alloc),
                stmt_block: Vec::with_capacity_in(stmt_cap, alloc),
                operands: Vec::with_capacity_in(stmt_cap, alloc),
                succ: Vec::with_capacity_in(block_cap.saturating_mul(2), alloc),
                loans: Vec::new_in(alloc),
                subsets: Vec::new_in(alloc),
                origins: 0,
                placeholder: Vec::new_in(alloc),
                local_origins: Vec::new_in(alloc),
                local_no_drop_origins: Vec::new_in(alloc),
                known: Vec::new_in(alloc),
                out_params: Vec::new_in(alloc),
                local_places,
                field_masks: Vec::new_in(alloc),
            },
            filled: Vec::with_capacity_in(block_cap, alloc),
            first_child,
            next_sibling,
            local_origins_dirty: false,
            subsets_dirty: false,
            open: None,
            error: None,
        }
    }

    pub fn local(&self, l: u32) -> Place {
        self.flow.local_places[l as usize]
    }

    /// Marks parameter `l` as an `&out T` reference whose pointee `(*l)` starts uninitialized.
    pub fn mark_out_param(&mut self, l: Local) {
        if !self.flow.out_params.iter().any(|&x| x == l) {
            self.flow.out_params.push(l);
        }
    }

    /// The projection that made `p` from its parent; `None` for a local's own place (or a
    /// place this builder never made).
    pub fn proj_of(&self, p: Place) -> Option<Proj> {
        self.flow.places.get(p.index()).and_then(|row| row.proj)
    }

    /// A new local (a temporary or a binding found while lowering): its place is a new row.
    pub fn add_local(&mut self) -> Local {
        let l = Local(self.flow.locals);
        self.flow.locals += 1;
        self.flow.places.push(PlaceRow {
            local: l,
            parent: None,
            proj: None,
            depth: 0,
            of_drop_type: false,
            of_slice: false,
            of_shared_ref: false,
        });
        self.first_child.push(NO_CHILD);
        self.next_sibling.push(NO_CHILD);
        self.flow.local_places.push(Place(self.flow.places.len() as u32 - 1));
        l
    }

    /// The place `parent` projected by `proj`, interned: one id per distinct place.
    pub fn project(&mut self, parent: Place, proj: Proj) -> Place {
        self.project_marked(parent, proj, false)
    }

    /// The place `parent` projected onto the partial-borrow field bitmask `mask` (`Proj::Fields`),
    /// interning `mask` in [`BorrowAir::field_masks`].
    pub fn project_fields(&mut self, parent: Place, mask: FieldMask) -> Place {
        let idx = match self.flow.field_masks.iter().position(|&m| m == mask) {
            Some(i) => i as u32,
            None => {
                let i = self.flow.field_masks.len() as u32;
                self.flow.field_masks.push(mask);
                i
            }
        };
        self.project(parent, Proj::Fields(idx))
    }

    /// As [`Self::project`], marking a field of a type that implements `Drop`.
    pub fn project_marked(&mut self, parent: Place, proj: Proj, of_drop_type: bool) -> Place {
        self.project_in(
            parent,
            proj,
            if of_drop_type { PlaceMark::DropField } else { PlaceMark::None },
        )
    }

    /// As [`Self::project`], the new row marked `mark` (a place is interned by its parent and
    /// projection: the mark is a fact of those, so a second ask finds the first row).
    pub fn project_in(&mut self, parent: Place, proj: Proj, mark: PlaceMark) -> Place {
        let p_idx = parent.index();
        let mut cur = self.first_child[p_idx];
        while cur != NO_CHILD {
            if self.flow.places[cur as usize].proj == Some(proj) {
                return Place(cur);
            }
            cur = self.next_sibling[cur as usize];
        }
        let up = self.flow.place(parent);
        let id = self.flow.places.len() as u32;
        self.flow.places.push(PlaceRow {
            local: up.local,
            parent: Some(parent),
            proj: Some(proj),
            depth: up.depth + 1,
            of_drop_type: mark == PlaceMark::DropField,
            of_slice: mark == PlaceMark::SliceElement,
            of_shared_ref: mark == PlaceMark::SharedDeref,
        });
        self.first_child.push(NO_CHILD);
        self.next_sibling.push(self.first_child[p_idx]);
        self.first_child[p_idx] = id;
        Place(id)
    }

    pub fn origin(&mut self, placeholder: bool) -> Origin {
        self.flow.origins += 1;
        self.flow.placeholder.push(placeholder);
        Origin(self.flow.origins - 1)
    }

    /// The type of `local` mentions `origin`, which is drop-live at `StmtKind::Drop`.
    pub fn mentions(&mut self, local: u32, origin: Origin) {
        let row = (Local(local), origin);
        if let Some(&last) = self.flow.local_origins.last() {
            if row == last {
                return;
            }
            if row < last {
                self.local_origins_dirty = true;
            }
        }
        self.flow.local_origins.push(row);
    }

    /// The type of `local` mentions `origin`, but dropping `local` cannot touch `origin`
    /// (trivial-drop position such as `&mut U` inside `Result<&mut U, E>`).
    pub fn mentions_no_drop(&mut self, local: u32, origin: Origin) {
        self.mentions(local, origin);
        self.flow.local_no_drop_origins.push((Local(local), origin));
    }

    /// The signature says `from: into` between two placeholders.
    pub fn known(&mut self, from: Origin, into: Origin) {
        self.flow.known.push((from, into));
    }

    /// Known outlives relations `(long, short)` recorded so far in this flow.
    pub fn known_edges(&self) -> &[(Origin, Origin)] {
        &self.flow.known
    }

    /// Subset constraints `(at, long, short)` recorded so far in this flow.
    pub fn subset_edges(&self) -> &[(Stmt, Origin, Origin)] {
        &self.flow.subsets
    }

    /// Whether `o` was created as a universal placeholder origin.
    pub fn is_placeholder(&self, o: Origin) -> bool {
        self.flow.placeholder.get(o.index()).copied().unwrap_or(false)
    }

    /// Number of origins created in this flow so far.
    pub fn origins_len(&self) -> u32 {
        self.flow.origins
    }

    pub fn block(&mut self) -> Block {
        self.flow.blocks.push(Ops { start: 0, end: 0 });
        self.filled.push(false);
        Block(self.flow.blocks.len() as u32 - 1)
    }

    /// Starts filling `b`: every statement until its terminator goes into it.
    pub fn start(&mut self, b: Block) {
        if self.open.is_some() || self.filled[b.index()] {
            self.error.get_or_insert(FlowError::NotInBlock);
        }
        self.open = Some(b);
        let at = self.flow.stmts.len() as u32;
        self.flow.blocks[b.index()] = Ops { start: at, end: at };
    }

    fn push(&mut self, kind: StmtKind, span: Span) -> Stmt {
        let Some(b) = self.open else {
            self.error.get_or_insert(FlowError::NotInBlock);
            return Stmt(0);
        };
        self.flow.stmts.push(StmtRow { kind, span });
        self.flow.stmt_block.push(b);
        let s = self.flow.stmts.len() as u32;
        self.flow.blocks[b.index()].end = s;
        if kind.is_terminator() {
            self.filled[b.index()] = true;
            self.open = None;
        }
        Stmt(s - 1)
    }

    fn ops(&mut self, ops: &[Operand]) -> Ops {
        let start = self.flow.operands.len() as u32;
        self.flow.operands.extend_from_slice(ops);
        Ops { start, end: self.flow.operands.len() as u32 }
    }

    pub fn assign(&mut self, dest: Place, op: Operand, span: Span) -> Stmt {
        self.push(StmtKind::Assign { dest, value: Value::Use(op) }, span)
    }

    pub fn aggregate(&mut self, dest: Place, ops: &[Operand], span: Span) -> Stmt {
        let ops = self.ops(ops);
        self.push(StmtKind::Assign { dest, value: Value::Aggregate(ops) }, span)
    }

    /// `dest = &kind place`, issuing a new loan into `origin`.
    pub fn borrow(
        &mut self,
        dest: Place,
        kind: BorrowKind,
        place: Place,
        origin: Origin,
        span: Span,
    ) -> Loan {
        let loan = Loan(self.flow.loans.len() as u32);
        let at = Stmt(self.flow.stmts.len() as u32);
        self.flow.loans.push(LoanRow { place, kind, origin, at });
        self.push(StmtKind::Assign { dest, value: Value::Borrow { kind, place, loan } }, span);
        loan
    }

    pub fn call(&mut self, args: &[Operand], dest: Place, span: Span) -> Stmt {
        let args = self.ops(args);
        self.push(StmtKind::Call { args, dest }, span)
    }

    /// `place` mentioned ([`StmtKind::Mention`]).
    pub fn mention(&mut self, place: Place, span: Span) -> Stmt {
        self.push(StmtKind::Mention(place), span)
    }

    pub fn stmt(&mut self, kind: StmtKind, span: Span) -> Stmt {
        self.push(kind, span)
    }

    /// `subset_base(from, into)` at the Mid of the statement added last: `from` outlives `into`.
    pub fn subset(&mut self, from: Origin, into: Origin) {
        match self.flow.stmts.len().checked_sub(1) {
            Some(s) => self.subset_at(Stmt(s as u32), from, into),
            None => {
                self.error.get_or_insert(FlowError::NotInBlock);
            }
        }
    }

    /// Records a subset constraint at the Mid point of an emitted statement.
    pub fn subset_at(&mut self, stmt: Stmt, from: Origin, into: Origin) {
        if stmt.index() >= self.flow.stmts.len() {
            self.error.get_or_insert(FlowError::InvalidSubsetStatement(stmt));
            return;
        }
        let edge = (stmt, from, into);
        let edges = &mut self.flow.subsets;
        if edges.last().is_some_and(|&(last, _, _)| last > stmt) {
            self.subsets_dirty = true;
        }
        edges.push(edge);
    }

    pub fn goto(&mut self, b: Block, span: Span) -> Stmt {
        self.push(StmtKind::Goto(b), span)
    }

    pub fn switch(&mut self, on: Place, targets: &[Block], span: Span) -> Stmt {
        let start = self.flow.succ.len() as u32;
        self.flow.succ.extend_from_slice(targets);
        let targets = Ops { start, end: self.flow.succ.len() as u32 };
        self.push(StmtKind::Switch { on, targets }, span)
    }

    pub fn ret(&mut self, span: Span) -> Stmt {
        self.push(StmtKind::Return, span)
    }

    /// Ends the open block with an `.await`'s suspension (span: the empty range, as the prompt's
    /// signature takes none).
    pub fn suspend(&mut self, resume: Block, cancel: Block) {
        self.push(StmtKind::Suspend { resume, cancel }, Span::default());
    }

    pub fn finish(mut self) -> Result<BorrowAir<A>, FlowError> {
        if let Some(e) = self.error {
            return Err(e);
        }
        if let Some(b) = self.open {
            return Err(FlowError::Unterminated(b));
        }
        if self.flow.blocks.is_empty() {
            return Err(FlowError::Empty);
        }
        if let Some(b) = self.filled.iter().position(|f| !f) {
            return Err(FlowError::UnfilledBlock(Block(b as u32)));
        }
        if self.subsets_dirty {
            let alloc = *self.flow.subsets.allocator();
            let mut indexed = Vec::with_capacity_in(self.flow.subsets.len(), alloc);
            for (seq, &(stmt, from, into)) in self.flow.subsets.iter().enumerate() {
                indexed.push((stmt, seq, from, into));
            }
            indexed.sort_unstable_by_key(|&(stmt, seq, _, _)| (stmt, seq));
            for (dst, (stmt, _, from, into)) in self.flow.subsets.iter_mut().zip(indexed.iter().copied()) {
                *dst = (stmt, from, into);
            }
        }
        if self.local_origins_dirty {
            self.flow.local_origins.sort_unstable();
            self.flow.local_origins.dedup();
        }
        if !self.flow.local_no_drop_origins.is_empty() {
            self.flow.local_no_drop_origins.sort_unstable();
            self.flow.local_no_drop_origins.dedup();
        }
        Ok(self.flow)
    }
}

/// Projects typed Stage A AIR into the places, accesses, region edges and CFG used by
/// move and borrow checking. AIR slots and SSA results get separate locals. A use of
/// an SSA result reads its temporary, while an explicit move consumes its source slot.
pub fn from_stage_a<A: Allocator + Copy>(
    func: &AirFunc<StageA>,
    alloc: A,
) -> Result<BorrowAir<A>, FlowError> {
    let args = func.params.len();
    let slots = args + 1;
    let results = slots + func.places.len();
    let count = func.ops.len();
    // At most two statements or two projections per instruction. Points double
    // the statement ID and place IDs also include all the root locals.
    if count > u32::MAX as usize / 4
        || results.saturating_add(count.saturating_mul(3)) > u32::MAX as usize
    {
        return Err(FlowError::InvalidStageA);
    }
    let verifier_alloc = blaze_own::Erased::new(alloc);
    let verify_cap = verifier_alloc.handle();
    with alloc = verify_cap {
        verifier::structure(func, true).map_err(|error| {
            blaze_own::DropWith::drop_with(error, verify_cap);
            FlowError::InvalidStageA
        })
    }?;

    let mut builder = BorrowAirBuilder::new_in((results + count) as u32, args as u32, alloc);
    let mut origins = Vec::with_capacity_in(
        1 + func.params.len() + func.places.len() + func.tys.len(),
        alloc,
    );
    origins.push(None); // Return place. Stage A currently forbids capability returns.
    for (local, ty) in func
        .params
        .iter()
        .copied()
        .chain(func.places.iter().map(|place| place.ty))
        .chain(func.tys.iter().copied())
        .enumerate()
    {
        let origin = if ty.capability() {
            let origin = builder.origin(local < args);
            builder.mentions_no_drop(local as u32 + 1, origin);
            Some(origin)
        } else {
            None
        };
        origins.push(origin);
    }

    builder.flow.blocks.reserve(func.block_starts.len());
    builder.filled.reserve(func.block_starts.len());
    builder.flow.stmts.reserve(count);
    builder.flow.stmt_block.reserve(count);
    for _ in 0..func.block_starts.len() {
        builder.block();
    }
    let block = |start| {
        func.block_starts
            .binary_search(&start)
            .map(|index| Block(index as u32))
            .map_err(|_| FlowError::InvalidStageA)
    };
    let slot = |index: u32| Place(slots as u32 + index);
    let value = |index: u32| Place(results as u32 + index);
    for (index, &start) in func.block_starts.iter().enumerate() {
        builder.start(Block(index as u32));
        let end = func.block_starts.get(index + 1).copied().unwrap_or(count as u32);
        for inst in start..end {
            let i = inst as usize;
            let op = func.ops[i];
            let a = func.operands(i);
            let ty = func.tys[i];
            let dest = value(inst);
            let at = func.locs[i];
            let span = Span { lo: at, hi: at };
            match op {
                Op::Load | Op::LoadPlace => {
                    assign_air(&mut builder, &origins, dest, Operand::Copy(slot(a[0])), span);
                }
                Op::Take | Op::MovePlace => {
                    assign_air(&mut builder, &origins, dest, Operand::Move(slot(a[0])), span);
                }
                Op::Store | Op::StorePlace => {
                    assign_air(
                        &mut builder,
                        &origins,
                        slot(a[0]),
                        Operand::Copy(value(a[1])),
                        span,
                    );
                }
                Op::Param => {
                    assign_air(&mut builder, &origins, dest, Operand::Copy(Place(1 + a[0])), span);
                }
                Op::RefToRaw | Op::CallArg => {
                    let source = if op == Op::CallArg { a[2] } else { a[0] };
                    assign_air(&mut builder, &origins, dest, Operand::Copy(value(source)), span);
                }
                Op::BorrowPlace | Op::Address | Op::RawAddress | Op::Slice => {
                    let kind = if ty.exclusive() { BorrowKind::Mut } else { BorrowKind::Shared };
                    let origin = origins[dest.index()].ok_or(FlowError::InvalidStageA)?;
                    builder.borrow(dest, kind, slot(a[0]), origin, span);
                }
                Op::Read | Op::RawRead | Op::Write | Op::RawWrite => {
                    let base = deref_air(&mut builder, value(a[0]), func.tys[a[0] as usize]);
                    if matches!(op, Op::Read | Op::RawRead) {
                        builder.assign(dest, Operand::Copy(base), span);
                    } else {
                        builder.assign(base, Operand::Copy(value(a[1])), span);
                    }
                }
                Op::Index | Op::SetIndex | Op::Len => {
                    let mut base = slot(a[0]);
                    let base_ty = func.places[a[0] as usize].ty;
                    if base_ty.capability() {
                        base = deref_air(&mut builder, base, base_ty);
                    }
                    if op == Op::Len {
                        builder.assign(dest, Operand::Copy(base), span);
                    } else {
                        let mark = if base_ty.capability() {
                            PlaceMark::SliceElement
                        } else {
                            PlaceMark::None
                        };
                        let element = builder.project_in(base, Proj::Index, mark);
                        if op == Op::Index {
                            builder.aggregate(
                                dest,
                                &[Operand::Copy(element), Operand::Copy(value(a[1]))],
                                span,
                            );
                        } else {
                            builder.aggregate(
                                element,
                                &[Operand::Copy(value(a[1])), Operand::Copy(value(a[2]))],
                                span,
                            );
                        }
                    }
                }
                Op::Drop | Op::DropPlace => {
                    builder.stmt(StmtKind::Drop(slot(a[0])), span);
                }
                Op::Live | Op::StorageLive => {
                    builder.stmt(StmtKind::StorageLive(Local(slot(a[0]).0)), span);
                }
                Op::Dead | Op::StorageDead => {
                    builder.stmt(StmtKind::StorageDead(Local(slot(a[0]).0)), span);
                }
                Op::Jump => {
                    builder.goto(block(a[0])?, span);
                }
                Op::Branch => {
                    builder.switch(value(a[0]), &[block(a[1])?, block(a[2])?], span);
                }
                Op::Return => {
                    builder.assign(Place(0), Operand::Copy(value(a[0])), span);
                    builder.ret(span);
                }
                Op::Nop | Op::UnsafeEnter | Op::UnsafeExit => {}
                other if verifier::produces(other) => {
                    let uses = verifier::uses(other, a);
                    let mut operands = [Operand::Const; 3];
                    for (operand, &source) in operands.iter_mut().zip(uses) {
                        *operand = Operand::Copy(value(source));
                    }
                    builder.aggregate(dest, &operands[..uses.len()], span);
                }
                _ => return Err(FlowError::InvalidStageA),
            }
        }
    }
    builder.finish()
}

fn assign_air<A: Allocator + Copy>(
    builder: &mut BorrowAirBuilder<A>,
    origins: &[Option<Origin>],
    dest: Place,
    operand: Operand,
    span: Span,
) {
    let stmt = builder.assign(dest, operand, span);
    if let Operand::Copy(src) | Operand::Move(src) = operand
        && let (Some(from), Some(into)) = (origins[src.index()], origins[dest.index()])
    {
        builder.subset_at(stmt, from, into);
    }
}

fn deref_air<A: Allocator + Copy>(
    builder: &mut BorrowAirBuilder<A>,
    place: Place,
    ty: Ty,
) -> Place {
    let mark = if !ty.exclusive() || matches!(ty, Ty::RawMut) {
        PlaceMark::SharedDeref
    } else {
        PlaceMark::None
    };
    builder.project_in(place, Proj::Deref, mark)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builder_interns_places_and_records_block_edges() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = BorrowAirBuilder::new_in(2, 1, alloc);
        let entry = builder.block();
        let exit = builder.block();
        let field = builder.project(Place(1), Proj::Field(0));
        let fields = builder.project_fields(Place(1), FieldMask::bit(64).union(FieldMask::bit(1)));
        assert_eq!(builder.project(Place(1), Proj::Field(0)), field);
        builder.start(entry);
        let assign = builder.assign(Place(0), Operand::Move(field), Span::default());
        builder.goto(exit, Span::default());
        builder.start(exit);
        builder.ret(Span::default());
        let air = builder.finish().unwrap();
        assert_eq!(air.place(field).parent, Some(Place(1)));
        assert_eq!(air.entry(), assign);
        assert_eq!(air.nth_block_succ(entry, 0), Some(exit));
        assert_eq!(air.nth_block_succ(exit, 0), None);
        let mut printed = blaze_own::String::new_in(alloc);
        air.write_place(fields, &mut printed).unwrap();
        assert_eq!(printed.as_str(), "_1.{0x10000000000000002}");
    }

    #[test]
    fn subset_at_orders_edges_and_preserves_the_named_statement() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = BorrowAirBuilder::new_in(1, 0, alloc);
        let a = builder.origin(false);
        let b = builder.origin(false);
        let c = builder.origin(false);
        let entry = builder.block();
        builder.start(entry);
        let assign = builder.assign(Place(0), Operand::Const, Span::default());
        let ret = builder.ret(Span::default());
        builder.subset(b, c);
        builder.subset_at(assign, a, b);
        builder.subset_at(assign, a, c);
        let air = builder.finish().unwrap();
        assert_eq!(&air.subsets[..], &[(assign, a, b), (assign, a, c), (ret, b, c)]);
    }

    #[test]
    fn stage_a_projects_moves_loans_region_edges_and_branches() {
        let alloc = blaze_own::testing::heap().alloc();
        let (func, loan) = with alloc = alloc {
            let mut func = AirFunc::<StageA>::new(&[], Ty::I64);
            for ty in [Ty::I64, Ty::MutRef] {
                func.places.push(crate::Place { ty, mutable: true, drop_id: None });
            }
            func.push(Op::StorageLive, Ty::Unit, &[0]);
            let initial = func.push(Op::Const, Ty::I64, &[42, 0]);
            func.push(Op::StorePlace, Ty::Unit, &[0, initial]);
            let loan = func.push(Op::BorrowPlace, Ty::MutRef, &[0]);
            func.push(Op::StorePlace, Ty::Unit, &[1, loan]);
            let loaded = func.push(Op::LoadPlace, Ty::MutRef, &[1]);
            func.push(Op::Write, Ty::Unit, &[loaded, initial]);
            func.push(Op::StorageDead, Ty::Unit, &[1]);
            let condition = func.push(Op::Const, Ty::Bool, &[1, 0]);
            func.push(Op::Branch, Ty::Unit, &[condition, 10, 12]);
            func.block_starts.extend_from_slice(&[10, 12]);
            func.block_kinds.extend_from_slice(&[0, 0]);
            let moved = func.push(Op::MovePlace, Ty::I64, &[0]);
            func.push(Op::Return, Ty::Unit, &[moved]);
            func.push(Op::BorrowPlace, Ty::SharedRef, &[0]);
            func.push(Op::DropPlace, Ty::Unit, &[0]);
            func.push(Op::Return, Ty::Unit, &[initial]);
            (func, loan)
        };

        let mut func = blaze_own::LinearGuard::new(func, |func: AirFunc<StageA>| {
            blaze_own::DropWith::drop_with(func, alloc);
        });
        let air = from_stage_a(&func, alloc).unwrap();
        assert_eq!(air.loan(Loan(0)).kind, BorrowKind::Mut);
        assert_eq!(air.loan(Loan(0)).place, Place(1));
        assert_eq!(air.loan(Loan(1)).kind, BorrowKind::Shared);
        assert_eq!(air.subsets.len(), 2);
        assert_eq!(air.subsets[0].1, air.loan(Loan(0)).origin);
        assert_eq!(air.subsets[0].2, air.subsets[1].1);
        assert_eq!(air.nth_block_succ(Block(0), 0), Some(Block(1)));
        assert_eq!(air.nth_block_succ(Block(0), 1), Some(Block(2)));
        assert!(air.stmts.iter().any(|row| matches!(
            row.kind,
            StmtKind::Assign { value: Value::Use(Operand::Move(Place(1))), .. }
        )));
        assert!(air.stmts.iter().any(|row| row.kind == StmtKind::Drop(Place(1))));

        func.tys[loan as usize] = Ty::SharedRef;
        assert!(matches!(from_stage_a(&func, alloc), Err(FlowError::InvalidStageA)));
    }
}
