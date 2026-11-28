//! The linearity check: a value of a `#[blaze::linear]` type, or an error of a
//! `#[blaze::must_handle]` type, is never dropped implicitly (docs/v2/plan/design/linear.md,
//! errors-must-be-handled.md phase 2). It runs once per checked body, after the borrow check
//! lowered it, from front2's borrow_linear.rs, and its findings refuse the item as a borrow
//! error does.
//!
//! **Gate.** The body's expression and pattern types are asked first ([`Types::holds`], each
//! ADT's summary from [`LinearFacts`]); a body none of whose types holds a marked value is
//! [`LinearOutcome::NoLinear`] and is not lowered again: a program with no mark pays one walk of
//! its types and nothing else.
//!
//! **Flow.** Otherwise the body is lowered once more with the lowering's [`Hooks`] on (each place
//! row's type, each aggregate's expression, each switch's arms), and a forward may-analysis runs
//! over the flow's place rows with four bits a row (`OWN_*`: the row is itself a marked value,
//! live and whole; `REST_*`: a part of it no row covers may hold one). A move clears the moved
//! rows and the `OWN` of every row above them (a destructured value is consumed, rule 2); a
//! write sets the written rows from the value (a call's result: everything its type holds; a
//! move: the moved rows' bits; a constant: only its own mark; an aggregate: each operand into
//! its field); a switch edge applies what its arm's pattern proves ([`Pass::narrow`], the whole
//! pattern, nested: rows of other variants hold nothing at every level, a part no row covers
//! holds what its subpattern lets through, an or-pattern proves what one of its alternatives
//! does, and a variant test of a must-handle error consumes it); a failed unguarded arm proves
//! its `Not` facts to the later arms. A `StorageDead`, a `Drop`, an overwrite or a `Return`
//! that meets a set bit is a finding.
//!
//! **Async.** An `async fn`'s root block is lowered as the borrow check lowers it (coroutine.rs
//! `lower_async_linear`) and checked like any body, with rule 5 at each `Suspend`: a linear
//! value live there is a finding ([`LinearKind::InCoroutine`]); the cancel edge (the future
//! dropped there) is followed holding nothing, as unwinding is not walked (rule 3; a must-handle
//! error dropped by a cancellation is not the body's drop, errors-must-be-handled.md phase 2).
//!
//! **Not built** (each named in linear.md "Status"): generic admission (rule 4: a type
//! parameter's `#[blaze::linear]` mark is not in the heads, so a parameter is linear nowhere
//! and a move into any call consumes); the error-exit abandonment of rule 6 (the stricter
//! reading: a `?` with a live linear value is a finding); `DropWith` elaboration (a finding
//! like any other); closure bodies and async blocks nested in a body (a marked value in one is
//! a finding, [`LinearKind::InClosure`], [`LinearKind::InAsyncBlock`]).

use blaze_flow::{Block, Flow, Local, Operand, Place, Proj, Stmt, StmtKind, Value};
use blaze_own::Vec;
use blaze_typeck::{BodyView, Checked, Def, Expr, ExprId, ItemKey, PNode, PTy, PTys, Pat, PatId};
use core::alloc::Allocator;

use crate::{Facts, Form, Refusal};

/// The two kinds of marked value, as bits.
const L: u8 = 1;
const M: u8 = 2;
/// A row's state: `OWN` bits are `L`/`M`, `REST` bits are the same shifted by two.
const OWN: u8 = L | M;
const REST_SHIFT: u8 = 2;

/// An ADT's own mark.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    None,
    /// `#[blaze::linear]`.
    Linear,
    /// `#[blaze::must_handle]`.
    MustHandle,
}

/// What a part (a field, or an ADT as a whole) holds: `fixed` the marked kinds it holds at every
/// instantiation (bits `1` linear, `2` must-handle), `args` the type arguments (bit `i`, the
/// ADT's `i`th generic) whose marked values it holds.
/// `args_m` (within `args`): the arguments whose must-handle values it holds too. A struct
/// holds none (errors-must-be-handled.md phase 2: a move into a struct's field consumes the
/// error; the struct is ordinary); an enum, a tuple and a `#[blaze::holds]` type hold them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Holds {
    pub fixed: u8,
    pub args: u64,
    pub args_m: u64,
}

impl Holds {
    /// Every argument, linear and must-handle values alike (a `#[blaze::holds]` type).
    pub const ALL_ARGS: Holds = Holds { fixed: 0, args: u64::MAX, args_m: u64::MAX };

    pub fn union(self, o: Holds) -> Holds {
        Holds { fixed: self.fixed | o.fixed, args: self.args | o.args, args_m: self.args_m | o.args_m }
    }

    /// The same, holding no must-handle value (a struct's field).
    pub fn without_must_handle(self) -> Holds {
        Holds { fixed: self.fixed & !M, args: self.args, args_m: 0 }
    }
}

/// The kind bits of a [`Holds::fixed`]: a linear value.
pub const HOLDS_LINEAR: u8 = L;
/// The kind bits of a [`Holds::fixed`]: a must-handle value.
pub const HOLDS_MUST_HANDLE: u8 = M;

/// What the check reads of an ADT ([`LinearFacts::adt`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearAdt {
    pub mark: Mark,
    /// What its fields hold, all variants together, and a holder's arguments.
    pub holds: Holds,
    pub is_enum: bool,
    pub variants: u32,
    /// `Box` (`owned_box`): its content is argument 0, behind `DerefBox`.
    pub boxed: bool,
    /// `#[blaze::holds]` (rule 7): it holds each of its type arguments, though no field does.
    pub holder: bool,
}

/// What a call does to a marked value it is given by value, beyond moving it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    Plain,
    /// `mem::forget`, `mem::drop`, `ManuallyDrop::new`, `Box::leak`: drops or leaks the value
    /// on purpose (linear.md "What it is").
    Forgets,
    /// A method of core's unmarked `Result` impls that drops the `Err` (`ok`, `unwrap_or`, ..;
    /// errors-must-be-handled.md phase 1's list).
    DiscardsError,
}

/// The check's questions (front2 borrow_linear.rs answers them from the head records). `None`:
/// not read, and the body is not checked ([`NotChecked::Fact`]), never taken as unmarked.
pub trait LinearFacts {
    fn adt(&self, adt: ItemKey) -> Option<LinearAdt>;
    fn field(&self, adt: ItemKey, variant: u32, field: u32) -> Option<Holds>;
    fn field_count(&self, adt: ItemKey, variant: u32) -> Option<u32>;
    fn callee(&self, callee: ItemKey) -> Callee;
    /// The body's owner is `#[blaze::consumes]`: its by-value parameters are not linear in it.
    fn owner_consumes(&self) -> bool;
}

/// Why a value is reported.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinearKind {
    /// Dropped where its scope, a temporary or an early exit (`return`, `?`, `break`) ends.
    Dropped,
    /// Overwritten while it held one.
    Overwritten,
    /// Written over or dropped behind a reference: the old value is dropped untracked.
    BehindRef,
    /// Given to `mem::forget`, `mem::drop`, `ManuallyDrop::new` or `Box::leak`.
    Forgotten,
    /// A must-handle error given to a `Result` method that drops it.
    Discarded,
    /// Named in a closure body: closure bodies are not checked yet.
    InClosure,
    /// A linear value live at a suspension of an `async` body (rule 5): the future may be
    /// dropped there, where no code of the body runs.
    InCoroutine,
    /// Named in an async block nested in the body: those bodies are not checked yet.
    InAsyncBlock,
    /// Read from a `const` or `static` (a copy of a marked value).
    FromConst,
}

/// One finding, at an item-relative range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LinearFinding {
    pub lo: u32,
    pub hi: u32,
    pub kind: LinearKind,
    /// The value is a must-handle error (`#[blaze::must_handle]`), not a linear value.
    pub must_handle: bool,
}

/// What the check found.
pub enum LinearOutcome<A: Allocator> {
    /// No type of the body holds a marked value: there was nothing to check.
    NoLinear,
    /// The check ran to the end of the body's flow; empty findings is a clean body.
    Checked(Vec<LinearFinding, A>),
}

/// Why the check did not run to the end: the body is "not checked", never a pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotChecked {
    Lowering(Refusal),
    /// ADT `adt`'s summary was not read where the check met it (`at`): the facts hold no
    /// answer for it (front2 borrow_linear.rs gathers every ADT the body's types and the
    /// gathered ADTs' fields reach in owned positions, so an ADT asked past those is a bug of
    /// the asking or the gathering, named by both).
    Fact { adt: ItemKey, at: MetAt },
    /// A table or a pass bound was reached (rule 18): which, and its limit.
    Bound { what: &'static str, limit: u64 },
    /// A place row the lowering made without naming its type (none should exist: every row
    /// comes from `set_local` or `project_mark`); refused, never taken as holding nothing.
    Untyped(Place),
}

/// Where the check met an ADT it asked about ([`NotChecked::Fact`], rule 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MetAt {
    /// At an expression, a pattern or a statement: its item-relative range.
    Range { lo: u32, hi: u32 },
    /// Laying out the place rows of local `local` (before any statement is walked).
    Row { local: u32 },
}

/// A place row's type as the lowering named it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    Unset,
    /// A reference the lowering made (an overloaded deref's or index's temporary): owns nothing.
    Ref,
    Ty(PTy),
}

/// The lowering's tables for the check, filled only when [`check_linear`] lowers.
pub(crate) struct Hooks<A: Allocator + Copy> {
    place_ty: Vec<Slot, A>,
    aggs: Vec<(Stmt, ExprId, bool), A>,
    arms: Vec<(Stmt, ExprId), A>,
    lets: Vec<(Stmt, PatId), A>,
    /// The switch an or-pattern that binds makes to bind each alternative (pattern_forms.rs
    /// `or_alternatives`), and the or-pattern: edge `i` is alternative `i`.
    ors: Vec<(Stmt, PatId), A>,
}

impl<A: Allocator + Copy> Hooks<A> {
    pub(crate) fn new_in(alloc: A) -> Self {
        Hooks { place_ty: Vec::new_in(alloc), aggs: Vec::new_in(alloc), arms: Vec::new_in(alloc), lets: Vec::new_in(alloc), ors: Vec::new_in(alloc) }
    }

    /// Row `p`'s type (`None`: a reference the lowering made).
    pub(crate) fn place_ty(&mut self, p: Place, t: Option<PTy>) {
        let i = p.index();
        if self.place_ty.len() <= i {
            self.place_ty.resize(i + 1, Slot::Unset);
        }
        self.place_ty[i] = match t {
            Some(t) => Slot::Ty(t),
            None => Slot::Ref,
        };
    }

    pub(crate) fn aggregate(&mut self, s: Stmt, e: ExprId, fmt: bool) {
        self.aggs.push((s, e, fmt));
    }

    pub(crate) fn match_arms(&mut self, s: Stmt, e: ExprId) {
        self.arms.push((s, e));
    }

    pub(crate) fn let_branch(&mut self, s: Stmt, pat: PatId) {
        self.lets.push((s, pat));
    }

    pub(crate) fn or_branch(&mut self, s: Stmt, pat: PatId) {
        self.ors.push((s, pat));
    }
}

/// The most nested type steps one `holds` question takes (rule 18).
const MOST_TY_DEPTH: u32 = 128;
/// The most row-states (blocks times rows) the analysis keeps (rule 18).
const MOST_STATES: usize = 1 << 24;
const TY_BOUND: NotChecked = NotChecked::Bound { what: "the linearity check's type walk (nesting)", limit: MOST_TY_DEPTH as u64 };
/// The most projections a path between two rows has (rule 18).
const MOST_PATH: usize = 32;
/// The edge index of a suspension's cancel edge ([`Pass::succs`]).
const CANCEL: u32 = u32::MAX;

/// Each type's marked kinds, asked once.
struct Types<'t, 'l, A: Allocator + Copy> {
    tys: PTys<'t>,
    lin: &'l dyn LinearFacts,
    memo: Vec<(PTy, u8), A>,
    /// The first ADT asked and not answered, and where.
    unread: Option<(ItemKey, MetAt)>,
    /// Where the check is now (what an unread ADT is met at).
    here: MetAt,
    bound: bool,
}

impl<A: Allocator + Copy> Types<'_, '_, A> {
    fn note_unread(&mut self, k: ItemKey) {
        if self.unread.is_none() {
            self.unread = Some((k, self.here));
        }
    }

    /// The refusal for the first unread ADT, if any.
    fn unread_refusal(&self) -> Option<NotChecked> {
        self.unread.map(|(adt, at)| NotChecked::Fact { adt, at })
    }

    fn adt(&mut self, k: ItemKey) -> Option<LinearAdt> {
        let a = self.lin.adt(k);
        if a.is_none() {
            self.note_unread(k);
        }
        a
    }

    fn mark_bits(m: Mark) -> u8 {
        match m {
            Mark::None => 0,
            Mark::Linear => L,
            Mark::MustHandle => M,
        }
    }

    /// The kinds of marked value `t` itself is (its ADT's mark).
    fn own(&mut self, t: PTy) -> u8 {
        match self.tys.node(t) {
            Ok(PNode::Adt(k, _)) => self.adt(k).map_or(0, |a| Self::mark_bits(a.mark)),
            _ => 0,
        }
    }

    /// The kinds of marked value `t` holds, itself or in a part.
    fn holds(&mut self, t: PTy) -> u8 {
        self.holds_at(t, 0)
    }

    fn holds_at(&mut self, t: PTy, depth: u32) -> u8 {
        if let Some(&(_, b)) = self.memo.iter().find(|(m, _)| *m == t) {
            return b;
        }
        if depth > MOST_TY_DEPTH {
            self.bound = true;
            return 0;
        }
        let tys = self.tys;
        let bits = match tys.node(t) {
            Ok(PNode::Adt(k, args)) => match self.adt(k) {
                Some(a) => {
                    let args = tys.list(args).unwrap_or(&[]);
                    Self::mark_bits(a.mark) | self.apply(a.holds, args, depth)
                }
                None => 0,
            },
            Ok(PNode::Tuple(l) | PNode::Record(_, l)) => {
                let mut b = 0;
                for &e in tys.list(l).unwrap_or(&[]) {
                    b |= self.holds_at(e, depth + 1);
                }
                b
            }
            Ok(PNode::Array(e, _) | PNode::Slice(e) | PNode::Pat(e, _)) => self.holds_at(e, depth + 1),
            _ => 0,
        };
        self.memo.push((t, bits));
        bits
    }

    /// `h` at the type arguments `args`.
    fn apply(&mut self, h: Holds, args: &[PTy], depth: u32) -> u8 {
        let mut b = h.fixed;
        for (i, &a) in args.iter().enumerate().take(64) {
            let bit = 1u64 << i;
            if h.args & bit != 0 {
                let sub = self.holds_at(a, depth + 1);
                b |= if h.args_m & bit != 0 { sub } else { sub & !M };
            }
        }
        b
    }

    fn field_count(&mut self, k: ItemKey, v: u32) -> u32 {
        match self.lin.field_count(k, v) {
            Some(n) => n,
            None => {
                self.note_unread(k);
                0
            }
        }
    }

    fn field_bits(&mut self, k: ItemKey, args: &[PTy], v: u32, f: u32) -> u8 {
        match self.lin.field(k, v, f) {
            Some(h) => self.apply(h, args, 0),
            None => {
                self.note_unread(k);
                0
            }
        }
    }
}

/// The check of one body (the owner's flow, or an `async fn`'s root block's; closures and
/// nested async blocks are refused by kind).
pub fn check_linear<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    lin: &dyn LinearFacts,
    alloc: A,
) -> Result<LinearOutcome<A>, NotChecked> {
    // The checked types' table, as the lowering reads it (`Lower::new`).
    let mut types = Types { tys: ck.types.view(), lin, memo: Vec::new_in(alloc), unread: None, here: MetAt::Range { lo: 0, hi: 0 }, bound: false };
    // The gate, and the kinds the flow does not follow.
    let mut out: Vec<LinearFinding, A> = Vec::new_in(alloc);
    let mut any = false;
    // The bodies no flow here walks: each closure's, and each async block's but an `async fn`'s
    // root block (its flow is the one checked below).
    let mut closures: Vec<(u32, u32, LinearKind), A> = Vec::new_in(alloc);
    for (i, x) in body.exprs.iter().enumerate() {
        let (cb, kind) = match *x {
            Expr::Closure { body: cb, .. } => (cb, LinearKind::InClosure),
            Expr::AsyncBlock { body: cb, .. } if !(body.coroutine.is_some() && ExprId(i as u32) == body.root) => (cb, LinearKind::InAsyncBlock),
            _ => continue,
        };
        if let Some(r) = body.expr_ranges.get(cb.ix()) {
            closures.push((r.start, r.end, kind));
        }
    }
    for (i, &t) in ck.expr_ty.iter().enumerate() {
        if let Some(r) = body.expr_ranges.get(i) {
            types.here = MetAt::Range { lo: r.start, hi: r.end };
        }
        let bits = types.holds(t);
        if bits == 0 {
            continue;
        }
        any = true;
        let e = ExprId(i as u32);
        let Some(r) = body.expr_ranges.get(i) else { continue };
        let must_handle = bits & L == 0;
        let at = |kind| LinearFinding { lo: r.start, hi: r.end, kind, must_handle };
        // The innermost such body names the kind.
        if let Some(&(_, _, kind)) = closures.iter().filter(|&&(lo, hi, _)| lo <= r.start && r.end <= hi).min_by_key(|&&(lo, hi, _)| hi - lo) {
            out.push(at(kind));
        }
        if let Some(Expr::Path(..)) = body.exprs.get(i)
            && let Some(row) = crate::first_row(ck.expr_defs.column::<0>(), e)
            && matches!(ck.expr_defs.column::<1>()[row], Def::Const(_) | Def::Static(..))
        {
            out.push(at(LinearKind::FromConst));
        }
    }
    for (i, &t) in ck.pat_ty.iter().enumerate() {
        if let Some(r) = body.pat_ranges.get(i) {
            types.here = MetAt::Range { lo: r.start, hi: r.end };
        }
        any |= types.holds(t) != 0;
    }
    if let Some(why) = types.unread_refusal() {
        return Err(why);
    }
    if types.bound {
        return Err(TY_BOUND);
    }
    if !any {
        return Ok(LinearOutcome::NoLinear);
    }
    // The body lowered again, its tables kept (the same lowering the borrow check ran); an
    // `async fn`'s root block as borrows.rs lowers it (coroutine.rs `lower_async`).
    let (mut l, flow) = if body.coroutine.is_some() {
        crate::coroutine::lower_async_linear(body, ck, facts, alloc).map_err(NotChecked::Lowering)?
    } else {
        let mut l: blaze_own::Box<crate::Lower<'_, '_, F, A, crate::one_call::Production>, A> = crate::Lower::new(body, ck, facts, alloc);
        l.lin = Some(Hooks::new_in(alloc));
        let ran = l.run();
        l.finish_held(ran).map_err(NotChecked::Lowering)?;
        let b = core::mem::replace(&mut l.b, crate::builder::Builder::new(blaze_flow::FlowBuilder::new_in(1, 0, alloc)));
        let flow = b
            .finish()
            .map_err(|_| NotChecked::Lowering(Refusal { form: Form::Builder, range: crate::range_of(body, body.root) }))?;
        (l, flow)
    };
    let Some(hooks) = l.lin.take() else {
        return Err(NotChecked::Bound { what: "the lowering's linearity tables (not kept)", limit: 0 });
    };
    {
        let mut pass = Pass::new(&flow, &hooks, &*l, &mut types, alloc)?;
        pass.run(&mut out)?;
    }
    if let Some(why) = types.unread_refusal() {
        return Err(why);
    }
    if types.bound {
        return Err(TY_BOUND);
    }
    out.sort_unstable();
    out.dedup();
    Ok(LinearOutcome::Checked(out))
}

/// What one switch edge proves of its scrutinee row.
#[derive(Clone, Copy, Debug)]
enum EdgeFact {
    /// The row matched pattern `pat` ([`Pass::narrow`]); `unguarded`: no guard follows, so a
    /// variant test of a must-handle error in it consumes the error.
    Is { at: Place, pat: PatId, unguarded: bool },
    /// The row is not variant `v`.
    Not { at: Place, v: u32 },
}

struct Pass<'p, 'b, 'c, 't, 'l, A: Allocator + Copy, F: Facts> {
    flow: &'p Flow<A>,
    lower: &'p crate::Lower<'b, 'c, F, A, crate::one_call::Production>,
    types: &'p mut Types<'t, 'l, A>,
    /// Per row: its type, whether it is behind a `Deref`, its own and its uncovered bits.
    ty: Vec<Option<PTy>, A>,
    deref: Vec<bool, A>,
    own: Vec<u8, A>,
    rest: Vec<u8, A>,
    /// Per row, the bits it may carry: a row under a struct's field carries no must-handle bit
    /// (errors-must-be-handled.md phase 2: the move into the field consumed the error).
    mmask: Vec<u8, A>,
    /// Per local, its rows.
    rows: Vec<Vec<u32, A>, A>,
    /// Per switch statement and target index, its facts: `(stmt, target, fact)`, sorted.
    edges: Vec<(Stmt, u32, EdgeFact), A>,
    /// Per aggregate statement: its variant (an enum's) and each operand's field.
    aggs: Vec<(Stmt, Option<u32>, Vec<u32, A>), A>,
    /// Per call range: what its callee does.
    calls: Vec<(u32, u32, Callee), A>,
    alloc: A,
}

impl<'p, 'b, 'c, 't, 'l, A: Allocator + Copy, F: Facts> Pass<'p, 'b, 'c, 't, 'l, A, F> {
    fn new(
        flow: &'p Flow<A>,
        hooks: &Hooks<A>,
        lower: &'p crate::Lower<'b, 'c, F, A, crate::one_call::Production>,
        types: &'p mut Types<'t, 'l, A>,
        alloc: A,
    ) -> Result<Self, NotChecked> {
        let m = flow.places.len();
        if m.saturating_mul(flow.blocks.len()) > MOST_STATES {
            return Err(NotChecked::Bound { what: "the linearity check's states (blocks times place rows)", limit: MOST_STATES as u64 });
        }
        let mut p = Pass {
            flow,
            lower,
            types,
            ty: Vec::new_in(alloc),
            deref: Vec::new_in(alloc),
            own: Vec::new_in(alloc),
            rest: Vec::new_in(alloc),
            mmask: Vec::new_in(alloc),
            rows: Vec::new_in(alloc),
            edges: Vec::new_in(alloc),
            aggs: Vec::new_in(alloc),
            calls: Vec::new_in(alloc),
            alloc,
        };
        for _ in 0..flow.locals {
            p.rows.push(Vec::new_in(alloc));
        }
        for q in 0..m {
            let row = flow.places[q];
            let ty = match hooks.place_ty.get(q).copied().unwrap_or(Slot::Unset) {
                Slot::Ty(t) => Some(t),
                Slot::Ref => None,
                Slot::Unset if row.local == Local(0) => None,
                Slot::Unset => return Err(NotChecked::Untyped(Place(q as u32))),
            };
            p.ty.push(ty);
            let up = row.parent.is_some_and(|u| p.deref.get(u.index()).copied().unwrap_or(true));
            p.deref.push(up || row.proj == Some(Proj::Deref));
            if let Some(list) = p.rows.get_mut(row.local.index()) {
                list.push(q as u32);
            }
        }
        // Rows are made parent first, so a parent's mask is known before its children's.
        for q in 0..m {
            let row = flow.places[q];
            p.types.here = MetAt::Row { local: row.local.index() as u32 };
            let mask = match row.parent {
                None => u8::MAX,
                Some(up) => {
                    let above = p.mmask.get(up.index()).copied().unwrap_or(u8::MAX);
                    let in_struct = matches!(row.proj, Some(Proj::Field(_))) && p.is_struct(up);
                    if in_struct { above & !(M | (M << REST_SHIFT)) } else { above }
                }
            };
            p.mmask.push(mask);
        }
        for q in 0..m {
            p.types.here = MetAt::Row { local: flow.places[q].local.index() as u32 };
            let (o, r) = p.row_bits(Place(q as u32));
            let mask = p.mmask[q];
            p.own.push(o & mask);
            p.rest.push(r & (mask >> REST_SHIFT));
        }
        for &(s, e, fmt) in hooks.aggs.iter() {
            p.at_stmt(s);
            p.agg_row(s, e, fmt);
        }
        for &(s, e) in hooks.arms.iter() {
            p.at_stmt(s);
            p.arm_facts(s, e);
        }
        for &(s, pat) in hooks.lets.iter() {
            p.at_stmt(s);
            if let Some(on) = p.switch_on(s) {
                p.edges.push((s, 0, EdgeFact::Is { at: on, pat, unguarded: true }));
                let mut nots: Vec<EdgeFact, A> = Vec::new_in(alloc);
                p.not_facts(on, pat, 0, &mut nots);
                for &f in nots.iter() {
                    p.edges.push((s, 1, f));
                }
            }
        }
        // An or-pattern's binding switch: edge `i` proves alternative `i` (guarded or not is
        // the arm's, unknown here: taken as guarded, so it consumes nothing).
        for &(s, pat) in hooks.ors.iter() {
            let (Some(on), Some(&Pat::Or { alts })) = (p.switch_on(s), lower.body.pats.get(pat.ix())) else { continue };
            for (i, &a) in lower.body.pat_lists.get(alts.range()).unwrap_or(&[]).iter().enumerate() {
                p.edges.push((s, i as u32, EdgeFact::Is { at: on, pat: a, unguarded: false }));
            }
        }
        p.edges.sort_unstable_by_key(|&(s, k, _)| (s, k));
        let body = lower.body;
        for (i, x) in body.exprs.iter().enumerate() {
            if !matches!(x, Expr::Call { .. } | Expr::MethodCall { .. }) {
                continue;
            }
            let Some((k, _)) = lower.callee_of(ExprId(i as u32)) else { continue };
            let c = p.types.lin.callee(k);
            if c != Callee::Plain
                && let Some(r) = body.expr_ranges.get(i)
            {
                p.calls.push((r.start, r.end, c));
            }
        }
        Ok(p)
    }

    /// The check is at statement `s`: an ADT asked about now is met at its range ([`MetAt`]).
    fn at_stmt(&mut self, s: Stmt) {
        let span = self.flow.stmt(s).span;
        self.types.here = MetAt::Range { lo: span.lo, hi: span.hi };
    }

    /// Row `p`'s type is a struct (not an enum, not `Box`): what a move into its field puts there
    /// is no must-handle value of it. A row behind a reference (`*self`, `*key` of `key.0`) is
    /// none: it and every row under it hold nothing the check follows ([`Pass::row_bits`],
    /// [`Pass::untracked`]), so its mask is never read, and its ADT, reached only through a
    /// reference, is not one the facts gather (owned positions only): asking it was the
    /// `NotChecked::Fact` of every body naming a marked type that read a field through a
    /// reference.
    fn is_struct(&mut self, p: Place) -> bool {
        if self.deref[p.index()] {
            return false;
        }
        let Some(t) = self.ty.get(p.index()).copied().flatten() else { return false };
        match self.types.tys.node(t) {
            Ok(PNode::Adt(k, _)) => self.types.adt(k).is_some_and(|a| !a.is_enum && !a.boxed && !a.holder),
            _ => false,
        }
    }

    /// Each row of `p` kept to the bits it may carry ([`Pass::mmask`]).
    fn masked(&self, st: &mut [u8], p: Place) {
        for q in self.collect(p) {
            st[q] &= self.mmask[q];
        }
    }

    fn child(&self, q: Place, proj: Proj) -> Option<Place> {
        let row = self.flow.places[q.index()];
        self.rows.get(row.local.index())?.iter().map(|&r| Place(r)).find(|&r| {
            let rr = self.flow.places[r.index()];
            rr.parent == Some(q) && rr.proj == Some(proj)
        })
    }

    /// `q`'s own bits and the bits of the parts of it no row covers.
    fn row_bits(&mut self, q: Place) -> (u8, u8) {
        if self.deref[q.index()] {
            return (0, 0);
        }
        let Some(t) = self.ty.get(q.index()).copied().flatten() else { return (0, 0) };
        let row = self.flow.places[q.index()];
        let downcast = match row.proj {
            Some(Proj::Downcast(v)) => Some(v),
            _ => None,
        };
        let tys = self.types.tys;
        match tys.node(t) {
            Ok(PNode::Adt(k, args)) => {
                let Some(a) = self.types.adt(k) else { return (0, 0) };
                let args = tys.list(args).unwrap_or(&[]);
                let own = if downcast.is_some() { 0 } else { Types::<A>::mark_bits(a.mark) };
                let mut rest = 0;
                if a.boxed {
                    if self.child(q, Proj::DerefBox).is_none()
                        && let Some(&c) = args.first()
                    {
                        rest |= self.types.holds(c);
                    }
                    return (own, rest);
                }
                if a.holder && downcast.is_none() {
                    rest |= self.types.apply(Holds::ALL_ARGS, args, 0);
                }
                // Variant `v`'s fields that no row under `base` covers (`None`: no row at all).
                let uncovered = |this: &mut Self, v: u32, base: Option<Place>| -> u8 {
                    let n = this.types.field_count(k, v);
                    let mut b = 0;
                    for f in 0..n {
                        if base.and_then(|base| this.child(base, Proj::Field(f))).is_some() {
                            continue;
                        }
                        b |= this.types.field_bits(k, args, v, f);
                    }
                    b
                };
                match (a.is_enum, downcast) {
                    // A whole enum: the variants without a `Downcast` row are uncovered here;
                    // each `Downcast` row answers for its own.
                    (true, None) => {
                        for v in 0..a.variants {
                            if self.child(q, Proj::Downcast(v)).is_none() {
                                rest |= uncovered(self, v, None);
                            }
                        }
                    }
                    (_, Some(v)) => rest |= uncovered(self, v, Some(q)),
                    (false, None) => rest |= uncovered(self, 0, Some(q)),
                }
                (own, rest)
            }
            Ok(PNode::Tuple(l) | PNode::Record(_, l)) => {
                let mut rest = 0;
                for (i, &e) in tys.list(l).unwrap_or(&[]).iter().enumerate() {
                    if self.child(q, Proj::Field(i as u32)).is_none() {
                        rest |= self.types.holds(e);
                    }
                }
                (0, rest)
            }
            Ok(PNode::Array(e, _) | PNode::Slice(e) | PNode::Pat(e, _)) => (0, self.types.holds(e)),
            _ => (0, 0),
        }
    }

    fn switch_on(&self, s: Stmt) -> Option<Place> {
        match self.flow.stmt(s).kind {
            StmtKind::Switch { on, .. } => Some(on),
            _ => None,
        }
    }

    fn agg_row(&mut self, s: Stmt, e: ExprId, fmt: bool) {
        let mut fields: Vec<u32, A> = Vec::new_in(self.alloc);
        let StmtKind::Assign { value: Value::Aggregate(ops), .. } = self.flow.stmt(s).kind else { return };
        let n = (ops.end - ops.start) as usize;
        if fmt {
            return;
        }
        let Ok(t) = self.lower.expr_ty(e) else { return };
        match self.types.tys.node(t) {
            Ok(PNode::Tuple(_) | PNode::Record(..)) => {
                for j in 0..n {
                    fields.push(j as u32);
                }
                self.aggs.push((s, None, fields));
            }
            Ok(PNode::Adt(k, _)) => {
                let Ok(Some((v, fs))) = self.lower.literal_fields(e, crate::TyD::of(t), n) else { return };
                fields.extend_from_slice(&fs);
                let is_enum = self.types.adt(k).is_some_and(|a| a.is_enum);
                self.aggs.push((s, is_enum.then_some(v), fields));
            }
            _ => {}
        }
    }

    /// `pat` with its `x @` bindings taken off.
    fn strip(&self, pat: PatId) -> PatId {
        let body = self.lower.body;
        let mut p = pat;
        for _ in 0..MOST_PATH {
            match body.pats.get(p.ix()) {
                Some(Pat::Bind { sub: Some(s), .. }) => p = *s,
                _ => break,
            }
        }
        p
    }

    /// The constructor pattern `p` (already [`Pass::strip`]ped): its ADT, variant and each
    /// subpattern with the field it matches. `None`: not a constructor's pattern (a constant's
    /// path, a literal), more subpatterns than fields, or a field the facts do not name: no
    /// narrowing by it (stricter).
    fn ctor_fields(&mut self, p: PatId) -> Option<(ItemKey, u32, Vec<(u32, PatId), A>)> {
        let body = self.lower.body;
        let shape = *body.pats.get(p.ix())?;
        let (adt, v) = match self.lower.pat_def(p) {
            Some(Def::Ctor { adt, variant, .. }) => (adt, variant),
            _ => return None,
        };
        let mut list: Vec<(u32, PatId), A> = Vec::new_in(self.alloc);
        match shape {
            Pat::TupleStruct { elems, rest, .. } => {
                let subs = body.pat_lists.get(elems.range()).unwrap_or(&[]);
                let n = self.types.field_count(adt, v) as usize;
                if subs.len() > n {
                    return None;
                }
                for (j, &sp) in subs.iter().enumerate() {
                    list.push((crate::field_index(j, subs.len(), n, rest), sp));
                }
            }
            Pat::Struct { fields, .. } => {
                for fp in body.field_pats.get(fields.range()).unwrap_or(&[]) {
                    match self.lower.facts.field(adt, v, fp.name) {
                        Some(i) => list.push((i, fp.pat)),
                        // Unnamed by the facts: refused by its type check's ADT, and here taken
                        // as no pattern at all (no narrowing, no `Not`).
                        None => return None,
                    }
                }
            }
            Pat::Path(_) => {}
            _ => return None,
        }
        Some((adt, v, list))
    }

    /// The tuple pattern `p`'s subpatterns, each with its element index, for a tuple of `n`
    /// elements (the `..` left out).
    fn tuple_fields(&self, p: PatId, n: usize) -> Option<Vec<(u32, PatId), A>> {
        let body = self.lower.body;
        let Some(&Pat::Tuple { elems, rest }) = body.pats.get(p.ix()) else { return None };
        let subs = body.pat_lists.get(elems.range()).unwrap_or(&[]);
        if subs.len() > n {
            return None;
        }
        let mut list: Vec<(u32, PatId), A> = Vec::new_in(self.alloc);
        for (j, &sp) in subs.iter().enumerate() {
            list.push((crate::field_index(j, subs.len(), n, rest), sp));
        }
        Some(list)
    }

    /// What a value matched by `pat` may still hold, from the pattern alone (for a part no row
    /// covers): the type's kinds, less the variants the pattern rules out, less the
    /// must-handle mark of an error an unguarded variant test consumes. Unknown: everything.
    fn residual(&mut self, pat: PatId, unguarded: bool, depth: u32) -> u8 {
        let body = self.lower.body;
        let p = self.strip(pat);
        let Some(&t) = self.lower.ck.pat_ty.get(p.ix()) else { return L | M };
        if depth > MOST_PATH as u32 {
            return self.types.holds(t);
        }
        let tys = self.types.tys;
        match body.pats.get(p.ix()).copied() {
            Some(Pat::Or { alts }) => {
                let mut b = 0;
                for &a in body.pat_lists.get(alts.range()).unwrap_or(&[]) {
                    b |= self.residual(a, unguarded, depth + 1);
                }
                b
            }
            Some(Pat::Tuple { .. }) => {
                let Ok(PNode::Tuple(l)) = tys.node(t) else { return self.types.holds(t) };
                let elems = tys.list(l).unwrap_or(&[]);
                let Some(list) = self.tuple_fields(p, elems.len()) else { return self.types.holds(t) };
                let mut b = 0;
                for (i, &e) in elems.iter().enumerate() {
                    b |= match list.iter().find(|&&(f, _)| f as usize == i) {
                        Some(&(_, sp)) => self.residual(sp, unguarded, depth + 1) & self.types.holds(e),
                        None => self.types.holds(e),
                    };
                }
                b
            }
            Some(Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Path(_)) => {
                let Ok(PNode::Adt(k, args)) = tys.node(t) else { return self.types.holds(t) };
                let args = tys.list(args).unwrap_or(&[]);
                let Some(a) = self.types.adt(k) else { return self.types.holds(t) };
                let Some((adt, v, list)) = self.ctor_fields(p) else { return self.types.holds(t) };
                if adt != k || a.boxed {
                    return self.types.holds(t);
                }
                let mut b = Types::<A>::mark_bits(a.mark);
                if unguarded && a.mark == Mark::MustHandle && a.is_enum {
                    b &= !M;
                }
                if a.holder {
                    b |= self.types.apply(Holds::ALL_ARGS, args, 0);
                }
                for f in 0..self.types.field_count(k, v) {
                    let fb = self.types.field_bits(k, args, v, f);
                    b |= match list.iter().find(|&&(g, _)| g == f) {
                        Some(&(_, sp)) => self.residual(sp, unguarded, depth + 1) & fb,
                        None => fb,
                    };
                }
                b
            }
            _ => self.types.holds(t),
        }
    }

    /// What a failed unguarded `pat` at row `on` proves to the later arms, into `out`: a
    /// variant of an enum ruled out when the pattern is that variant with irrefutable
    /// subpatterns; each alternative's when it is an or-pattern; at a tuple's element row when
    /// one element alone is refutable.
    fn not_facts(&mut self, on: Place, pat: PatId, depth: u32, out: &mut Vec<EdgeFact, A>) {
        if depth > MOST_PATH as u32 || self.untracked(on) {
            return;
        }
        let body = self.lower.body;
        let p = self.strip(pat);
        match body.pats.get(p.ix()).copied() {
            Some(Pat::Or { alts }) => {
                for &a in body.pat_lists.get(alts.range()).unwrap_or(&[]) {
                    self.not_facts(on, a, depth + 1, out);
                }
            }
            Some(Pat::Tuple { elems, .. }) => {
                let n = body.pat_lists.get(elems.range()).map_or(0, |l| l.len());
                let Some(t) = self.ty.get(on.index()).copied().flatten() else { return };
                let Ok(PNode::Tuple(l)) = self.types.tys.node(t) else { return };
                let arity = self.types.tys.list(l).map_or(n, |l| l.len());
                let Some(list) = self.tuple_fields(p, arity) else { return };
                let mut refutable = list.iter().filter(|&&(_, sp)| !irrefutable(body, sp));
                if let (Some(&(f, sp)), None) = (refutable.next(), refutable.next())
                    && let Some(c) = self.child(on, Proj::Field(f))
                {
                    self.not_facts(c, sp, depth + 1, out);
                }
            }
            Some(Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Path(_)) => {
                let Some((adt, v, list)) = self.ctor_fields(p) else { return };
                if !self.types.adt(adt).is_some_and(|a| a.is_enum) {
                    return;
                }
                if list.iter().all(|&(_, sp)| irrefutable(body, sp)) {
                    out.push(EdgeFact::Not { at: on, v });
                }
            }
            _ => {}
        }
    }

    fn arm_facts(&mut self, s: Stmt, e: ExprId) {
        let Some(on) = self.switch_on(s) else { return };
        let body = self.lower.body;
        let Some(Expr::Match { arms, .. }) = body.exprs.get(e.ix()).copied() else { return };
        let arms = body.arms.get(arms.range()).unwrap_or(&[]);
        let mut nots: Vec<EdgeFact, A> = Vec::new_in(self.alloc);
        for (i, arm) in arms.iter().enumerate() {
            let unguarded = arm.guard.is_none();
            for &n in nots.iter() {
                self.edges.push((s, i as u32, n));
            }
            self.edges.push((s, i as u32, EdgeFact::Is { at: on, pat: arm.pat, unguarded }));
            if unguarded {
                self.not_facts(on, arm.pat, 0, &mut nots);
            }
        }
    }

    fn content(&self, st: &[u8], p: Place) -> u8 {
        let mut b = 0;
        for q in self.subtree(p) {
            b |= (st[q] & OWN) | (st[q] >> REST_SHIFT);
        }
        b
    }

    fn subtree(&self, p: Place) -> impl Iterator<Item = usize> + '_ {
        let local = self.flow.places[p.index()].local;
        self.rows.get(local.index()).into_iter().flat_map(|v| v.iter()).map(|&r| r as usize).filter(move |&r| self.flow.is_prefix(p, Place(r as u32)))
    }

    fn zero(&self, st: &mut [u8], p: Place) {
        let rows: Vec<usize, A> = self.collect(p);
        for q in rows {
            st[q] = 0;
        }
    }

    fn collect(&self, p: Place) -> Vec<usize, A> {
        let mut v = Vec::new_in(self.alloc);
        for q in self.subtree(p) {
            v.push(q);
        }
        v
    }

    /// Every row of `p` set as a value of its type it knows nothing of (a call's result).
    fn fill(&self, st: &mut [u8], p: Place) {
        for q in self.collect(p) {
            st[q] = self.own[q] | (self.rest[q] << REST_SHIFT);
        }
    }

    /// The projections from `base` down to `q` (`None` past [`MOST_PATH`] or not under it).
    fn path(&self, base: Place, q: Place) -> Option<([Proj; MOST_PATH], usize)> {
        let mut out = [Proj::Deref; MOST_PATH];
        let mut n = 0;
        let mut cur = q;
        while cur != base {
            let row = self.flow.places[cur.index()];
            if n >= MOST_PATH {
                return None;
            }
            out[n] = row.proj?;
            n += 1;
            cur = row.parent?;
        }
        out[..n].reverse();
        Some((out, n))
    }

    /// The deepest row under `base` along `path`, and whether it is the whole path.
    fn descend(&self, base: Place, path: &[Proj]) -> (Place, bool) {
        let mut cur = base;
        for &proj in path {
            match self.child(cur, proj) {
                Some(c) => cur = c,
                None => return (cur, false),
            }
        }
        (cur, true)
    }

    /// `dest` (already zeroed) written from the snapshot `src` (rows of the source with their
    /// bits, as paths from it).
    ///
    /// A row with a counterpart keeps its `OWN` bits, and of its `REST` bits only those its own
    /// uncovered parts can hold (its `rest` column): the source's `REST` speaks of the parts no
    /// SOURCE row covers, and a part a `dest` row covers is that row's to carry (the `else`
    /// arm below gives it what its type holds). Copied whole, a `REST` bit of a part `dest`
    /// covers stays on the parent after each covering row is moved out: `let (l, n, c) = r?;`,
    /// where `r?`'s value is a move from the `Continue` field (no rows under it) into a
    /// temporary the pattern splits into `.0`, `.1`, `.2` (blaze-cli peer.rs `run`, check-13).
    /// A source row with no counterpart under `dest` puts its bits into the deepest one (the
    /// second loop), so nothing the source may hold is lost.
    fn write_from(&self, st: &mut [u8], dest: Place, src: Place, snap: &[(usize, u8)]) {
        for q in self.collect(dest) {
            let Some((path, n)) = self.path(dest, Place(q as u32)) else { continue };
            let (r, whole) = self.descend(src, &path[..n]);
            let bits = snap.iter().find(|(x, _)| *x == r.index()).map_or(0, |&(_, b)| b);
            st[q] = if whole {
                (bits & OWN) | (bits & (self.rest[q] << REST_SHIFT))
            } else if bits >> REST_SHIFT != 0 {
                self.own[q] | (self.rest[q] << REST_SHIFT)
            } else {
                0
            };
        }
        // A source row with no counterpart under `dest`: its bits go into the deepest one.
        for &(r, bits) in snap {
            if bits == 0 {
                continue;
            }
            let Some((path, n)) = self.path(src, Place(r as u32)) else { continue };
            let (d, whole) = self.descend(dest, &path[..n]);
            if !whole {
                st[d.index()] |= ((bits & OWN) | (bits >> REST_SHIFT)) << REST_SHIFT;
            }
        }
        self.masked(st, dest);
    }

    fn snapshot(&self, st: &[u8], p: Place) -> Vec<(usize, u8), A> {
        let mut v = Vec::new_in(self.alloc);
        for q in self.subtree(p) {
            v.push((q, st[q]));
        }
        v
    }

    fn untracked(&self, p: Place) -> bool {
        self.deref[p.index()] || self.flow.places[p.index()].local == Local(0)
    }

    fn type_holds(&mut self, p: Place) -> u8 {
        match self.ty.get(p.index()).copied().flatten() {
            Some(t) => self.types.holds(t),
            None => 0,
        }
    }

    /// The moved place's rows cleared, and every row above it no longer whole.
    fn moved(&self, st: &mut [u8], p: Place) {
        self.zero(st, p);
        let mut cur = self.flow.places[p.index()].parent;
        while let Some(a) = cur {
            st[a.index()] &= !OWN;
            cur = self.flow.places[a.index()].parent;
        }
    }

    fn found(out: &mut Vec<LinearFinding, A>, s: blaze_flow::Span, kind: LinearKind, bits: u8) {
        out.push(LinearFinding { lo: s.lo, hi: s.hi, kind, must_handle: bits & L == 0 });
    }

    /// A drop point: what `p` still holds is reported (when `out` is given) and cleared.
    fn ends(&mut self, st: &mut [u8], p: Place, s: Stmt, out: Option<&mut Vec<LinearFinding, A>>) {
        if self.untracked(p) {
            if self.deref[p.index()] {
                let h = self.type_holds(p);
                if h != 0
                    && let Some(out) = out
                {
                    Self::found(out, self.flow.stmt(s).span, LinearKind::BehindRef, h);
                }
            }
            return;
        }
        let c = self.content(st, p);
        if c != 0
            && let Some(out) = out
        {
            Self::found(out, self.flow.stmt(s).span, LinearKind::Dropped, c);
        }
        self.zero(st, p);
    }

    /// One statement on `st`; findings go to `out` when it is given (the last pass).
    fn step(&mut self, s: Stmt, st: &mut [u8], mut out: Option<&mut Vec<LinearFinding, A>>) {
        self.at_stmt(s);
        let row = self.flow.stmt(s);
        match row.kind {
            StmtKind::Assign { dest, value } => {
                match value {
                    Value::Use(Operand::Move(src) | Operand::Copy(src)) => {
                        let snap = self.snapshot(st, src);
                        if matches!(value, Value::Use(Operand::Move(_))) {
                            self.moved(st, src);
                        }
                        self.write_dest(st, dest, s, out.as_deref_mut());
                        if !self.untracked(dest) {
                            self.zero(st, dest);
                            self.write_from(st, dest, src, &snap);
                        }
                    }
                    Value::Use(Operand::Const) => {
                        self.write_dest(st, dest, s, out.as_deref_mut());
                        if !self.untracked(dest) {
                            self.zero(st, dest);
                            st[dest.index()] = self.own[dest.index()];
                        }
                    }
                    Value::Borrow { .. } => {
                        self.write_dest(st, dest, s, out.as_deref_mut());
                        if !self.untracked(dest) {
                            self.zero(st, dest);
                        }
                    }
                    Value::Aggregate(ops) => self.aggregate(st, dest, s, ops, out.as_deref_mut()),
                }
            }
            StmtKind::Call { args, dest } => {
                let kind = self.calls.iter().find(|&&(lo, hi, _)| lo == row.span.lo && hi == row.span.hi).map(|&(_, _, c)| c);
                for (j, &o) in self.flow.ops(args).iter().enumerate() {
                    let Operand::Move(p) = o else { continue };
                    let c = self.content(st, p);
                    match kind {
                        Some(Callee::Forgets) if c != 0 => {
                            if let Some(out) = out.as_deref_mut() {
                                Self::found(out, row.span, LinearKind::Forgotten, c);
                            }
                        }
                        Some(Callee::DiscardsError) if j == 0 && c & M != 0 => {
                            if let Some(out) = out.as_deref_mut() {
                                Self::found(out, row.span, LinearKind::Discarded, M);
                            }
                        }
                        _ => {}
                    }
                    self.moved(st, p);
                }
                self.write_dest(st, dest, s, out.as_deref_mut());
                if !self.untracked(dest) {
                    self.zero(st, dest);
                    self.fill(st, dest);
                }
            }
            StmtKind::StorageLive(l) => {
                let p = self.flow.local_place(l);
                self.zero(st, p);
            }
            StmtKind::StorageDead(l) => {
                if l != Local(0) {
                    let p = self.flow.local_place(l);
                    self.ends(st, p, s, out);
                }
            }
            StmtKind::Drop(p) => self.ends(st, p, s, out),
            // Rule 5: the future may be dropped here, where no code of the body runs, so a
            // linear value live across it is a finding (a must-handle error is not: the cancel
            // edge is not the body's drop, [`Pass::run`]).
            StmtKind::Suspend { .. } => {
                for l in 1..self.flow.locals {
                    let p = self.flow.local_place(Local(l));
                    if self.untracked(p) {
                        continue;
                    }
                    let c = self.content(st, p) & L;
                    if c != 0
                        && let Some(out) = out.as_deref_mut()
                    {
                        Self::found(out, row.span, LinearKind::InCoroutine, c);
                    }
                }
            }
            StmtKind::Return => {
                for l in 1..self.flow.locals {
                    let p = self.flow.local_place(Local(l));
                    self.ends(st, p, s, out.as_deref_mut());
                }
            }
            _ => {}
        }
    }

    /// A write to `dest`: an overwrite of what it holds is reported; through a reference, the
    /// old value behind it is dropped untracked.
    fn write_dest(&mut self, st: &mut [u8], dest: Place, s: Stmt, out: Option<&mut Vec<LinearFinding, A>>) {
        if self.flow.places[dest.index()].local == Local(0) {
            return;
        }
        let span = self.flow.stmt(s).span;
        if self.deref[dest.index()] {
            let h = self.type_holds(dest);
            if h != 0
                && let Some(out) = out
            {
                Self::found(out, span, LinearKind::BehindRef, h);
            }
            return;
        }
        let c = self.content(st, dest);
        if c != 0
            && let Some(out) = out
        {
            Self::found(out, span, LinearKind::Overwritten, c);
        }
    }

    fn aggregate(&mut self, st: &mut [u8], dest: Place, s: Stmt, ops: blaze_flow::flow::Ops, out: Option<&mut Vec<LinearFinding, A>>) {
        let operands = self.flow.ops(ops);
        let mut snaps: Vec<(Place, Vec<(usize, u8), A>, bool), A> = Vec::new_in(self.alloc);
        for &o in operands {
            match o {
                Operand::Move(p) | Operand::Copy(p) => {
                    snaps.push((p, self.snapshot(st, p), true));
                    if let Operand::Move(_) = o {
                        self.moved(st, p);
                    }
                }
                Operand::Const => snaps.push((dest, Vec::new_in(self.alloc), false)),
            }
        }
        self.write_dest(st, dest, s, out);
        if self.untracked(dest) {
            return;
        }
        self.zero(st, dest);
        st[dest.index()] = self.own[dest.index()];
        let shape = self.aggs.iter().position(|(a, _, _)| *a == s);
        let tys = self.types.tys;
        let (adt, args, tuple) = match self.ty.get(dest.index()).copied().flatten().map(|t| tys.node(t)) {
            Some(Ok(PNode::Adt(k, a))) => (Some(k), tys.list(a).unwrap_or(&[]), None),
            Some(Ok(PNode::Tuple(l) | PNode::Record(_, l))) => (None, &[][..], tys.list(l).ok()),
            _ => (None, &[][..], None),
        };
        if let Some(k) = adt
            && self.types.adt(k).is_some_and(|a| a.holder)
        {
            let h = self.types.apply(Holds::ALL_ARGS, args, 0);
            st[dest.index()] |= h << REST_SHIFT;
        }
        for (j, (src, snap, placed)) in snaps.iter().enumerate() {
            let target = shape.and_then(|i| {
                let (_, v, fields) = &self.aggs[i];
                let f = *fields.get(j)?;
                let mut path = [Proj::Deref; 2];
                let n = match v {
                    Some(v) => {
                        path[0] = Proj::Downcast(*v);
                        path[1] = Proj::Field(f);
                        2
                    }
                    None => {
                        path[0] = Proj::Field(f);
                        1
                    }
                };
                Some((path, n, *v, f))
            });
            let Some((path, n, v, f)) = target else {
                // No field to put it in (an array, a closure, an unknown literal): the
                // aggregate holds it in a part no row follows.
                // A constant operand there is taken as holding what the aggregate's type holds
                // (`[Txn, Txn]`: stricter than its own mark).
                let c = if *placed { snap.iter().fold(0, |b, &(_, x)| b | (x & OWN) | (x >> REST_SHIFT)) } else { self.type_holds(dest) };
                st[dest.index()] |= c << REST_SHIFT;
                continue;
            };
            let (d, whole) = self.descend(dest, &path[..n]);
            if *placed {
                if whole {
                    self.write_from(st, d, *src, snap);
                } else {
                    let c = snap.iter().fold(0, |b, &(_, x)| b | (x & OWN) | (x >> REST_SHIFT));
                    st[d.index()] |= c << REST_SHIFT;
                }
            } else {
                // A constant operand: what its field's type holds (`Err(E::NotFound)`, a unit
                // struct `(Txn, 1)`).
                let c = match (adt, tuple.and_then(|l| l.get(f as usize))) {
                    (Some(k), _) => self.types.field_bits(k, args, v.unwrap_or(0), f),
                    (None, Some(&t)) => self.types.holds(t),
                    (None, None) => self.type_holds(dest),
                };
                if whole {
                    if c != 0 {
                        st[d.index()] = self.own[d.index()] | (self.rest[d.index()] << REST_SHIFT);
                    }
                } else {
                    st[d.index()] |= c << REST_SHIFT;
                }
            }
        }
        if self.is_struct(dest) {
            st[dest.index()] &= !(M << REST_SHIFT);
        }
        self.masked(st, dest);
    }

    /// What edge `k` of switch `s` proves, applied to `st`. A suspension's cancel edge
    /// ([`CANCEL`]) is followed holding nothing: the future is dropped by its owner there, as an
    /// unwind is (rule 3: neither is walked; a linear value live there was the `Suspend`'s
    /// finding).
    fn edge(&mut self, s: Stmt, k: u32, st: &mut [u8]) {
        if k == CANCEL {
            st.fill(0);
            return;
        }
        self.at_stmt(s);
        let lo = self.edges.partition_point(|&(x, y, _)| (x, y) < (s, k));
        let hi = self.edges.partition_point(|&(x, y, _)| (x, y) <= (s, k));
        for i in lo..hi {
            let (_, _, fact) = self.edges[i];
            self.apply_fact(st, fact);
        }
    }

    fn apply_fact(&mut self, st: &mut [u8], fact: EdgeFact) {
        match fact {
            EdgeFact::Is { at, pat, unguarded } => self.narrow(st, at, pat, unguarded, 0),
            EdgeFact::Not { at, v } => {
                if self.untracked(at) {
                    return;
                }
                if let Some(d) = self.child(at, Proj::Downcast(v)) {
                    self.zero(st, d);
                }
                let Some((k, _)) = self.adt_of(at) else { return };
                if let Some(a) = self.types.adt(k)
                    && a.variants == 2
                {
                    let none: Vec<(u32, PatId), A> = Vec::new_in(self.alloc);
                    self.variant_is(st, at, k, 1 - v.min(1), &none, false, 0);
                }
            }
        }
    }

    /// What matching `pat` proves of row `at`, applied to `st`. Every step only clears bits
    /// (a mask fixed by the pattern), so the facts of one edge apply in any order.
    /// - an or-pattern: what one of its alternatives proves (each applied to the rows as they
    ///   were, the results joined);
    /// - a tuple pattern: each element row narrowed by its subpattern; the elements no row
    ///   covers hold what their subpatterns let through ([`Pass::residual`]);
    /// - a constructor pattern: [`Pass::variant_is`];
    /// - anything else (a binding, `_`, a literal, a range, a slice, a reference): nothing.
    fn narrow(&mut self, st: &mut [u8], at: Place, pat: PatId, unguarded: bool, depth: u32) {
        if self.untracked(at) || depth > MOST_PATH as u32 {
            return;
        }
        let body = self.lower.body;
        let p = self.strip(pat);
        match body.pats.get(p.ix()).copied() {
            Some(Pat::Or { alts }) => {
                let saved = self.snapshot(st, at);
                let mut joined: Vec<u8, A> = Vec::new_in(self.alloc);
                joined.resize(saved.len(), 0);
                for &a in body.pat_lists.get(alts.range()).unwrap_or(&[]) {
                    for &(q, b) in saved.iter() {
                        st[q] = b;
                    }
                    self.narrow(st, at, a, unguarded, depth + 1);
                    for (j, &(q, _)) in saved.iter().enumerate() {
                        joined[j] |= st[q];
                    }
                }
                for (j, &(q, _)) in saved.iter().enumerate() {
                    st[q] = joined[j];
                }
            }
            Some(Pat::Tuple { .. }) => {
                let Some(t) = self.ty.get(at.index()).copied().flatten() else { return };
                let tys = self.types.tys;
                let Ok(PNode::Tuple(l)) = tys.node(t) else { return };
                let elems = tys.list(l).unwrap_or(&[]);
                let Some(list) = self.tuple_fields(p, elems.len()) else { return };
                let mut left = 0;
                for (i, &e) in elems.iter().enumerate() {
                    let sub = list.iter().find(|&&(f, _)| f as usize == i).map(|&(_, sp)| sp);
                    match (self.child(at, Proj::Field(i as u32)), sub) {
                        (Some(c), Some(sp)) => self.narrow(st, c, sp, unguarded, depth + 1),
                        (Some(_), None) => {}
                        (None, Some(sp)) => left |= self.residual(sp, unguarded, depth + 1) & self.types.holds(e),
                        (None, None) => left |= self.types.holds(e),
                    }
                }
                st[at.index()] &= OWN | (left << REST_SHIFT);
            }
            Some(Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Path(_)) => {
                let Some((adt, v, list)) = self.ctor_fields(p) else { return };
                if self.adt_of(at).is_none_or(|(k, _)| k != adt) {
                    return;
                }
                self.variant_is(st, at, adt, v, &list, unguarded, depth);
            }
            _ => {}
        }
    }

    /// Row `at` (of ADT `k`) is variant `v` (a struct's only one) with each field in `subs`
    /// matched by its subpattern: the rows of other variants hold nothing; an unguarded
    /// variant test of a must-handle error consumes it; a field's row is narrowed by its
    /// subpattern; what the fields no row covers still hold is kept in `at`'s (or `v`'s
    /// `Downcast` row's) uncovered bits. An unread field count is filed as the check's refusal
    /// (`Types::field_count`), never taken as "no fields".
    #[expect(clippy::too_many_arguments, reason = "the state, the row and its ADT, the variant, its subpatterns, the guard and the depth")]
    fn variant_is(&mut self, st: &mut [u8], at: Place, k: ItemKey, v: u32, subs: &[(u32, PatId)], unguarded: bool, depth: u32) {
        let Some(a) = self.types.adt(k) else { return };
        let Some((_, args)) = self.adt_of(at) else { return };
        if a.boxed {
            return;
        }
        let base = if a.is_enum {
            for w in 0..a.variants {
                if w != v
                    && let Some(d) = self.child(at, Proj::Downcast(w))
                {
                    self.zero(st, d);
                }
            }
            if unguarded && a.mark == Mark::MustHandle {
                st[at.index()] &= !M;
            }
            self.child(at, Proj::Downcast(v))
        } else {
            Some(at)
        };
        let n = self.types.field_count(k, v);
        let mut left = 0;
        for f in 0..n {
            let sub = subs.iter().find(|&&(g, _)| g == f).map(|&(_, sp)| sp);
            let row = base.and_then(|b| self.child(b, Proj::Field(f)));
            match (row, sub) {
                (Some(c), Some(sp)) => self.narrow(st, c, sp, unguarded, depth + 1),
                (Some(_), None) => {}
                (None, Some(sp)) => left |= self.residual(sp, unguarded, depth + 1) & self.types.field_bits(k, args, v, f),
                (None, None) => left |= self.types.field_bits(k, args, v, f),
            }
        }
        if a.holder {
            left |= self.types.apply(Holds::ALL_ARGS, args, 0);
        }
        match base {
            Some(b) if b != at => {
                st[at.index()] &= OWN;
                st[b.index()] &= OWN | (left << REST_SHIFT);
            }
            _ => st[at.index()] &= OWN | (left << REST_SHIFT),
        }
    }

    fn adt_of(&self, p: Place) -> Option<(ItemKey, &'t [PTy])> {
        let t = self.ty.get(p.index()).copied().flatten()?;
        match self.types.tys.node(t) {
            Ok(PNode::Adt(k, a)) => Some((k, self.types.tys.list(a).unwrap_or(&[]))),
            _ => None,
        }
    }

    /// The block's successors, each with the switch edge it is (`Some((stmt, index))`); a
    /// suspension's cancel edge is `Some((stmt, u32::MAX))` ([`Pass::edge`]).
    fn succs(&self, b: Block, mut f: impl FnMut(Block, Option<(Stmt, u32)>)) {
        let range = self.flow.blocks[b.index()];
        if range.end <= range.start {
            return;
        }
        let last = Stmt(range.end - 1);
        match self.flow.stmt(last).kind {
            StmtKind::Goto(t) => f(t, None),
            StmtKind::Switch { targets, .. } => {
                for (i, &t) in self.flow.succ[targets.start as usize..targets.end as usize].iter().enumerate() {
                    f(t, Some((last, i as u32)));
                }
            }
            StmtKind::Suspend { resume, cancel } => {
                f(resume, None);
                f(cancel, Some((last, CANCEL)));
            }
            StmtKind::Return | StmtKind::Unreachable => {}
            _ => {
                if let Some(&t) = self.flow.stmt_block.get(range.end as usize) {
                    f(t, None);
                }
            }
        }
    }

    fn run(&mut self, out: &mut Vec<LinearFinding, A>) -> Result<(), NotChecked> {
        let (nb, m) = (self.flow.blocks.len(), self.flow.places.len());
        if nb == 0 || self.flow.stmts.is_empty() {
            return Ok(());
        }
        let mut entry: Vec<u8, A> = Vec::new_in(self.alloc);
        entry.resize(nb * m, 0);
        let mut reached: Vec<bool, A> = Vec::new_in(self.alloc);
        reached.resize(nb, false);
        let start = self.flow.stmt_block[self.flow.entry().index()];
        if !self.types.lin.owner_consumes() {
            for l in 1..=self.flow.args {
                for q in self.collect(self.flow.local_place(Local(l))) {
                    entry[start.index() * m + q] = self.own[q] | (self.rest[q] << REST_SHIFT);
                }
            }
        }
        reached[start.index()] = true;
        let mut dirty: Vec<bool, A> = Vec::new_in(self.alloc);
        dirty.resize(nb, false);
        dirty[start.index()] = true;
        let mut cur: Vec<u8, A> = Vec::new_in(self.alloc);
        cur.resize(m, 0);
        let mut edge: Vec<u8, A> = Vec::new_in(self.alloc);
        edge.resize(m, 0);
        let limit = (nb as u64).saturating_mul(m as u64).saturating_mul(4).saturating_add(nb as u64 + 1);
        let mut pops = 0u64;
        while let Some(b) = dirty.iter().position(|&d| d) {
            dirty[b] = false;
            pops += 1;
            if pops > limit {
                return Err(NotChecked::Bound { what: "the linearity check's dataflow passes", limit });
            }
            cur.copy_from_slice(&entry[b * m..(b + 1) * m]);
            let range = self.flow.blocks[b];
            for s in range.start..range.end {
                self.step(Stmt(s), &mut cur, None);
            }
            let mut targets: Vec<(Block, Option<(Stmt, u32)>), A> = Vec::new_in(self.alloc);
            self.succs(Block(b as u32), |t, e| targets.push((t, e)));
            for (t, e) in targets {
                edge.copy_from_slice(&cur);
                if let Some((s, k)) = e {
                    self.edge(s, k, &mut edge);
                }
                let ti = t.index();
                let row = &mut entry[ti * m..(ti + 1) * m];
                let mut changed = !reached[ti];
                reached[ti] = true;
                for (x, &y) in row.iter_mut().zip(edge.iter()) {
                    if *x | y != *x {
                        *x |= y;
                        changed = true;
                    }
                }
                if changed {
                    dirty[ti] = true;
                }
            }
        }
        // The last pass: each reached block from its fixed entry, findings on.
        for b in 0..nb {
            if !reached[b] {
                continue;
            }
            cur.copy_from_slice(&entry[b * m..(b + 1) * m]);
            let range = self.flow.blocks[b];
            for s in range.start..range.end {
                self.step(Stmt(s), &mut cur, Some(&mut *out));
            }
        }
        Ok(())
    }
}

/// A pattern that matches every value of its type (a binding, `_`, a tuple of such).
fn irrefutable(body: &BodyView<'_>, p: PatId) -> bool {
    let mut stack = [p; MOST_PATH];
    let mut n = 1;
    while n > 0 {
        n -= 1;
        match body.pats.get(stack[n].ix()) {
            Some(Pat::Wild | Pat::Bind { sub: None, .. }) => {}
            Some(Pat::Bind { sub: Some(s), .. }) => {
                if n >= MOST_PATH {
                    return false;
                }
                stack[n] = *s;
                n += 1;
            }
            Some(Pat::Tuple { elems, .. }) => {
                for &e in body.pat_lists.get(elems.range()).unwrap_or(&[]) {
                    if n >= MOST_PATH {
                        return false;
                    }
                    stack[n] = e;
                    n += 1;
                }
            }
            _ => return false,
        }
    }
    true
}
