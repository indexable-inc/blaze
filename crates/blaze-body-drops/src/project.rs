//! [`project()`] projects a verified body into [`BorrowAir`] through [`BorrowAirBuilder`].
//! [`Projected`] maps rows in both directions.
//!
//! Each body row's borrow AIR form preserves the accesses needed for the move and borrow checks:
//!
//! ```text
//! body row                                   flow statement(s)
//! d = use O                                  d = O'                 (a constant is `const`)
//! d = borrow K P L 'o                        d = &K P' [L in 'o]    (the loan row's origin)
//! d = raw const|mut P                        d = (copy P')
//! d = len P                                  d = (copy P')
//! d = op(A, B), d = checked op(A, B)         d = (A', B')
//! d = unop(A), d = cast K(A) as T            d = (A')
//! d = repeat(A, cN)                          d = (A')
//! d = tuple|array|adt|closure|coroutine ()   d = const              (no operand: a constant)
//! d = tuple|array|adt|closure|coroutine (..) d = (..')
//! d = size T | align T | tls cN              d = const
//! d = discr P; switch copy|move d [..]       switch P' -> ..        (one flow row for both)
//! d = discr P  (lone, e.g. enum as int)      d = (copy P')
//! live _N, dead _N                           live _N, dead _N
//! activate LN                                activate LN'
//! fakeread P                                 k = copy P'            (a guard use)
//! deinit P                                   k = move P'            (the value ends: a move out)
//! setdiscr P variant N                       P' = const             (a write to the place)
//! goto B                                     goto B'
//! switch copy|move P [v -> B ..] else E      switch P' -> B' .. E'  (cases in value order, then E)
//! switch const cN [..] else E                k = const; switch k -> ..   (k: the scratch local)
//! call F(args) -> P then B unwind U          P' = call(F?, args'); goto B'   (F: a value callee's operand)
//! call F(args) unwind U  (diverges)          k = call(F?, args'); unreachable
//! drop P then B unwind U                     drop P'; goto B'
//! assert copy|move P == x, .. then B         switch P' -> B'        (a read of the condition)
//! assert const cN == x, .. then B            goto B'
//! suspend resume R cancel C                  suspend -> R', cancel C'
//! do O -> P resume R cancel C                k = O'; suspend -> W, cancel C'; W: P' = const; goto R'
//! return                                     return
//! unreachable, terminate                     unreachable
//! asm N(..) ..                               ProjectError::InlineAsm
//! a cleanup block (all its rows)             left out: `Projected::left_out`
//! ```
//!
//! Unwind edges are not projected: a flow has none ("the rebuilt path aborts on panic"), so
//! every cleanup block, entered only by an unwind edge (`verify`), is unreachable and is left
//! out whole with its rows, its loans and its subsets. Places: `.N:T` is `Field(N)`, `[_N]` is
//! `Index` (the flow's index names no local, so the read of the index local is not an access),
//! `#N` is `Downcast(N)`, constant index `[k]` is `ConstantIndex`, and subslice `[a..b]` is
//! `Subslice`.
//! Origins, placeholders, `mentions` and `known` carry over id for id; a body local `_N` is the
//! flow's `_N`, and the one flow local past them is the scratch local `k`.
#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_air::borrow::{self as air, BorrowAir, BorrowAirBuilder, Bound, FlowError};
use blaze_body::{self as bd, BlockKind, Callee, NONE, Operand, Proj, StmtKind, Value, Verified};
use blaze_flow::moves::{self, DropKind, Inits};
use blaze_flow::record::Plant;
use blaze_own::Vec;

/// A body row with no flow form, or a body the flow cannot hold: named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProjectError {
    /// An `asm!`: its operands' places and borrows have no borrow AIR form.
    InlineAsm { stmt: bd::Stmt },
    /// Local `local`, in `1..=args`, is not the argument at its index: a flow takes `1..=args`
    /// as its arguments, in order.
    ArgOrder { local: bd::Local },
    /// A borrow whose loan row is not this borrow's (another place, kind or statement).
    LoanRow { stmt: bd::Stmt, loan: bd::Loan },
    /// An activation of a loan no projected borrow issues (one of a left-out cleanup block).
    LoanLeftOut { stmt: bd::Stmt, loan: bd::Loan },
    /// A subset out of statement order (the body's promise), at this statement.
    SubsetOrder { at: bd::Stmt },
    /// A normal edge into a cleanup block, which is left out (verify refuses one).
    EdgeIntoCleanup { stmt: bd::Stmt, block: bd::Block },
    /// The flow builder refused what was projected.
    Flow(FlowError),
}

impl fmt::Display for ProjectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ProjectError::InlineAsm { stmt } => write!(f, "{stmt}: an `asm!` has no flow form"),
            ProjectError::ArgOrder { local } => write!(f, "{local}: not the argument at its index"),
            ProjectError::LoanRow { stmt, loan } => {
                write!(f, "{stmt}: loan {loan}'s row is not this borrow's")
            }
            ProjectError::LoanLeftOut { stmt, loan } => {
                write!(f, "{stmt}: activates {loan}, issued only in a cleanup block")
            }
            ProjectError::SubsetOrder { at } => {
                write!(f, "a subset at {at} is out of statement order")
            }
            ProjectError::EdgeIntoCleanup { stmt, block } => {
                write!(f, "{stmt}: a normal edge into cleanup block {block}")
            }
            ProjectError::Flow(e) => write!(f, "the flow builder refused the projection: {e:?}"),
        }
    }
}

/// A body's flow and the map both ways between their ids.
pub struct Projected<A: Allocator + Copy> {
    pub flow: BorrowAir<A>,
    /// Per body statement: its flow statement (the one a finding there names), or [`NONE`].
    flow_stmt: Vec<u32, A>,
    /// Per flow statement: the body row it was made for.
    body_stmt: Vec<u32, A>,
    flow_block: Vec<u32, A>,
    body_block: Vec<u32, A>,
    flow_place: Vec<u32, A>,
    /// Per flow place: the first body place projected to it, or [`NONE`] (the scratch local's).
    body_place: Vec<u32, A>,
    flow_loan: Vec<u32, A>,
    body_loan: Vec<u32, A>,
    /// The body's locals: flow local `l` below this is body local `l`.
    locals: u32,
    scratch: Option<air::Local>,
    left_out: Vec<bd::Block, A>,
    /// Each projected body `Drop`: its row, its flow statement and the flow place it drops.
    drops: Vec<(bd::Stmt, air::Stmt, air::Place), A>,
}

fn at(v: &[u32], i: usize) -> Option<u32> {
    match v.get(i) {
        Some(&x) if x != NONE => Some(x),
        _ => None,
    }
}

impl<A: Allocator + Copy> Projected<A> {
    /// The flow statement body row `s` became (a finding at it names this one); `None` for a
    /// row of a left-out cleanup block.
    pub fn flow_stmt(&self, s: bd::Stmt) -> Option<air::Stmt> {
        at(&self.flow_stmt, s.index()).map(air::Stmt)
    }

    /// The body row flow statement `s` was made for (a `goto` after a call, the call's row).
    pub fn body_stmt(&self, s: air::Stmt) -> Option<bd::Stmt> {
        at(&self.body_stmt, s.index()).map(bd::Stmt)
    }

    pub fn flow_block(&self, b: bd::Block) -> Option<air::Block> {
        at(&self.flow_block, b.index()).map(air::Block)
    }

    /// The original body block, if this block was projected directly from one.
    pub fn body_block(&self, b: air::Block) -> Option<bd::Block> {
        at(&self.body_block, b.index()).map(bd::Block)
    }

    pub fn flow_place(&self, p: bd::Place) -> Option<air::Place> {
        at(&self.flow_place, p.index()).map(air::Place)
    }

    /// The first body place projected to flow place `p` (two body indices `[_1]`, `[_2]` of one
    /// parent are one flow place); `None` for the scratch local's.
    pub fn body_place(&self, p: air::Place) -> Option<bd::Place> {
        at(&self.body_place, p.index()).map(bd::Place)
    }

    pub fn flow_local(&self, l: bd::Local) -> air::Local {
        air::Local(l.0)
    }

    /// The body local of flow local `l`; `None` for the scratch local.
    pub fn body_local(&self, l: air::Local) -> Option<bd::Local> {
        (l.0 < self.locals).then_some(bd::Local(l.0))
    }

    pub fn flow_loan(&self, l: bd::Loan) -> Option<air::Loan> {
        at(&self.flow_loan, l.index()).map(air::Loan)
    }

    pub fn body_loan(&self, l: air::Loan) -> Option<bd::Loan> {
        at(&self.body_loan, l.index()).map(bd::Loan)
    }

    /// The flow local that holds scratch values, if any.
    pub fn scratch(&self) -> Option<air::Local> {
        self.scratch
    }

    /// The cleanup blocks, left out with their rows (a flow has no unwind edge).
    pub fn left_out(&self) -> &[bd::Block] {
        &self.left_out
    }

    /// What drop elaboration does at each projected body `Drop`, in row order, from the move
    /// check's two dataflows (`blaze_flow::moves::drop_kind`).
    pub fn drop_kinds(&self, alloc: A) -> Result<Vec<(bd::Stmt, DropKind), A>, Bound> {
        let st = self.moves_inits(alloc)?;
        let mut out = Vec::with_capacity_in(self.drops.len(), alloc);
        for &(row, s, p) in self.drops.iter() {
            out.push((row, moves::drop_kind(&self.flow, &st, s, p)));
        }
        Ok(out)
    }

    /// Runs `blaze_flow::moves::inits` on the projected flow and returns the full dataflow state
    /// for callers that inspect partial-move sub-places directly.
    pub fn moves_inits(&self, alloc: A) -> Result<Inits<A>, Bound> {
        moves::inits(&self.flow, Plant::None, alloc)
    }

    /// Every projected `Drop` statement together with its flow statement and flow place.
    pub fn drop_sites(&self) -> &[(bd::Stmt, air::Stmt, air::Place)] {
        &self.drops
    }
}

fn filled<A: Allocator>(n: usize, alloc: A) -> Vec<u32, A> {
    let mut v = Vec::with_capacity_in(n, alloc);
    v.resize(n, NONE);
    v
}

fn borrow_kind(k: bd::BorrowKind) -> air::BorrowKind {
    match k {
        bd::BorrowKind::Shared => air::BorrowKind::Shared,
        bd::BorrowKind::Mut => air::BorrowKind::Mut,
        bd::BorrowKind::TwoPhase => air::BorrowKind::TwoPhase,
        bd::BorrowKind::Shallow => air::BorrowKind::Shallow,
        bd::BorrowKind::Out => air::BorrowKind::Out,
    }
}

fn span(s: bd::Span) -> air::Span {
    air::Span { lo: s.lo, hi: s.hi }
}

/// Projects `body` to its flow (the module doc gives each row's form).
pub fn project<A: Allocator + Copy>(
    body: Verified<'_>,
    alloc: A,
) -> Result<Projected<A>, ProjectError> {
    project_with_out_params(body, &[], alloc)
}

/// Projects `body` to its flow, marking any parameter in `out_params` as an `&out T` parameter
/// whose dereferenced pointee `(*arg)` starts uninitialized at function entry.
pub fn project_with_out_params<A: Allocator + Copy>(
    body: Verified<'_>,
    out_params: &[bd::Local],
    alloc: A,
) -> Result<Projected<A>, ProjectError> {
    let locals = body.locals();
    let args = body.args();
    for i in 1..=args {
        match body.local(bd::Local(i)).kind {
            bd::LocalKind::Arg(k) if k.checked_add(1) == Some(i) => {}
            _ => return Err(ProjectError::ArgOrder { local: bd::Local(i) }),
        }
    }
    let mut b = BorrowAirBuilder::new_in(locals, args, alloc);
    for &l in out_params {
        b.mark_out_param(air::Local(l.0));
    }
    for o in 0..body.origins() {
        b.origin(body.placeholder(bd::Origin(o)));
    }
    for (l, o) in body.local_origins() {
        b.mentions(l.0, air::Origin(o.0));
    }
    for (from, into) in body.known() {
        b.known(air::Origin(from.0), air::Origin(into.0));
    }

    // Places in row order: a parent is an earlier row (verify), so it is mapped first.
    let mut flow_place = filled(body.places() as usize, alloc);
    for i in 0..body.places() {
        let row = body.place(bd::Place(i));
        let p = match (row.parent, row.proj) {
            (Some(up), Some(proj)) => {
                let parent = air::Place(flow_place.get(up.index()).copied().unwrap_or(NONE));
                let proj = match proj {
                    Proj::Field { index, .. } => air::Proj::Field(index),
                    Proj::Deref => air::Proj::Deref,
                    Proj::DerefBox => air::Proj::DerefBox,
                    Proj::Index(_) => air::Proj::Index,
                    Proj::ConstIndex { offset, min_length, from_end } => {
                        air::Proj::ConstantIndex { offset, min_length, from_end }
                    }
                    Proj::Subslice { from, to, from_end } => {
                        air::Proj::Subslice { from, to, from_end }
                    }
                    Proj::Downcast(v) => air::Proj::Downcast(v),
                };
                b.project_marked(parent, proj, row.of_drop_type)
            }
            _ => b.local(row.local.0),
        };
        if let Some(slot) = flow_place.get_mut(i as usize) {
            *slot = p.0;
        }
    }

    // Blocks: every normal block in id order, so the body's entry is the flow's.
    let mut flow_block = filled(body.blocks() as usize, alloc);
    let mut body_block = Vec::new_in(alloc);
    let mut left_out = Vec::new_in(alloc);
    let mut cleanup = Vec::with_capacity_in(body.blocks() as usize, alloc);
    for x in 0..body.blocks() {
        let kind = body.block(bd::Block(x)).kind;
        cleanup.push(kind == BlockKind::Cleanup);
        match kind {
            BlockKind::Normal => {
                if let Some(slot) = flow_block.get_mut(x as usize) {
                    *slot = b.block().0;
                }
                body_block.push(x);
            }
            BlockKind::Cleanup => left_out.push(bd::Block(x)),
        }
    }

    // Loans: the flow numbers them as the borrows are pushed, which is row order.
    let mut flow_loan = filled(body.loans() as usize, alloc);
    let mut body_loan = Vec::new_in(alloc);
    for s in 0..body.stmts() {
        if cleanup.get(body.block_of(bd::Stmt(s)).index()).copied().unwrap_or(false) {
            continue;
        }
        if let StmtKind::Assign { value: Value::Borrow { loan, .. }, .. } =
            body.stmt(bd::Stmt(s)).kind
        {
            match flow_loan.get_mut(loan.index()) {
                Some(slot) if *slot == NONE => {
                    *slot = body_loan.len() as u32;
                    body_loan.push(loan.0);
                }
                _ => return Err(ProjectError::LoanRow { stmt: bd::Stmt(s), loan }),
            }
        }
    }

    let mut subs = Vec::new_in(alloc);
    subs.extend(body.subsets());
    let mut e = Emit {
        body,
        b,
        cleanup,
        flow_place,
        flow_block,
        flow_loan,
        flow_stmt: filled(body.stmts() as usize, alloc),
        body_stmt: Vec::new_in(alloc),
        ops: Vec::new_in(alloc),
        targets: Vec::new_in(alloc),
        subs,
        sub_at: 0,
        scratch: None,
        drops: Vec::new_in(alloc),
    };
    let n = body.stmts();
    let mut s = 0;
    while s < n {
        let row = bd::Stmt(s);
        e.skip_subsets(row)?;
        let blk = body.block_of(row);
        if e.cleanup.get(blk.index()).copied().unwrap_or(false) {
            s += 1;
            continue;
        }
        if body.block(blk).stmts.start == s
            && let Some(&fb) = e.flow_block.get(blk.index())
        {
            e.b.start(air::Block(fb));
        }
        s += e.row(row)?;
    }
    e.skip_subsets(bd::Stmt(n))?;

    let flow = e.b.finish().map_err(ProjectError::Flow)?;
    let mut body_place = filled(flow.places.len(), alloc);
    for (i, &p) in e.flow_place.iter().enumerate() {
        if let Some(slot) = body_place.get_mut(p as usize)
            && *slot == NONE
        {
            *slot = i as u32;
        }
    }
    Ok(Projected {
        flow,
        flow_stmt: e.flow_stmt,
        body_stmt: e.body_stmt,
        flow_block: e.flow_block,
        body_block,
        flow_place: e.flow_place,
        body_place,
        flow_loan: e.flow_loan,
        body_loan,
        locals,
        scratch: e.scratch,
        left_out,
        drops: e.drops,
    })
}

/// The projection's state: the builder and the maps as they fill.
struct Emit<'v, A: Allocator + Copy> {
    body: Verified<'v>,
    b: BorrowAirBuilder<A>,
    /// Per body block: whether it is a cleanup block (left out).
    cleanup: Vec<bool, A>,
    flow_place: Vec<u32, A>,
    flow_block: Vec<u32, A>,
    flow_loan: Vec<u32, A>,
    flow_stmt: Vec<u32, A>,
    body_stmt: Vec<u32, A>,
    /// Scratch for one row's operands and one switch's targets.
    ops: Vec<air::Operand, A>,
    targets: Vec<air::Block, A>,
    subs: Vec<bd::Subset, A>,
    sub_at: usize,
    scratch: Option<air::Local>,
    drops: Vec<(bd::Stmt, air::Stmt, air::Place), A>,
}

impl<A: Allocator + Copy> Emit<'_, A> {
    fn place(&self, p: bd::Place) -> air::Place {
        air::Place(self.flow_place.get(p.index()).copied().unwrap_or(NONE))
    }

    fn op(&self, o: Operand) -> air::Operand {
        match o {
            Operand::Copy(p) => air::Operand::Copy(self.place(p)),
            Operand::Move(p) => air::Operand::Move(self.place(p)),
            Operand::Const(_) => air::Operand::Const,
        }
    }

    fn block(&self, row: bd::Stmt, t: bd::Block) -> Result<air::Block, ProjectError> {
        match at(&self.flow_block, t.index()) {
            Some(x) => Ok(air::Block(x)),
            None => Err(ProjectError::EdgeIntoCleanup { stmt: row, block: t }),
        }
    }

    /// The scratch local's place, made at its first use.
    fn scratch(&mut self) -> air::Place {
        let l = match self.scratch {
            Some(l) => l,
            None => {
                let l = self.b.add_local();
                self.scratch = Some(l);
                l
            }
        };
        self.b.local(l.0)
    }

    /// Records that the next flow statement is row `row`'s own: the one its findings name.
    fn primary(&mut self, row: bd::Stmt) -> air::Stmt {
        let s = self.body_stmt.len() as u32;
        if let Some(slot) = self.flow_stmt.get_mut(row.index()) {
            *slot = s;
        }
        self.body_stmt.push(row.0);
        air::Stmt(s)
    }

    /// Records that the next flow statement was made for row `row`, beside its own.
    fn extra(&mut self, row: bd::Stmt) {
        self.body_stmt.push(row.0);
    }

    /// Passes the subsets before `row`: each must be at a row of a left-out block (the rows
    /// projected took theirs).
    fn skip_subsets(&mut self, row: bd::Stmt) -> Result<(), ProjectError> {
        while let Some(&sub) = self.subs.get(self.sub_at) {
            if sub.at >= row {
                break;
            }
            if !self.cleanup.get(self.body.block_of(sub.at).index()).copied().unwrap_or(false) {
                return Err(ProjectError::SubsetOrder { at: sub.at });
            }
            self.sub_at += 1;
        }
        Ok(())
    }

    /// Row `row`'s subsets, at the Mid of the flow statement pushed last (its own).
    fn subsets_at(&mut self, row: bd::Stmt) {
        while let Some(&sub) = self.subs.get(self.sub_at) {
            if sub.at != row {
                break;
            }
            self.b.subset(air::Origin(sub.from.0), air::Origin(sub.into.0));
            self.sub_at += 1;
        }
    }

    /// Projects row `row` (and the switch after a discriminant read); returns the rows taken.
    fn row(&mut self, row: bd::Stmt) -> Result<u32, ProjectError> {
        let body = self.body;
        let r = body.stmt(row);
        let sp = span(r.span);
        match r.kind {
            StmtKind::Assign { dest, value } => return self.assign(row, dest, value, sp),
            StmtKind::StorageLive(l) => {
                self.primary(row);
                self.b.stmt(air::StmtKind::StorageLive(air::Local(l.0)), sp);
            }
            StmtKind::StorageDead(l) => {
                self.primary(row);
                self.b.stmt(air::StmtKind::StorageDead(air::Local(l.0)), sp);
            }
            StmtKind::Activate(loan) => {
                let Some(x) = at(&self.flow_loan, loan.index()) else {
                    return Err(ProjectError::LoanLeftOut { stmt: row, loan });
                };
                self.primary(row);
                self.b.stmt(air::StmtKind::Activate(air::Loan(x)), sp);
            }
            StmtKind::FakeRead(p) => {
                let q = self.place(p);
                let k = self.scratch();
                self.primary(row);
                self.b.assign(k, air::Operand::Copy(q), sp);
            }
            // The place's value ends: a move out of the whole place, into the scratch local.
            StmtKind::Deinit(p) => {
                let q = self.place(p);
                let k = self.scratch();
                self.primary(row);
                self.b.assign(k, air::Operand::Move(q), sp);
            }
            // The tag is written: a write to the place, of a value the flow does not hold.
            StmtKind::SetDiscriminant { place, .. } => {
                let q = self.place(place);
                self.primary(row);
                self.b.assign(q, air::Operand::Const, sp);
            }
            StmtKind::Defer(_) => {
                let k = self.scratch();
                self.primary(row);
                self.b.assign(k, air::Operand::Const, sp);
            }
            StmtKind::Assume(cond) => {
                let op = self.op(cond);
                let k = self.scratch();
                self.primary(row);
                self.b.assign(k, op, sp);
            }
            StmtKind::Goto(t) => {
                let t = self.block(row, t)?;
                self.primary(row);
                self.b.goto(t, sp);
            }
            StmtKind::Switch { on, cases, otherwise } => {
                let on = match on {
                    Operand::Copy(p) | Operand::Move(p) => self.place(p),
                    Operand::Const(_) => {
                        let k = self.scratch();
                        self.extra(row);
                        self.b.assign(k, air::Operand::Const, sp);
                        k
                    }
                };
                self.switch(row, on, cases, otherwise, sp)?;
            }
            StmtKind::Call { callee, args, dest, target, .. } => {
                self.ops.clear();
                if let Callee::Value(o) = body.callee(callee) {
                    let o = self.op(o);
                    self.ops.push(o);
                }
                for o in body.ops(args) {
                    let o = self.op(o);
                    self.ops.push(o);
                }
                match (dest, target) {
                    (Some(d), Some(t)) => {
                        let (d, t) = (self.place(d), self.block(row, t)?);
                        self.primary(row);
                        self.b.call(&self.ops, d, sp);
                        self.subsets_at(row);
                        self.extra(row);
                        self.b.goto(t, sp);
                    }
                    // A diverging call (verify: no destination and no target) writes nothing a
                    // later row reads, and nothing follows it.
                    _ => {
                        let k = self.scratch();
                        self.primary(row);
                        self.b.call(&self.ops, k, sp);
                        self.subsets_at(row);
                        self.extra(row);
                        self.b.stmt(air::StmtKind::Unreachable, sp);
                    }
                }
                return Ok(1);
            }
            StmtKind::Drop { place, target, .. } => {
                let (p, t) = (self.place(place), self.block(row, target)?);
                let s = self.primary(row);
                self.b.stmt(air::StmtKind::Drop(p), sp);
                self.drops.push((row, s, p));
                self.subsets_at(row);
                self.extra(row);
                self.b.goto(t, sp);
                return Ok(1);
            }
            StmtKind::Assert { cond, target, .. } => {
                let t = self.block(row, target)?;
                self.primary(row);
                match cond {
                    Operand::Copy(p) | Operand::Move(p) => {
                        let p = self.place(p);
                        self.b.switch(p, &[t], sp);
                    }
                    Operand::Const(_) => {
                        self.b.goto(t, sp);
                    }
                }
            }
            StmtKind::Suspend { resume, cancel } => {
                let (resume, cancel) = (self.block(row, resume)?, self.block(row, cancel)?);
                self.primary(row);
                self.b.stmt(air::StmtKind::Suspend { resume, cancel }, sp);
            }
            StmtKind::Do { operand, dest, resume, cancel } => {
                let op = self.op(operand);
                let d = self.place(dest);
                let (resume, cancel) = (self.block(row, resume)?, self.block(row, cancel)?);
                let k = self.scratch();
                self.primary(row);
                self.b.assign(k, op, sp);
                self.subsets_at(row);
                // Consume the yielded operand on both edges. Only resuming writes the answer.
                let answer = self.b.block();
                self.extra(row);
                self.b.stmt(air::StmtKind::Suspend { resume: answer, cancel }, sp);
                self.b.start(answer);
                self.extra(row);
                self.b.assign(d, air::Operand::Const, sp);
                self.extra(row);
                self.b.goto(resume, sp);
                return Ok(1);
            }
            StmtKind::Return => {
                self.primary(row);
                self.b.ret(sp);
            }
            StmtKind::Cancelled => {
                // Cancel paths return no output value; write a dummy constant to `_0` so
                // the move check does not report `_0` uninitialized at `return`.
                self.primary(row);
                self.b.assign(air::Place(0), air::Operand::Const, sp);
                self.extra(row);
                self.b.ret(sp);
            }
            StmtKind::TailCall { callee, args } => {
                self.ops.clear();
                if let Callee::Value(o) = body.callee(callee) {
                    let o = self.op(o);
                    self.ops.push(o);
                }
                for o in body.ops(args) {
                    let o = self.op(o);
                    self.ops.push(o);
                }
                let d = self.place(body.local_place(bd::Local(0)));
                self.primary(row);
                self.b.call(&self.ops, d, sp);
                self.subsets_at(row);
                self.extra(row);
                self.b.ret(sp);
                return Ok(1);
            }
            // No successor and nothing read: the process aborts, or (verify keeps `resume` in
            // cleanup blocks, left out) unwinding goes on.
            StmtKind::Unreachable | StmtKind::Terminate | StmtKind::Resume => {
                self.primary(row);
                self.b.stmt(air::StmtKind::Unreachable, sp);
            }
            StmtKind::InlineAsm { .. } => return Err(ProjectError::InlineAsm { stmt: row }),
        }
        self.subsets_at(row);
        Ok(1)
    }

    /// The switch of row `row` on flow place `on`: its cases' blocks in value order, then
    /// `otherwise`. The caller has recorded any row made before it.
    fn switch(
        &mut self,
        row: bd::Stmt,
        on: air::Place,
        cases: bd::Ops,
        otherwise: bd::Block,
        sp: air::Span,
    ) -> Result<(), ProjectError> {
        self.targets.clear();
        for (_, t) in self.body.cases(cases) {
            let t = self.block(row, t)?;
            self.targets.push(t);
        }
        let o = self.block(row, otherwise)?;
        self.targets.push(o);
        self.primary(row);
        self.b.switch(on, &self.targets, sp);
        Ok(())
    }

    fn assign(
        &mut self,
        row: bd::Stmt,
        dest: bd::Place,
        value: Value,
        sp: air::Span,
    ) -> Result<u32, ProjectError> {
        let body = self.body;
        let d = self.place(dest);
        self.ops.clear();
        match value {
            Value::Use(o) => {
                let o = self.op(o);
                self.primary(row);
                self.b.assign(d, o, sp);
            }
            Value::Borrow { kind, place, loan } => {
                let lr = body.loan(loan);
                if lr.place != place || lr.kind != kind || lr.at != row {
                    return Err(ProjectError::LoanRow { stmt: row, loan });
                }
                let p = self.place(place);
                self.primary(row);
                let got = self.b.borrow(d, borrow_kind(kind), p, air::Origin(lr.origin.0), sp);
                if Some(got.0) != at(&self.flow_loan, loan.index()) {
                    return Err(ProjectError::LoanRow { stmt: row, loan });
                }
            }
            Value::RawAddr { place, .. } | Value::Len(place) => {
                let p = self.place(place);
                self.ops.push(air::Operand::Copy(p));
                self.primary(row);
                self.b.aggregate(d, &self.ops, sp);
            }
            Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                let (l, r) = (self.op(lhs), self.op(rhs));
                self.ops.push(l);
                self.ops.push(r);
                self.primary(row);
                self.b.aggregate(d, &self.ops, sp);
            }
            Value::Unary { operand, .. }
            | Value::Cast { operand, .. }
            | Value::Repeat { operand, .. } => {
                let o = self.op(operand);
                self.ops.push(o);
                self.primary(row);
                self.b.aggregate(d, &self.ops, sp);
            }
            Value::Aggregate { operands, .. } => {
                for o in body.ops(operands) {
                    let o = self.op(o);
                    self.ops.push(o);
                }
                self.primary(row);
                // An empty aggregate initializes its destination without accessing a place.
                if self.ops.is_empty() {
                    self.b.assign(d, air::Operand::Const, sp);
                } else {
                    self.b.aggregate(d, &self.ops, sp);
                }
            }
            Value::SizeOf(_)
            | Value::AlignOf(_)
            | Value::ThreadLocalAddr(_)
            | Value::OffsetOf { .. } => {
                self.primary(row);
                self.b.assign(d, air::Operand::Const, sp);
            }
            Value::FormatArgs { args, .. } => {
                for o in body.ops(args) {
                    let o = self.op(o);
                    self.ops.push(o);
                }
                self.primary(row);
                if self.ops.is_empty() {
                    self.b.assign(d, air::Operand::Const, sp);
                } else {
                    self.b.aggregate(d, &self.ops, sp);
                }
            }
            Value::Discriminant(p) => {
                // Both rows become a single switch with a shallow read of the matched place.
                // A lone `d = discr p` (e.g. an enum-to-integer cast) reads `p` as a shared copy
                // and writes `d`, as `Value::Len(p)` does.
                let next = bd::Stmt(row.0 + 1);
                if let StmtKind::Switch {
                    on: Operand::Copy(x) | Operand::Move(x),
                    cases,
                    otherwise,
                } = body.stmt(next).kind
                    && x == dest
                {
                    let on = self.place(p);
                    self.switch(row, on, cases, otherwise, sp)?;
                    self.subsets_at(row);
                    if let Some(&mapped) = self.flow_stmt.get(row.index())
                        && let Some(slot) = self.flow_stmt.get_mut(next.index())
                    {
                        *slot = mapped;
                    }
                    self.subsets_at(next);
                    return Ok(2);
                }
                let on = self.place(p);
                self.ops.push(air::Operand::Copy(on));
                self.primary(row);
                self.b.aggregate(d, &self.ops, sp);
            }
        }
        self.subsets_at(row);
        Ok(1)
    }
}

#[cfg(test)]
mod tests {
    //! Bodies written in blaze-body's text form, projected: the flow each becomes, and what the
    //! move and borrow checks find in it, reported at body rows. These need no lowering (P2).

    use blaze_body::{Body, verify};
    use blaze_flow::{BorrowFinding, DropKind, MoveFindingKind};
    use blaze_own::{Alloc, String};

    use super::{ProjectError, Projected, air, bd, project};

    /// The test's root allocator capability (D102).
    fn heap() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn parse(text: &str) -> Body<Alloc<'static>> {
        bd::parse(text, heap()).unwrap_or_else(|e| panic!("{e:?} in:\n{text}"))
    }

    fn projected(body: &Body<Alloc<'static>>) -> Projected<Alloc<'static>> {
        let v = verify(body).unwrap_or_else(|e| panic!("verify refused {e:?}"));
        project(v, heap()).unwrap_or_else(|e| panic!("project refused: {e}"))
    }

    fn flow_text(p: &Projected<Alloc<'static>>) -> String<Alloc<'static>> {
        let mut out = String::new_in(heap());
        p.flow.print(&mut out).expect("a String takes every write");
        out
    }

    /// Straight-line code with a constant, a borrow, its origin and a subset to a placeholder (so
    /// it does NOT check clean: [`CLEAN`] says why).
    const STRAIGHT: &str = "\
local _0: t0 return
local _1: t0 arg 0
local _2: t0 temp e3 value mut
local _3: t1 temp e4 borrow
const c0 = scalar 0x2: t0
origin 'o0 placeholder
origin 'o1 placeholder
origin 'o2
known 'o0: 'o1
mentions _3 'o2
bb0:
  live _2 @0..5
  _2 = add(copy _1, const c0) @0..5
  _3 = borrow shared _2 L0 'o2 @6..8 ; 'o2: 'o0
  _0 = move _2
  dead _2
  return
";

    /// Prints the flow `STRAIGHT` becomes: the addition an aggregate of its operands, the constant
    /// without its value, the borrow with its loan, origin and subset.
    #[test]
    fn straight_line_projects_row_for_row() {
        let p = projected(&parse(STRAIGHT));
        let want = "\
bb0:
  s0 live _2
  s1 _2 = (copy _1, const)
  s2 _3 = &_2 [L0 in 'o2]; 'o2: 'o0
  s3 _0 = move _2
  s4 dead _2
  s5 return
";
        assert_eq!(flow_text(&p), want);
        assert_eq!(p.flow.placeholder.as_slice(), &[true, true, false]);
        assert_eq!(p.flow.known.as_slice(), &[(air::Origin(0), air::Origin(1))]);
        for s in 0..6 {
            assert_eq!(p.flow_stmt(bd::Stmt(s)), Some(air::Stmt(s)));
            assert_eq!(p.body_stmt(air::Stmt(s)), Some(bd::Stmt(s)));
        }
        assert_eq!(p.flow_loan(bd::Loan(0)), Some(air::Loan(0)));
    }

    /// `STRAIGHT` without the subset `'o2: 'o0`. With it the body is NOT clean: `'o0` is a
    /// placeholder (a universal region, live at every point and past the body), so the loan `L0`
    /// of `_2` is live from its borrow on, and `_0 = move _2` and `dead _2` invalidate it (E0505
    /// and E0597 under RFC 2094's rules; the checker found exactly those two, run of 2026-11-17).
    /// Without the subset `'o2` is live only where `_3` is, and `_3` is never used.
    const CLEAN: &str = "\
local _0: t0 return
local _1: t0 arg 0
local _2: t0 temp e3 value mut
local _3: t1 temp e4 borrow
const c0 = scalar 0x2: t0
origin 'o0 placeholder
origin 'o1 placeholder
origin 'o2
known 'o0: 'o1
mentions _3 'o2
bb0:
  live _2 @0..5
  _2 = add(copy _1, const c0) @0..5
  _3 = borrow shared _2 L0 'o2 @6..8
  _0 = move _2
  dead _2
  return
";

    /// Prints nothing: a body with no error has no move or borrow finding, and the record carries
    /// the proof.
    #[test]
    fn clean_body_has_no_findings() {
        let p = projected(&parse(CLEAN));
        let r = blaze_flow::check(&p.flow, heap()).expect("within bounds");
        assert!(r.moves.is_empty(), "{:?}", r.moves);
        assert!(r.borrows.is_empty(), "{:?}", r.borrows);
        assert!(r.proof.is_some());
    }

    /// Prints `UseOfMoved at s1`: the second move of `_1`, found in the flow and named at its body
    /// row. A projection that dropped the first move (or mapped rows wrongly) finds nothing or
    /// names another row. `_0` is written before `return` (a `return` reads `_0`: a body that
    /// never writes it is a use of an uninitialized place, a second finding, as rustc's MIR
    /// borrowck would report).
    #[test]
    fn use_after_move_is_found_at_its_body_row() {
        let p = projected(&parse(
            "\
local _0: t0 return
local _1: t1 arg 0
local _2: t1 temp e0 value
local _3: t1 temp e1 value
const c0 = scalar 0x2: t0
bb0:
  _2 = move _1
  _3 = move _1
  _0 = const c0
  return
",
        ));
        let r = blaze_flow::check(&p.flow, heap()).expect("within bounds");
        let [f] = r.moves.as_slice() else { panic!("one finding wanted: {:?}", r.moves) };
        assert_eq!(f.kind, MoveFindingKind::UseOfMoved);
        assert_eq!(p.body_stmt(f.at.stmt()), Some(bd::Stmt(1)));
        assert_eq!(p.body_local(p.flow.place(f.place).local), Some(bd::Local(1)));
    }

    /// Prints `Invalidated L0 at s1`: a second `&mut _1` while the first is used after it.
    #[test]
    fn conflicting_borrow_is_found_at_its_body_row() {
        let p = projected(&parse(
            "\
local _0: t0 return
local _1: t0 arg 0
local _2: t1 temp e0 borrow
local _3: t1 temp e1 borrow
origin 'o0
origin 'o1
mentions _2 'o0
mentions _3 'o1
bb0:
  _2 = borrow mut _1 L0 'o0
  _3 = borrow mut _1 L1 'o1
  _0 = copy _2.*
  return
",
        ));
        let r = blaze_flow::check(&p.flow, heap()).expect("within bounds");
        let found = r.borrows.iter().any(|f| match *f {
            BorrowFinding::Invalidated { at, loan, .. } => {
                p.body_loan(loan) == Some(bd::Loan(0))
                    && p.body_stmt(at.stmt()) == Some(bd::Stmt(1))
            }
            BorrowFinding::UnprovenOutlives { .. } => false,
        });
        assert!(found, "L0 invalidated at s1 wanted: {:?}", r.borrows);
    }

    /// A call whose unwind runs a cleanup path (blaze-body's own `UNWIND`).
    const UNWIND: &str = "\
local _0: t0 return
local _1: t1 arg 0
local _2: t2 temp e4 value
bb0:
  live _2
  _2 = copy _1.0:t2
  call fn k7<0,0>(move _2) -> _0 then bb1 unwind bb2 @3..9
bb1:
  dead _2
  drop _1 then bb3 unwind continue
bb2 cleanup:
  drop _1 then bb4 unwind terminate
bb3:
  return
bb4 cleanup:
  resume
";

    /// The call and drop each emit a statement and a `goto`. Both cleanup blocks are left out,
    /// and the drop of `_1` is `Static`.
    #[test]
    fn cleanup_blocks_are_left_out_and_drops_read_back() {
        let p = projected(&parse(UNWIND));
        let want = "\
bb0:
  s0 live _2
  s1 _2 = copy _1.0
  s2 _0 = call(move _2)
  s3 goto bb1
bb1:
  s4 dead _2
  s5 drop _1
  s6 goto bb2
bb2:
  s7 return
";
        assert_eq!(flow_text(&p), want);
        assert_eq!(p.left_out(), &[bd::Block(2), bd::Block(4)]);
        assert_eq!(p.flow_block(bd::Block(3)), Some(air::Block(2)));
        assert_eq!(p.flow_block(bd::Block(2)), None);
        assert_eq!(p.flow_stmt(bd::Stmt(5)), None);
        assert_eq!(p.body_stmt(air::Stmt(3)), Some(bd::Stmt(2)));
        assert_eq!(p.body_stmt(air::Stmt(6)), Some(bd::Stmt(4)));
        let kinds = p.drop_kinds(heap()).expect("within bounds");
        assert_eq!(kinds.as_slice(), &[(bd::Stmt(4), DropKind::Static)]);
    }

    /// A discriminant read and the switch that reads it project to one switch on the matched place.
    #[test]
    fn discriminant_and_switch_are_one_flow_row() {
        let p = projected(&parse(
            "\
local _0: t0 return
local _1: t1 arg 0
local _2: t0 temp e0 value
bb0:
  _2 = discr _1
  switch copy _2 [0 -> bb1] else bb2
bb1:
  return
bb2:
  return
",
        ));
        let want = "\
bb0:
  s0 switch _1 -> bb1 bb2
bb1:
  s1 return
bb2:
  s2 return
";
        assert_eq!(flow_text(&p), want);
        assert_eq!(p.flow_stmt(bd::Stmt(0)), Some(air::Stmt(0)));
        assert_eq!(p.flow_stmt(bd::Stmt(1)), Some(air::Stmt(0)));
        assert_eq!(p.body_stmt(air::Stmt(0)), Some(bd::Stmt(0)));
    }

    fn refused(text: &str) -> ProjectError {
        let body = parse(text);
        let v = verify(&body).unwrap_or_else(|e| panic!("verify refused {e:?}"));
        match project(v, heap()) {
            Ok(p) => panic!("projected:\n{}", flow_text(&p)),
            Err(e) => e,
        }
    }

    /// Inline assembly reports the body row it cannot project.
    #[test]
    fn asm_is_refused_by_name() {
        let e = refused("local _0: t0 return\nbb0:\n  asm 0() unwind continue\n");
        assert_eq!(e, ProjectError::InlineAsm { stmt: bd::Stmt(0) });
    }

    /// Constant index and subslice reads retain their distinct projections for the checker.
    #[test]
    fn const_index_and_subslice_project_cleanly() {
        let text = "\
local _0: t0 return
local _1: t1 arg 0
local _2: t1 temp e0 value
local _3: t2 temp e1 value
bb0:
  _2 = copy _1[0..1]
  _3 = copy _1[0 of 2]
  _0 = move _2
  return
";
        let a = blaze_own::testing::heap().alloc();
        let body = bd::parse(text, a).unwrap_or_else(|e| panic!("{e:?}"));
        let p = project(bd::verify(&body).unwrap(), a)
            .unwrap_or_else(|e| panic!("project refused: {e}"));
        let r = blaze_flow::check(&p.flow, a).expect("within bounds");
        assert!(r.moves.is_empty(), "{:?}", r.moves);
        assert!(r.borrows.is_empty(), "{:?}", r.borrows);
        let places = || (0..p.flow.places.len()).map(|i| p.flow.place(air::Place(i as u32)).proj);
        let has_subslice = places().any(|proj| matches!(proj, Some(air::Proj::Subslice { .. })));
        let has_const_idx =
            places().any(|proj| matches!(proj, Some(air::Proj::ConstantIndex { .. })));
        assert!(
            has_subslice && has_const_idx,
            "expected Subslice and ConstantIndex in flow:\n{}",
            flow_text(&p)
        );
    }

    /// A lone discriminant read (such as an enum-to-integer cast `_0 = discr _1; return`) projects
    /// as a shared read of `_1` writing `_0`, passing borrowck and catching use-after-move.
    #[test]
    fn lone_discriminant_projects_as_shared_read() {
        let a = blaze_own::testing::heap().alloc();
        let body = bd::parse(
            "\
local _0: t0 return
local _1: t1 arg 0
bb0:
  _0 = discr _1
  return
",
            a,
        )
        .unwrap();
        let p = project(bd::verify(&body).unwrap(), a)
            .unwrap_or_else(|e| panic!("project refused: {e}"));
        let want = "\
bb0:
  s0 _0 = (copy _1)
  s1 return
";
        assert_eq!(flow_text(&p), want);
        let r = blaze_flow::check(&p.flow, a).expect("within bounds");
        assert!(r.moves.is_empty(), "{:?}", r.moves);
        assert!(r.borrows.is_empty(), "{:?}", r.borrows);
    }

    /// Prints `UseOfMoved at s1`: `deinit _1` is a move out of `_1` into the scratch local `_2`, so
    /// the read after it uses a moved value.
    #[test]
    fn deinit_moves_the_place_out() {
        let p = projected(&parse(
            "\
local _0: t0 return
local _1: t0 arg 0
bb0:
  deinit _1
  _0 = move _1
  return
",
        ));
        let want = "\
bb0:
  s0 _2 = move _1
  s1 _0 = move _1
  s2 return
";
        assert_eq!(flow_text(&p), want);
        let r = blaze_flow::check(&p.flow, heap()).expect("within bounds");
        let [f] = r.moves.as_slice() else { panic!("one finding wanted: {:?}", r.moves) };
        assert_eq!(f.kind, MoveFindingKind::UseOfMoved);
        assert_eq!(p.body_stmt(f.at.stmt()), Some(bd::Stmt(1)));
    }

    /// Prints no finding: `setdiscr _1 variant 1` is a write to `_1`, so the move after it reads an
    /// initialized place.
    #[test]
    fn set_discriminant_writes_the_place() {
        let p = projected(&parse(
            "\
local _0: t0 return
local _1: t0 temp e0 value mut
bb0:
  setdiscr _1 variant 1
  _0 = move _1
  return
",
        ));
        let want = "\
bb0:
  s0 _1 = const
  s1 _0 = move _1
  s2 return
";
        assert_eq!(flow_text(&p), want);
        let r = blaze_flow::check(&p.flow, heap()).expect("within bounds");
        assert!(r.moves.is_empty(), "{:?}", r.moves);
    }

    #[test]
    fn fake_read_preserves_a_partial_move_at_drop() {
        let p = projected(&parse(
            "\
local _0: t0 return
local _1: t1 arg 0
local _2: t2 temp e0 value
bb0:
  _2 = move _1.0:t2
  fakeread _1
  drop _1 then bb1 unwind continue
bb1:
  cancelled
",
        ));
        let kinds = p.drop_kinds(heap()).expect("within bounds");
        assert_eq!(kinds.as_slice(), &[(bd::Stmt(2), DropKind::Open)]);
    }

    #[test]
    fn effect_answer_is_initialized_only_on_resume() {
        let p = projected(&parse(
            "\
local _0: t0 return
local _1: t1 arg 0
local _2: t2 temp e0 value
bb0:
  do move _1 -> _2 resume bb1 cancel bb2
bb1:
  drop _2 then bb3 unwind continue
bb2:
  drop _2 then bb3 unwind continue
bb3:
  cancelled
",
        ));
        let kinds = p.drop_kinds(heap()).expect("within bounds");
        assert_eq!(
            kinds.as_slice(),
            &[(bd::Stmt(1), DropKind::Static), (bd::Stmt(2), DropKind::Nothing)]
        );
    }
}
