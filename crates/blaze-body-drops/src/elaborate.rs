//! [`elaborate`]: one pass, body to body. The output is the input row for row (every local,
//! place, constant, callee, origin, block and loan keeps its id; every statement is copied in
//! order), with only these changes:
//!
//! 1. A `Drop P` whose type needs no drop, or whose place is [`DropState::Uninit`], becomes
//!    `goto` its target.
//! 2. A `Drop P` that is [`DropState::Init`] stays.
//! 3. A `Drop P` that is [`DropState::Maybe`] becomes `switch copy F [0 -> target] else D`, and
//!    `D` clears `F` and drops `P` with the row's target and unwind: on the normal path and on
//!    the cleanup path alike. `F` is `P`'s drop flag: one new `bool` local per place that needs
//!    one, not one per drop.
//! 4. A `Drop P` that is [`DropState::Partial`] becomes the drops of its parts, in field order
//!    (declaration order, a nested part where its field is), each a link of a chain to the row's
//!    target, each guarded by its own flag when it is `Maybe`. In a normal block that may unwind,
//!    part k's unwind edge enters a cleanup block that drops parts k+1.. (each `unwind terminate`)
//!    and then goes where the row's unwind went (its cleanup block, or a new `resume`): the
//!    ladder blaze-build's walk/unwind_ladder.rs builds, in its order. The last part unwinds
//!    where the row did: it owes nothing more.
//! 5. A flag is written where the move dataflow's bit changes (moves.rs `transfer`), so at every
//!    row it equals "initialized on the path taken": false at the entry (true for a place in an
//!    argument); after an assignment, true for each flagged place the destination covers, after
//!    first clearing each one a `move` operand covers; on a call's return edge (a new block
//!    between the call and its target), true for each one the destination covers; before a
//!    terminator, false for each one a `move` operand covers; after `live`/`dead` of a local,
//!    false for each of its places; at any `Drop P`, false for each one `P` covers (a flag that
//!    the drop tests is cleared in its guarded block, after the test).
//!
//! A row this adds carries the span of the row it came from. Nothing is added for a body
//! without a `Maybe` part: no flag, no constant. The pass runs once a body (D119), at generic
//! arguments: a `NeedsDrop::Generic` drop stays for the builder.
#![blaze::sans_io]

use blaze_own::Vec;
use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_body::body::{ExprId, ItemKey, Mutbl, NONE, PNode, PTy, PTys, Role};
use blaze_body::{
    AsmOpInput, AsmPiece, AsmPieceInput, BadRow, BinOp, Block, BlockKind, Body, BodyBuilder,
    BorrowKind, BuildError, Callee, CalleeId, Const, ConstDecl, ConstKind, Loan, Local, LocalDecl,
    LocalKind, Operand, Ops, Origin, Place, Proj, Span, Stmt, StmtKind, Subset, Table, Unwind,
    Value, Verified,
};

use crate::facts::{
    DropFacts, DropState, DropWithCallee, DropWithContextPass, DropWithCtxTy, DropWithPlan, Field,
    NeedsDrop, Part, PartState, StructuralDropNode, StructuralDropTree, StructuralProj,
};

/// Why a body could not be elaborated, naming the row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ElabError {
    /// A row of the input came out of the copy at another id: the input's tables are not in the
    /// order a builder writes them (a string constant's bytes before an earlier one's, say).
    Copy { table: Table, row: u32 },
    /// The builder refused the output: a bug in this pass, named by blaze-body's first error.
    Build(BuildError),
    /// A drop of a place whose type the body does not record (a projection other than a field:
    /// `Deref`, `DerefBox`, `Index`, `Downcast`, a slice pattern's index or rest).
    PlaceType { stmt: Stmt, place: Place },
    /// A partial drop's part with no field, or one part inside another.
    BadPart { stmt: Stmt },
    /// The entry block is the target of an edge, so the flags' entry values would be written
    /// again on that edge.
    EntryReentered { stmt: Stmt },
    /// A place row the pass made could not be read back.
    Row(BadRow),
    /// A live `#[blaze::linear]` `DropWith<C>` place has 0 matching live context bindings in scope.
    DropWithMissingContext { stmt: Stmt, place: Place, required_ty: PTy },
    /// A live `#[blaze::linear]` `DropWith<C>` place matches 2+ live context bindings in scope.
    DropWithAmbiguousContext { stmt: Stmt, place: Place, first: Local, second: Local },
}

/// A planted bug, for the tests' control: the checker must catch the elaboration it makes.
#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// No flag is cleared where its place is moved out of.
    KeepFlagAtMove,
    /// Skips emitting `DropWith` teardown calls inside unwind cleanup blocks.
    SkipDropWithUnwind,
}

/// Elaborates every `Drop` row of `body` from `facts`, writing the output in `alloc`. The output
/// is meant for [`blaze_body::verify`], which the caller runs for its proof.
pub fn elaborate<F: DropFacts, A: Allocator + Copy>(
    body: Verified<'_>,
    facts: &F,
    alloc: A,
) -> Result<Body<A>, ElabError> {
    elaborate_planted(body, facts, alloc, Plant::None)
}

#[doc(hidden)]
pub fn elaborate_planted<F: DropFacts, A: Allocator + Copy>(
    body: Verified<'_>,
    facts: &F,
    alloc: A,
    plant: Plant,
) -> Result<Body<A>, ElabError> {
    let b = match facts.type_table() {
        Some(tys) => BodyBuilder::new_with_types_and_overlay_in(tys, &body.body(), alloc),
        None => BodyBuilder::new_in(alloc),
    };
    let mut e = Elab {
        v: body,
        facts,
        plant,
        alloc,
        b,
        flags: Vec::new_in(alloc),
        chains: Vec::new_in(alloc),
        plans: Vec::with_capacity_in(body.stmts() as usize, alloc),
        steps: Vec::new_in(alloc),
        arms: Vec::new_in(alloc),
        drop_withs: Vec::new_in(alloc),
        drop_with_callees: Vec::new_in(alloc),
        ctx_ref_temps: Vec::new_in(alloc),
        ret_temps: Vec::new_in(alloc),
        struct_nodes: Vec::new_in(alloc),
        struct_seq: Vec::new_in(alloc),
        struct_arms: Vec::new_in(alloc),
        pending: Vec::new_in(alloc),
        deferred_drop_with: Vec::new_in(alloc),
        emitted_input_loans: 0,
        subsets: Vec::new_in(alloc),
        next_subset: 0,
        ops: Vec::new_in(alloc),
        cases: Vec::new_in(alloc),
        order: Vec::new_in(alloc),
        blocks: Vec::new_in(alloc),
        projs: Vec::new_in(alloc),
        out_targets: Vec::new_in(alloc),
        unreachable_stmt: Vec::new_in(alloc),
        cfg_uninit_drop: Vec::new_in(alloc),
        konst: None,
    };
    e.collect_out_targets();
    e.compute_cfg_dead_drops();
    e.copy_tables()?;
    e.plan()?;
    e.emit()?;
    e.b.finish().map_err(ElabError::Build)
}

/// A place with a drop flag.
#[derive(Clone, Copy)]
struct Flag {
    place: Place,
    /// The place's local.
    of: Local,
    /// The flag local's own place.
    flag: Place,
    /// `place` and each prefix of it, a range of `Elab::chains`: "`D` covers this flag" is "`D`
    /// is in the chain".
    chain: Ops,
}

/// One drop of a partial drop's chain.
#[derive(Clone, Copy)]
struct Step {
    place: Place,
    flag: Option<u32>,
}

/// One variant's drop chain for a partially-moved enum.
#[derive(Clone, Copy)]
struct VariantArm {
    discr: u128,
    start: u32,
    end: u32,
}

/// How the context operand is synthesized for a `DropWith<C>` call.
#[derive(Clone, Copy)]
enum DropWithArg {
    Borrow {
        ctx_place: Place,
        borrow_mut: bool,
        ctx_ref_local: Local,
        ctx_ref_place: Place,
    },
    Copy {
        ctx_place: Place,
    },
}

/// Pre-planned contextual teardown (`DropWith<C>`) details for one `Drop` row.
#[derive(Clone, Copy)]
struct DropWithSpec {
    callee: CalleeId,
    arg: DropWithArg,
    ret_place: Place,
}

/// Compiled structural teardown node inside `Elab` (all places, specs, flags, and discr temps
/// already allocated during `plan`).
#[derive(Clone, Copy)]
enum CompiledNode {
    Elide,
    NormalDrop { place: Place, flag: Option<u32> },
    DropWith { place: Place, spec: u32, flag: Option<u32> },
    Seq { start: u32, end: u32 },
    Enum { place: Place, discr: Place, start: u32, end: u32 },
    ArrayLoop {
        idx_place: Place,
        len_const: Const,
        one_const: Const,
        elem_root: u32,
    },
}

/// What a statement row becomes.
#[derive(Clone, Copy)]
enum Plan {
    NotDrop,
    Remove,
    Keep,
    /// Guarded by this flag.
    Flag(u32),
    /// The steps `start..end`.
    Parts { start: u32, end: u32 },
    /// Switch on `discr = Discriminant(place)` across `arms[start..end]`.
    Enum { discr: Place, start: u32, end: u32 },
    /// Contextual `DropWith<C>` teardown (`drop_withs[spec]`), optionally guarded by `flag`.
    DropWith { spec: u32, flag: Option<u32> },
    /// Compiler-synthesized structural teardown (`struct_nodes[root]`), optionally guarded by `flag`.
    Structural { root: u32, flag: Option<u32> },
}

/// A block made by the pass, filled after the input block that made it.
#[derive(Clone, Copy)]
enum Pending {
    /// A drop step (a chain's link or a ladder's rung).
    Drop { block: Block, place: Place, flag: Option<u32>, target: Block, unwind: Unwind, kind: BlockKind, span: Span },
    /// A variant arm's drop chain (`steps[start..end]`).
    Chain { block: Block, start: u32, end: u32, target: Block, unwind: Unwind, kind: BlockKind, span: Span },
    /// The guarded side of a flag test: clear the flag, drop.
    Guarded { block: Block, flag: u32, place: Place, target: Block, unwind: Unwind, span: Span },
    /// A deferred unconditional `DropWith<C>` teardown block (emitted after input loans are copied).
    DropWith { block: Block, place: Place, spec: u32, target: Block, unwind: Unwind, kind: BlockKind, span: Span },
    /// The guarded side of a flag test for `DropWith<C>`: clear the flag, borrow context, call `drop_with`.
    GuardedDropWith {
        block: Block,
        flag: u32,
        place: Place,
        spec: u32,
        target: Block,
        unwind: Unwind,
        kind: BlockKind,
        span: Span,
    },
    /// A deferred compiler-synthesized structural teardown block (`struct_nodes[root]`).
    Structural {
        block: Block,
        root: u32,
        target: Block,
        unwind: Unwind,
        kind: BlockKind,
        span: Span,
    },
    /// The guarded side of a flag test for a structural teardown: clear the flag, then tear down.
    GuardedStructural {
        block: Block,
        flag: u32,
        root: u32,
        target: Block,
        unwind: Unwind,
        kind: BlockKind,
        span: Span,
    },
    /// Counted LIFO array-loop header: `switch copy idx [0 -> target] otherwise body_block`.
    ArrayLoopHeader {
        block: Block,
        idx_place: Place,
        body_block: Block,
        target: Block,
        span: Span,
    },
    /// Counted LIFO array-loop body: `idx = idx - 1`, then run `elem_root` targeting `header_block`.
    ArrayLoopBody {
        block: Block,
        idx_place: Place,
        one_const: Const,
        elem_root: u32,
        header_block: Block,
        unwind: Unwind,
        kind: BlockKind,
        span: Span,
    },
    /// A call's return edge: sets flags covered by `dest` and any `&out` argument targets, then jumps to `target`.
    CallReturn { block: Block, dest: Option<Place>, in_args: Ops, target: Block, span: Span },
    /// A `Do` resume edge: sets flags covered by `dest`, then jumps to `target`.
    Return { block: Block, dest: Place, target: Block, span: Span },
    /// An `asm!`'s fall-through edge: sets drop flags for any non-discarded output places, then jumps to `target`.
    AsmReturn { block: Block, asm: u32, target: Block, span: Span },
    /// The end of a ladder that unwinds out of the body.
    Resume { block: Block, span: Span },
}

struct Elab<'v, 'f, F: DropFacts, A: Allocator + Copy> {
    v: Verified<'v>,
    facts: &'f F,
    plant: Plant,
    alloc: A,
    b: BodyBuilder<A>,
    flags: Vec<Flag, A>,
    chains: Vec<Place, A>,
    /// One per input statement.
    plans: Vec<Plan, A>,
    steps: Vec<Step, A>,
    arms: Vec<VariantArm, A>,
    drop_withs: Vec<DropWithSpec, A>,
    /// Deduplicated synthesized `DropWith::drop_with` callees `(key, self_ty, ctx_ty, id)`.
    drop_with_callees: Vec<(ItemKey, PTy, PTy, CalleeId), A>,
    /// Reusable borrow temporaries for `DropWith<C>` context references, keyed by `context_ref_ty`.
    ctx_ref_temps: Vec<(PTy, Local, Place), A>,
    /// Reusable unit return temporaries for `DropWith<C>` calls, keyed by `unit_ty`.
    ret_temps: Vec<(PTy, Place), A>,
    /// Compiled structural teardown tree nodes, child sequences, and enum arms.
    struct_nodes: Vec<CompiledNode, A>,
    struct_seq: Vec<u32, A>,
    struct_arms: Vec<(u128, u32), A>,
    pending: Vec<Pending, A>,
    /// `DropWith` blocks deferred until all input blocks (and their original loans) have been copied.
    deferred_drop_with: Vec<Pending, A>,
    /// Number of original input `Value::Borrow` statements copied so far.
    emitted_input_loans: u32,
    /// The input's subsets, in statement order, and the next one to copy.
    subsets: Vec<Subset, A>,
    next_subset: usize,
    /// Scratch rows for one range being copied.
    ops: Vec<Operand, A>,
    cases: Vec<(u128, Block), A>,
    order: Vec<usize, A>,
    blocks: Vec<Block, A>,
    projs: Vec<Proj, A>,
    /// Per-local `&out` borrow target place (`OUT_NONE` = none, `OUT_AMBIG` = ambiguous).
    out_targets: Vec<u32, A>,
    /// Per-statement flag: statement sits in a CFG block unreachable from `Block(0)`.
    unreachable_stmt: Vec<bool, A>,
    /// Per-statement flag: whole-local `StmtKind::Drop` whose local is provably uninitialized on
    /// every reaching CFG path (normal and unwind alike) from `Block(0)`.
    cfg_uninit_drop: Vec<bool, A>,
    /// The flags' `false` and `true`, made when the first flag is.
    konst: Option<(Const, Const)>,
}

const OUT_NONE: u32 = u32::MAX;
const OUT_AMBIG: u32 = u32::MAX - 1;

fn path_order(a: &[Field], b: &[Field]) -> Ordering {
    a.iter().map(|f| f.index).cmp(b.iter().map(|f| f.index))
}

impl<'f, F: DropFacts, A: Allocator + Copy> Elab<'_, 'f, F, A> {
    fn collect_out_targets(&mut self) {
        let locals = usize::try_from(self.v.locals()).unwrap_or(0);
        self.out_targets.resize(locals, OUT_NONE);
        let has_out = (0..self.v.loans()).any(|i| self.v.loan(blaze_body::Loan(i)).kind == BorrowKind::Out);
        if !has_out {
            return;
        }
        let merge = |slot: &mut u32, place: Place| {
            if *slot == OUT_NONE {
                *slot = place.0;
            } else if *slot != place.0 {
                *slot = OUT_AMBIG;
            }
        };
        for s in 0..self.v.stmts() {
            if let StmtKind::Assign { dest, value: Value::Borrow { kind: BorrowKind::Out, place, .. } } =
                self.v.stmt(Stmt(s)).kind
            {
                let drow = self.v.place(dest);
                if drow.parent.is_none()
                    && let Some(slot) = self.out_targets.get_mut(drow.local.index())
                {
                    merge(slot, place);
                }
            }
        }
        let max_passes = locals.min(8);
        for _ in 0..max_passes {
            let mut changed = false;
            for s in 0..self.v.stmts() {
                if let StmtKind::Assign {
                    dest,
                    value: Value::Use(Operand::Move(src) | Operand::Copy(src)),
                } = self.v.stmt(Stmt(s)).kind
                {
                    let (drow, srow) = (self.v.place(dest), self.v.place(src));
                    if drow.parent.is_none() && srow.parent.is_none() {
                        let st = self.out_targets.get(srow.local.index()).copied().unwrap_or(OUT_NONE);
                        if st < OUT_AMBIG
                            && let Some(slot) = self.out_targets.get_mut(drow.local.index())
                        {
                            let prev = *slot;
                            merge(slot, Place(st));
                            if *slot != prev {
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn out_target_of(&self, op: Operand) -> Option<Place> {
        let p = match op {
            Operand::Move(p) | Operand::Copy(p) => p,
            Operand::Const(_) => return None,
        };
        let row = self.v.place(p);
        if row.parent.is_some() {
            return None;
        }
        let t = self.out_targets.get(row.local.index()).copied().unwrap_or(OUT_NONE);
        (t < OUT_AMBIG).then_some(Place(t))
    }

    /// `got` must be the input's id `want` of `table`: the builder's first error if it has one.
    fn same(&self, table: Table, got: u32, want: u32) -> Result<(), ElabError> {
        if got == want {
            return Ok(());
        }
        Err(match self.b.error() {
            Some(e) => ElabError::Build(e),
            None => ElabError::Copy { table, row: want },
        })
    }

    /// Every table but the statements, in the order the input's rows are: each id the same.
    fn copy_tables(&mut self) -> Result<(), ElabError> {
        let v = self.v;
        if self.facts.type_table().is_none() {
            self.b.copy_overlay(&v.body());
        }
        let mut next_local = 0u32;
        for i in 0..v.places() {
            let row = v.place(Place(i));
            let got = match (row.parent, row.proj) {
                (None, _) => {
                    self.same(Table::Locals, row.local.0, next_local)?;
                    next_local += 1;
                    let l = self.b.new_local(v.local(row.local));
                    self.b.local_place(l)
                }
                (Some(up), Some(proj)) => self.b.project_marked(up, proj, row.of_drop_type),
                (Some(_), None) => return Err(ElabError::Copy { table: Table::Places, row: i }),
            };
            self.same(Table::Places, got.0, i)?;
        }
        self.same(Table::Locals, next_local, v.locals())?;
        for i in 0..v.consts() {
            let d = v.konst(Const(i));
            let got = match d.kind {
                ConstKind::Bytes { .. } => {
                    let bytes = v.bytes(Const(i)).ok_or(ElabError::Copy { table: Table::Consts, row: i })?;
                    self.b.new_bytes(bytes, d.ty)
                }
                ConstKind::CStr { .. } => {
                    let bytes = v.bytes(Const(i)).ok_or(ElabError::Copy { table: Table::Consts, row: i })?;
                    self.b.new_c_str(bytes, d.ty)
                }
                _ => self.b.new_const(d),
            };
            self.same(Table::Consts, got.0, i)?;
        }
        for i in 0..v.body().callees() {
            let got = self.b.callee(v.callee(CalleeId(i)));
            self.same(Table::Callees, got.0, i)?;
        }
        for o in 0..v.origins() {
            let got = self.b.origin(v.placeholder(Origin(o)));
            self.same(Table::Origins, got.0, o)?;
        }
        for (from, into) in v.known() {
            self.b.known(from, into);
        }
        for (l, o) in v.local_origins() {
            self.b.mentions(l, o);
        }
        for i in 0..v.blocks() {
            let got = self.b.new_block(v.block(Block(i)).kind);
            self.same(Table::Blocks, got.0, i)?;
        }
        let mut pieces: Vec<AsmPieceInput<'_>, A> = Vec::new_in(self.alloc);
        let mut aops: Vec<AsmOpInput<'_>, A> = Vec::new_in(self.alloc);
        for i in 0..v.asms() {
            let row = v.asm(i);
            pieces.clear();
            for pi in row.pieces.start..row.pieces.end {
                pieces.push(match v.asm_piece(pi) {
                    AsmPiece::Text { start, len } => AsmPieceInput::Text(v.asm_str(start, len)),
                    AsmPiece::Line => AsmPieceInput::Line,
                    AsmPiece::Operand { index, modifier } => AsmPieceInput::Operand { index, modifier },
                });
            }
            aops.clear();
            for oi in row.ops.start..row.ops.end {
                let op = v.asm_op(oi);
                aops.push(AsmOpInput {
                    kind: op.kind,
                    reg_kind: op.reg_kind,
                    reg: v.asm_str(op.reg_start, op.reg_len),
                    in_op: op.in_op,
                    out_place: op.out_place,
                    label: op.label,
                    discard_out: op.discard_out,
                });
            }
            let clobbers = v.asm_str(row.clobbers_start, row.clobbers_len);
            let got = self.b.new_asm(row.arch, row.options, clobbers, &pieces, &aops);
            self.same(Table::Asms, got, i)?;
        }
        for s in v.subsets() {
            self.subsets.push(s);
        }
        Ok(())
    }

    /// The type of a dropped place: a local's or a field's directly, or resolved iteratively
    /// through non-field projections (`Deref`, `DerefBox`, `Index`, `ConstIndex`, `Subslice`,
    /// `Downcast`) via [`DropFacts::project_ty`].
    fn place_ty(&mut self, stmt: Stmt, place: Place) -> Result<blaze_body::body::PTy, ElabError> {
        self.projs.clear();
        let mut cur = place;
        let anchor_ty = loop {
            let row = self.v.place(cur);
            match (row.parent, row.proj) {
                (_, None) => break self.v.local(row.local).ty,
                (_, Some(Proj::Field { ty, .. })) => break ty,
                (Some(parent), Some(proj)) => {
                    self.projs.push(proj);
                    cur = parent;
                }
                (None, Some(_)) => return Err(ElabError::PlaceType { stmt, place }),
            }
        };
        let mut ty = anchor_ty;
        while let Some(proj) = self.projs.pop() {
            ty = match self.facts.project_ty(ty, proj) {
                Some(next) => next,
                None if matches!(proj, Proj::Downcast(_)) => ty,
                None => return Err(ElabError::PlaceType { stmt, place }),
            };
        }
        Ok(ty)
    }

    /// A plan for each statement: the facts read once, the parts' places and the flags made.
    fn plan(&mut self) -> Result<(), ElabError> {
        let v = self.v;
        for s in 0..v.stmts() {
            let plan = match v.stmt(Stmt(s)).kind {
                StmtKind::Drop { place, .. } => self.plan_drop(Stmt(s), place)?,
                _ => Plan::NotDrop,
            };
            self.plans.push(plan);
        }
        if !self.flags.is_empty() {
            let ty = self.resolve_bool_ty()?;
            let off = self.b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 0 }, ty });
            let on = self.b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 1 }, ty });
            self.konst = Some((off, on));
        }
        Ok(())
    }

    fn resolve_bool_ty(&mut self) -> Result<PTy, ElabError> {
        let given = self.facts.bool_ty();
        if given.0 != NONE {
            return Ok(given);
        }
        self.b.intern_ty(PNode::Bool).map_err(ElabError::Build)
    }

    /// Exact monotone forward CFG reachability and whole-local may-be-initialized analysis over
    /// both normal and unwind edges. Used to prove dead/unreachable `StmtKind::Drop` rows (such as
    /// cleanup-block drops after a fallible constructor or after moving a `DropWith<C>` value into
    /// a consuming call, where `InitsDropFacts` conservatively reports `DropState::Maybe` because
    /// cleanup blocks are omitted from `blaze-body-flow`) are provably `DropState::Uninit`.
    fn compute_cfg_dead_drops(&mut self) {
        let v = self.v;
        let Ok(n_stmts) = usize::try_from(v.stmts()) else { return };
        self.unreachable_stmt.resize(n_stmts, false);
        self.cfg_uninit_drop.resize(n_stmts, false);
        if self.plant != Plant::None {
            return;
        }
        let Ok(n_blocks) = usize::try_from(v.blocks()) else { return };
        if n_blocks == 0 {
            return;
        }
        let Ok(n_locals) = usize::try_from(v.locals()) else { return };
        let words = n_locals.div_ceil(64).max(1);

        let set_bit = |bits: &mut [u64], l: Local| {
            let Ok(i) = usize::try_from(l.0) else { return };
            if let Some(w) = bits.get_mut(i / 64) {
                *w |= 1u64 << (i % 64);
            }
        };
        let mut raw_addr_taken: Vec<u64, A> = Vec::with_capacity_in(words, self.alloc);
        raw_addr_taken.resize(words, 0);
        for bi in 0..v.blocks() {
            let blk = v.block(Block(bi));
            for si in blk.stmts.start..blk.stmts.end {
                if let StmtKind::Assign { value: Value::RawAddr { place, .. }, .. } = v.stmt(Stmt(si)).kind {
                    let Ok(i) = usize::try_from(v.place(place).local.0) else { continue };
                    if let Some(w) = raw_addr_taken.get_mut(i / 64) {
                        *w |= 1u64 << (i % 64);
                    }
                }
            }
        }
        let is_raw_addr = |l: Local| -> bool {
            let Ok(i) = usize::try_from(l.0) else { return false };
            raw_addr_taken.get(i / 64).is_some_and(|&w| (w & (1u64 << (i % 64))) != 0)
        };
        let clear_bit = |bits: &mut [u64], l: Local| {
            let Ok(i) = usize::try_from(l.0) else { return };
            if let Some(w) = bits.get_mut(i / 64) {
                *w &= !(1u64 << (i % 64));
            }
        };
        let clear_unless_raw = |bits: &mut [u64], l: Local| {
            if !is_raw_addr(l) {
                clear_bit(bits, l);
            }
        };
        let has_bit = |bits: &[u64], l: Local| -> bool {
            let Ok(i) = usize::try_from(l.0) else { return false };
            bits.get(i / 64).is_some_and(|&w| (w & (1u64 << (i % 64))) != 0)
        };
        let apply_move = |bits: &mut [u64], o: Operand| {
            if let Operand::Move(p) = o {
                let row = v.place(p);
                if row.depth == 0 {
                    clear_unless_raw(bits, row.local);
                }
            }
        };
        let apply_value = |bits: &mut [u64], value: Value| {
            match value {
                Value::Use(o) | Value::Unary { operand: o, .. } | Value::Cast { operand: o, .. } => {
                    apply_move(bits, o);
                }
                Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                    apply_move(bits, lhs);
                    apply_move(bits, rhs);
                }
                Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                    for o in v.ops(operands) {
                        apply_move(bits, o);
                    }
                }
                Value::Repeat { operand, .. } => apply_move(bits, operand),
                Value::Borrow { kind: BorrowKind::Mut | BorrowKind::Out, place, .. }
                | Value::RawAddr { place, .. } => {
                    // Conservative: mutable/out/raw borrows may write to `place.local` later.
                    set_bit(bits, v.place(place).local);
                }
                Value::Borrow { .. }
                | Value::Len(_)
                | Value::Discriminant(_)
                | Value::SizeOf(_)
                | Value::AlignOf(_)
                | Value::ThreadLocalAddr(_)
                | Value::OffsetOf { .. } => {}
            }
        };

        let mut reachable: Vec<bool, A> = Vec::with_capacity_in(n_blocks, self.alloc);
        reachable.resize(n_blocks, false);
        let mut in_bits: Vec<u64, A> = Vec::with_capacity_in(n_blocks * words, self.alloc);
        in_bits.resize(n_blocks * words, 0);
        let mut cur: Vec<u64, A> = Vec::with_capacity_in(words, self.alloc);
        cur.resize(words, 0);
        let mut work: Vec<u32, A> = Vec::new_in(self.alloc);

        if let Some(slot) = reachable.get_mut(0) {
            *slot = true;
        }
        if let Some(entry_bits) = in_bits.get_mut(..words) {
            for li in 0..v.locals() {
                let l = Local(li);
                if matches!(v.local(l).kind, LocalKind::Arg(_)) {
                    set_bit(entry_bits, l);
                }
            }
        }
        work.push(0);

        let propagate = |target: Block,
                         src: &[u64],
                         reachable: &mut [bool],
                         in_bits: &mut [u64],
                         work: &mut Vec<u32, A>| {
            let Ok(ti) = usize::try_from(target.0) else { return };
            let Some(reach_slot) = reachable.get_mut(ti) else { return };
            let Some(base) = ti.checked_mul(words) else { return };
            let Some(dst) = in_bits.get_mut(base..base + words) else { return };
            let mut changed = !*reach_slot;
            *reach_slot = true;
            for (d, &s) in dst.iter_mut().zip(src.iter()) {
                let next = *d | s;
                if next != *d {
                    *d = next;
                    changed = true;
                }
            }
            if changed {
                work.push(target.0);
            }
        };

        while let Some(bi) = work.pop() {
            let Ok(bi_ix) = usize::try_from(bi) else { continue };
            let Some(base) = bi_ix.checked_mul(words) else { continue };
            let Some(src) = in_bits.get(base..base + words) else { continue };
            cur.as_mut_slice().copy_from_slice(src);
            let blk = v.block(Block(bi));
            for si in blk.stmts.start..blk.stmts.end {
                match v.stmt(Stmt(si)).kind {
                    StmtKind::Assign { dest, value } => {
                        apply_value(cur.as_mut_slice(), value);
                        set_bit(cur.as_mut_slice(), v.place(dest).local);
                    }
                    StmtKind::SetDiscriminant { place, .. } => {
                        set_bit(cur.as_mut_slice(), v.place(place).local);
                    }
                    StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                        clear_bit(cur.as_mut_slice(), l);
                    }
                    StmtKind::Deinit(place) => {
                        let row = v.place(place);
                        if row.depth == 0 {
                            clear_unless_raw(cur.as_mut_slice(), row.local);
                        }
                    }
                    StmtKind::Assume(cond) => {
                        apply_move(cur.as_mut_slice(), cond);
                    }
                    StmtKind::Goto(target) => {
                        propagate(target, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                    }
                    StmtKind::Switch { on, cases, otherwise } => {
                        apply_move(cur.as_mut_slice(), on);
                        for (_, target) in v.cases(cases) {
                            propagate(target, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        }
                        propagate(otherwise, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                    }
                    StmtKind::Drop { place, target, unwind } => {
                        let row = v.place(place);
                        if row.depth == 0 {
                            clear_unless_raw(cur.as_mut_slice(), row.local);
                        }
                        propagate(target, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        if let Unwind::Cleanup(u) = unwind {
                            propagate(u, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        }
                    }
                    StmtKind::Call { callee, args, dest, target, unwind } => {
                        if let Callee::Value(o) = v.callee(callee) {
                            apply_move(cur.as_mut_slice(), o);
                        }
                        for o in v.ops(args) {
                            apply_move(cur.as_mut_slice(), o);
                        }
                        // Unwind occurs before `dest` is written, after `args` are moved.
                        if let Unwind::Cleanup(u) = unwind {
                            propagate(u, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        }
                        if let Some(d) = dest {
                            set_bit(cur.as_mut_slice(), v.place(d).local);
                        }
                        if let Some(t) = target {
                            propagate(t, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        }
                    }
                    StmtKind::Assert { cond, msg, target, unwind, .. } => {
                        apply_move(cur.as_mut_slice(), cond);
                        for o in v.ops(msg) {
                            apply_move(cur.as_mut_slice(), o);
                        }
                        propagate(target, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        if let Unwind::Cleanup(u) = unwind {
                            propagate(u, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        }
                    }
                    StmtKind::Do { operand, dest, resume, cancel } => {
                        apply_move(cur.as_mut_slice(), operand);
                        propagate(cancel, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        set_bit(cur.as_mut_slice(), v.place(dest).local);
                        propagate(resume, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                    }
                    StmtKind::InlineAsm { asm, operands, target, unwind } => {
                        for o in v.ops(operands) {
                            apply_move(cur.as_mut_slice(), o);
                        }
                        if let Unwind::Cleanup(u) = unwind {
                            propagate(u, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        }
                        let arow = v.asm(asm);
                        for oi in arow.ops.start..arow.ops.end {
                            let op = v.asm_op(oi);
                            if let Some(p) = op.out_place {
                                set_bit(cur.as_mut_slice(), v.place(p).local);
                            }
                            if let Some(lbl) = op.label {
                                propagate(lbl, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                            }
                        }
                        if let Some(t) = target {
                            propagate(t, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        }
                    }
                    StmtKind::Defer(blk) => {
                        propagate(blk, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                    }
                    StmtKind::Suspend { resume, cancel } => {
                        propagate(resume, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                        propagate(cancel, cur.as_slice(), reachable.as_mut_slice(), in_bits.as_mut_slice(), &mut work);
                    }
                    StmtKind::Activate(_)
                    | StmtKind::FakeRead(_)
                    | StmtKind::Return
                    | StmtKind::Resume
                    | StmtKind::Terminate
                    | StmtKind::Unreachable
                    | StmtKind::Cancelled
                    | StmtKind::TailCall { .. } => {}
                }
            }
        }

        // Record unreachable statements and provably-uninit whole-local `StmtKind::Drop` rows.
        for bi_u32 in 0..v.blocks() {
            let Ok(bi) = usize::try_from(bi_u32) else { break };
            let blk = v.block(Block(bi_u32));
            if !reachable.get(bi).copied().unwrap_or(false) {
                for si in blk.stmts.start..blk.stmts.end {
                    let Ok(si_ix) = usize::try_from(si) else { continue };
                    if let Some(slot) = self.unreachable_stmt.get_mut(si_ix) {
                        *slot = true;
                    }
                    if let Some(slot) = self.cfg_uninit_drop.get_mut(si_ix) {
                        *slot = true;
                    }
                }
                continue;
            }
            let Some(base) = bi.checked_mul(words) else { continue };
            let Some(src) = in_bits.get(base..base + words) else { continue };
            cur.as_mut_slice().copy_from_slice(src);
            for si in blk.stmts.start..blk.stmts.end {
                match v.stmt(Stmt(si)).kind {
                    StmtKind::Assign { dest, value } => {
                        apply_value(cur.as_mut_slice(), value);
                        set_bit(cur.as_mut_slice(), v.place(dest).local);
                    }
                    StmtKind::SetDiscriminant { place, .. } => {
                        set_bit(cur.as_mut_slice(), v.place(place).local);
                    }
                    StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                        clear_bit(cur.as_mut_slice(), l);
                    }
                    StmtKind::Deinit(place) => {
                        let row = v.place(place);
                        if row.depth == 0 {
                            clear_unless_raw(cur.as_mut_slice(), row.local);
                        }
                    }
                    StmtKind::Assume(cond) => {
                        apply_move(cur.as_mut_slice(), cond);
                    }
                    StmtKind::Drop { place, .. } => {
                        let row = v.place(place);
                        if row.depth == 0
                            && !has_bit(cur.as_slice(), row.local)
                            && let Ok(si_ix) = usize::try_from(si)
                            && let Some(slot) = self.cfg_uninit_drop.get_mut(si_ix)
                        {
                            *slot = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    /// Effective drop state at `stmt`, refining unreachable drops and conservative `DropState::Maybe`
    /// answers (such as cleanup blocks omitted from `blaze-body-flow`) to `DropState::Uninit` when
    /// exact CFG reachability / may-init analysis proves the dropped local cannot be initialized.
    fn effective_at(&self, stmt: Stmt) -> DropState<'f> {
        let Ok(ix) = usize::try_from(stmt.0) else {
            return self.facts.at(stmt);
        };
        if self.unreachable_stmt.get(ix).copied().unwrap_or(false) {
            return DropState::Uninit;
        }
        let state = self.facts.at(stmt);
        if matches!(state, DropState::Maybe) && self.cfg_uninit_drop.get(ix).copied().unwrap_or(false) {
            return DropState::Uninit;
        }
        state
    }

    /// True iff every remaining live part of a `DropState::Partial` place provably needs no drop.
    fn partial_needs_no_drop(&self, parts: &[Part<'f>]) -> bool {
        parts.iter().all(|p| {
            p.path.last().is_some_and(|f| matches!(self.facts.needs_drop(f.ty), NeedsDrop::No))
        })
    }

    fn plan_drop(&mut self, stmt: Stmt, place: Place) -> Result<Plan, ElabError> {
        let state = self.effective_at(stmt);
        match self.facts.drop_with(stmt) {
            DropWithPlan::Normal => {}
            DropWithPlan::MissingContext { required_ty } => {
                return match state {
                    DropState::Uninit => Ok(Plan::Remove),
                    DropState::Partial(parts) if self.partial_needs_no_drop(parts) => Ok(Plan::Remove),
                    DropState::Init
                    | DropState::Maybe
                    | DropState::Partial(_)
                    | DropState::Enum { .. } => {
                        Err(ElabError::DropWithMissingContext { stmt, place, required_ty })
                    }
                };
            }
            DropWithPlan::AmbiguousContext { first, second } => {
                return match state {
                    DropState::Uninit => Ok(Plan::Remove),
                    DropState::Partial(parts) if self.partial_needs_no_drop(parts) => Ok(Plan::Remove),
                    DropState::Init
                    | DropState::Maybe
                    | DropState::Partial(_)
                    | DropState::Enum { .. } => {
                        Err(ElabError::DropWithAmbiguousContext { stmt, place, first, second })
                    }
                };
            }
            DropWithPlan::Elide => {
                return Ok(Plan::Remove);
            }
            DropWithPlan::Structural { root } => {
                let flag = match state {
                    DropState::Uninit => return Ok(Plan::Remove),
                    DropState::Init => None,
                    DropState::Maybe => Some(self.flag_for(place)?),
                    DropState::Partial(_) | DropState::Enum { .. } => None,
                };
                let tree = self.facts.structural_drops();
                let compiled_root = self.compile_structural_node(stmt, place, tree, root, None, 0)?;
                if matches!(self.struct_nodes.get(compiled_root as usize), Some(CompiledNode::Elide)) {
                    return Ok(Plan::Remove);
                }
                return Ok(Plan::Structural { root: compiled_root, flag });
            }
            DropWithPlan::Elaborate {
                callee,
                context_local,
                pass,
                unit_ty,
            } => {
                let flag = match state {
                    DropState::Uninit => return Ok(Plan::Remove),
                    DropState::Init => None,
                    DropState::Maybe => Some(self.flag_for(place)?),
                    DropState::Partial(_) | DropState::Enum { .. } => {
                        return Err(ElabError::BadPart { stmt });
                    }
                };
                let spec = self.build_drop_with_spec(stmt, callee, context_local, pass, unit_ty, None)?;
                return Ok(Plan::DropWith { spec, flag });
            }
        }
        let ty = self.place_ty(stmt, place)?;
        let facts = self.facts;
        if facts.needs_drop(ty) == NeedsDrop::No {
            return Ok(Plan::Remove);
        }
        match state {
            DropState::Uninit => Ok(Plan::Remove),
            DropState::Init => Ok(Plan::Keep),
            DropState::Maybe => Ok(Plan::Flag(self.flag_for(place)?)),
            DropState::Partial(parts) => {
                let (start, end) = self.plan_parts(stmt, place, parts)?;
                Ok(if start == end { Plan::Remove } else { Plan::Parts { start, end } })
            }
            DropState::Enum { discr_ty, variants } => {
                let arm_start = u32::try_from(self.arms.len()).map_err(|_| ElabError::BadPart { stmt })?;
                for vd in variants {
                    if vd.parts.is_empty() {
                        continue;
                    }
                    let vp = self.b.project(place, Proj::Downcast(vd.variant));
                    let (start, end) = self.plan_parts(stmt, vp, vd.parts)?;
                    if start < end {
                        self.arms.push(VariantArm { discr: vd.discr, start, end });
                    }
                }
                let arm_end = u32::try_from(self.arms.len()).map_err(|_| ElabError::BadPart { stmt })?;
                if arm_start == arm_end {
                    return Ok(Plan::Remove);
                }
                let decl = LocalDecl { ty: discr_ty, kind: LocalKind::Temp(ExprId(NONE), Role::Value), mutbl: Mutbl::Mut };
                let discr_local = self.b.new_local(decl);
                let discr = self.b.local_place(discr_local);
                Ok(Plan::Enum { discr, start: arm_start, end: arm_end })
            }
        }
    }

    /// Allocates or reuses a borrow temporary local of type `ty` for a `DropWith<C>` context reference.
    fn ctx_ref_temp(&mut self, ty: PTy) -> (Local, Place) {
        if let Some(&(_, local, place)) = self.ctx_ref_temps.iter().find(|&&(t, _, _)| t == ty) {
            return (local, place);
        }
        let decl = LocalDecl { ty, kind: LocalKind::Temp(ExprId(NONE), Role::Borrow), mutbl: Mutbl::Mut };
        let local = self.b.new_local(decl);
        let place = self.b.local_place(local);
        self.ctx_ref_temps.push((ty, local, place));
        (local, place)
    }

    /// Imports a `PTy` from `src` (the structural drop tree's type table) into `self.b`'s overlay.
    fn import_tree_ty(&mut self, src: PTys<'_>, ty: PTy, depth: u32) -> Result<PTy, ElabError> {
        if depth > 64 {
            return Err(ElabError::BadPart { stmt: Stmt(0) });
        }
        let node = src.node(ty).map_err(|_| ElabError::BadPart { stmt: Stmt(0) })?;
        let mapped = match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::Infer
            | PNode::Error
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => node,
            PNode::Ref(m, inner) => PNode::Ref(m, self.import_tree_ty(src, inner, depth + 1)?),
            PNode::OutRef(inner) => PNode::OutRef(self.import_tree_ty(src, inner, depth + 1)?),
            PNode::Ptr(m, inner) => PNode::Ptr(m, self.import_tree_ty(src, inner, depth + 1)?),
            PNode::Slice(inner) => PNode::Slice(self.import_tree_ty(src, inner, depth + 1)?),
            PNode::Array(elem, len) => {
                let elem = self.import_tree_ty(src, elem, depth + 1)?;
                let len = self.import_tree_ty(src, len, depth + 1)?;
                PNode::Array(elem, len)
            }
            PNode::ConstValue { ty: ct, bits } => {
                let ct = self.import_tree_ty(src, ct, depth + 1)?;
                PNode::ConstValue { ty: ct, bits }
            }
            PNode::Future(e, a, b) => {
                let a = self.import_tree_ty(src, a, depth + 1)?;
                let b = self.import_tree_ty(src, b, depth + 1)?;
                PNode::Future(e, a, b)
            }
            PNode::Pat(base, list) => {
                let base = self.import_tree_ty(src, base, depth + 1)?;
                let list = self.import_tree_list(src, list, depth + 1)?;
                PNode::Pat(base, list)
            }
            PNode::Tuple(list) => PNode::Tuple(self.import_tree_list(src, list, depth + 1)?),
            PNode::Record(s, list) => PNode::Record(s, self.import_tree_list(src, list, depth + 1)?),
            PNode::Union(list) => PNode::Union(self.import_tree_list(src, list, depth + 1)?),
            PNode::Adt(k, list) => PNode::Adt(k, self.import_tree_list(src, list, depth + 1)?),
            PNode::FnDef(k, list) => PNode::FnDef(k, self.import_tree_list(src, list, depth + 1)?),
            PNode::FnPtr(list, hdr) => PNode::FnPtr(self.import_tree_list(src, list, depth + 1)?, hdr),
            PNode::Closure { owner, ordinal, args } => PNode::Closure {
                owner,
                ordinal,
                args: self.import_tree_list(src, args, depth + 1)?,
            },
            PNode::Coroutine { owner, ordinal, args } => PNode::Coroutine {
                owner,
                ordinal,
                args: self.import_tree_list(src, args, depth + 1)?,
            },
            PNode::Alias { trait_, name, args } => PNode::Alias {
                trait_,
                name,
                args: self.import_tree_list(src, args, depth + 1)?,
            },
            PNode::Opaque(k, list) => PNode::Opaque(k, self.import_tree_list(src, list, depth + 1)?),
            PNode::Dynamic(list) => PNode::Dynamic(self.import_tree_list(src, list, depth + 1)?),
            PNode::ExTrait(k, list) => PNode::ExTrait(k, self.import_tree_list(src, list, depth + 1)?),
            PNode::ExProj { trait_, name, args, term } => {
                let args = self.import_tree_list(src, args, depth + 1)?;
                let term = self.import_tree_ty(src, term, depth + 1)?;
                PNode::ExProj { trait_, name, args, term }
            }
        };
        self.b.intern_ty(mapped).map_err(ElabError::Build)
    }

    fn import_tree_list(&mut self, src: PTys<'_>, list: blaze_body::body::List, depth: u32) -> Result<blaze_body::body::List, ElabError> {
        let items = src.list(list).map_err(|_| ElabError::BadPart { stmt: Stmt(0) })?;
        let mut mapped: Vec<PTy, A> = Vec::with_capacity_in(items.len(), self.alloc);
        for &it in items {
            mapped.push(self.import_tree_ty(src, it, depth)?);
        }
        self.b.intern_list(mapped.as_slice()).map_err(ElabError::Build)
    }

    fn import_opt_ty(&mut self, tree_tys: Option<PTys<'_>>, ty: PTy) -> Result<PTy, ElabError> {
        match tree_tys {
            Some(src) => self.import_tree_ty(src, ty, 0),
            None => Ok(ty),
        }
    }

    /// Builds a deduplicated `DropWithSpec` for either a direct `DropWithPlan::Elaborate` or a
    /// `StructuralDropNode::DropWith`.
    fn build_drop_with_spec(
        &mut self,
        stmt: Stmt,
        callee: DropWithCallee,
        context_local: Local,
        pass: DropWithContextPass,
        unit_ty: Option<PTy>,
        tree_tys: Option<PTys<'_>>,
    ) -> Result<u32, ElabError> {
        let (callee_id, resolved_ctx_ty) = match callee {
            DropWithCallee::Interned(id) => (id, None),
            DropWithCallee::Method { key, self_ty, ctx_ty } => {
                let self_ty = self.import_opt_ty(tree_tys, self_ty)?;
                let resolved = match ctx_ty {
                    DropWithCtxTy::Direct(t) => self.import_opt_ty(tree_tys, t)?,
                    DropWithCtxTy::SharedRef(base) => {
                        let base = self.import_opt_ty(tree_tys, base)?;
                        self.b.intern_ty(PNode::Ref(Mutbl::Not, base)).map_err(ElabError::Build)?
                    }
                    DropWithCtxTy::MutRef(base) => {
                        let base = self.import_opt_ty(tree_tys, base)?;
                        self.b.intern_ty(PNode::Ref(Mutbl::Mut, base)).map_err(ElabError::Build)?
                    }
                };
                let id = if let Some(&(_, _, _, existing)) = self
                    .drop_with_callees
                    .iter()
                    .find(|&&(k, s, c, _)| k == key && s == self_ty && c == resolved)
                {
                    existing
                } else {
                    let args = self.b.intern_list(&[self_ty, resolved]).map_err(ElabError::Build)?;
                    let id = self.b.callee(Callee::Method { key, args });
                    self.drop_with_callees.push((key, self_ty, resolved, id));
                    id
                };
                (id, Some(resolved))
            }
        };
        let arg = match pass {
            DropWithContextPass::Borrow { borrow_mut, context_ref_ty } => {
                let ref_ty = match context_ref_ty {
                    Some(t) => Some(self.import_opt_ty(tree_tys, t)?),
                    None => resolved_ctx_ty,
                };
                let Some(ref_ty) = ref_ty else {
                    return Err(ElabError::BadPart { stmt });
                };
                let ctx_place = self.b.local_place(context_local);
                let (ctx_ref_local, ctx_ref_place) = self.ctx_ref_temp(ref_ty);
                DropWithArg::Borrow { ctx_place, borrow_mut, ctx_ref_local, ctx_ref_place }
            }
            DropWithContextPass::Reborrow { borrow_mut, context_ref_ty } => {
                let ref_ty = match context_ref_ty {
                    Some(t) => Some(self.import_opt_ty(tree_tys, t)?),
                    None => resolved_ctx_ty,
                };
                let Some(ref_ty) = ref_ty else {
                    return Err(ElabError::BadPart { stmt });
                };
                let base_place = self.b.local_place(context_local);
                let ctx_place = self.b.project(base_place, Proj::Deref);
                let (ctx_ref_local, ctx_ref_place) = self.ctx_ref_temp(ref_ty);
                DropWithArg::Borrow { ctx_place, borrow_mut, ctx_ref_local, ctx_ref_place }
            }
            DropWithContextPass::CopyLocal => {
                let ctx_place = self.b.local_place(context_local);
                DropWithArg::Copy { ctx_place }
            }
        };
        let ret_ty = match unit_ty {
            Some(t) => self.import_opt_ty(tree_tys, t)?,
            None => {
                let empty = self.b.intern_list(&[]).map_err(ElabError::Build)?;
                self.b.intern_ty(PNode::Tuple(empty)).map_err(ElabError::Build)?
            }
        };
        let ret_place = self.ret_temp(ret_ty);
        let spec = u32::try_from(self.drop_withs.len()).map_err(|_| ElabError::BadPart { stmt })?;
        self.drop_withs.push(DropWithSpec { callee: callee_id, arg, ret_place });
        Ok(spec)
    }

    /// Recursively compiles a [`StructuralDropNode`] at `place` into `self.struct_nodes`,
    /// projecting all child places and interning all types/callees/temps up front during `plan`.
    fn compile_structural_node(
        &mut self,
        stmt: Stmt,
        place: Place,
        tree: StructuralDropTree<'_>,
        node_idx: u32,
        node_flag: Option<u32>,
        depth: u32,
    ) -> Result<u32, ElabError> {
        if depth > 32 {
            return Err(ElabError::BadPart { stmt });
        }
        let Some(&node) = tree.nodes.get(node_idx as usize) else {
            return Err(ElabError::BadPart { stmt });
        };
        let compiled = match node {
            StructuralDropNode::Elide => CompiledNode::Elide,
            StructuralDropNode::NormalDrop => CompiledNode::NormalDrop { place, flag: node_flag },
            StructuralDropNode::DropWith { callee, context_local, pass, unit_ty } => {
                let spec = self.build_drop_with_spec(stmt, callee, context_local, pass, unit_ty, tree.types)?;
                CompiledNode::DropWith { place, spec, flag: node_flag }
            }
            StructuralDropNode::Fields { start, end } => {
                let slice = tree.fields.get(start as usize..end as usize).ok_or(ElabError::BadPart { stmt })?;
                let mut child_ids: Vec<u32, A> = Vec::with_capacity_in(slice.len(), self.alloc);
                for f in slice {
                    let proj = match f.proj {
                        StructuralProj::Field { index, ty } => {
                            let ty = self.import_opt_ty(tree.types, ty)?;
                            Proj::Field { index, ty }
                        }
                        StructuralProj::ConstIndex { offset, min_length } => {
                            Proj::ConstIndex { offset, min_length, from_end: false }
                        }
                    };
                    let child_place = self.b.project(place, proj);
                    let cflag = if f.maybe_flag { Some(self.flag_for(child_place)?) } else { None };
                    let cid = self.compile_structural_node(stmt, child_place, tree, f.node, cflag, depth + 1)?;
                    if !matches!(self.struct_nodes.get(cid as usize), Some(CompiledNode::Elide)) {
                        child_ids.push(cid);
                    }
                }
                if child_ids.is_empty() {
                    CompiledNode::Elide
                } else if child_ids.len() == 1 && node_flag.is_none() {
                    return Ok(child_ids[0]);
                } else {
                    let seq_start = u32::try_from(self.struct_seq.len()).map_err(|_| ElabError::BadPart { stmt })?;
                    self.struct_seq.extend_from_slice(child_ids.as_slice());
                    let seq_end = u32::try_from(self.struct_seq.len()).map_err(|_| ElabError::BadPart { stmt })?;
                    CompiledNode::Seq { start: seq_start, end: seq_end }
                }
            }
            StructuralDropNode::Enum { discr_ty, start, end } => {
                let slice = tree.arms.get(start as usize..end as usize).ok_or(ElabError::BadPart { stmt })?;
                let mut compiled_arms: Vec<(u128, u32), A> = Vec::with_capacity_in(slice.len(), self.alloc);
                for arm in slice {
                    let vp = self.b.project(place, Proj::Downcast(arm.variant));
                    let cid = self.compile_structural_node(stmt, vp, tree, arm.node, None, depth + 1)?;
                    if !matches!(self.struct_nodes.get(cid as usize), Some(CompiledNode::Elide)) {
                        compiled_arms.push((arm.discr, cid));
                    }
                }
                if compiled_arms.is_empty() {
                    CompiledNode::Elide
                } else {
                    let discr_ty = self.import_opt_ty(tree.types, discr_ty)?;
                    let decl = LocalDecl { ty: discr_ty, kind: LocalKind::Temp(ExprId(NONE), Role::Value), mutbl: Mutbl::Mut };
                    let discr_local = self.b.new_local(decl);
                    let discr = self.b.local_place(discr_local);
                    let arm_start = u32::try_from(self.struct_arms.len()).map_err(|_| ElabError::BadPart { stmt })?;
                    self.struct_arms.extend_from_slice(compiled_arms.as_slice());
                    let arm_end = u32::try_from(self.struct_arms.len()).map_err(|_| ElabError::BadPart { stmt })?;
                    CompiledNode::Enum { place, discr, start: arm_start, end: arm_end }
                }
            }
            StructuralDropNode::ArrayLoop { len, elem_node, usize_ty } => {
                if len == 0 {
                    CompiledNode::Elide
                } else {
                    let resolved_usize = if usize_ty.0 == NONE {
                        self.b
                            .intern_ty(PNode::Uint(blaze_body::body::UintTy::Usize))
                            .map_err(ElabError::Build)?
                    } else {
                        self.import_opt_ty(tree.types, usize_ty)?
                    };
                    let decl = LocalDecl {
                        ty: resolved_usize,
                        kind: LocalKind::Temp(ExprId(NONE), Role::Value),
                        mutbl: Mutbl::Mut,
                    };
                    let idx_local = self.b.new_local(decl);
                    let idx_place = self.b.local_place(idx_local);
                    let len_const = self.b.new_const(ConstDecl {
                        kind: ConstKind::Scalar { bits: u128::from(len) },
                        ty: resolved_usize,
                    });
                    let one_const = self.b.new_const(ConstDecl {
                        kind: ConstKind::Scalar { bits: 1 },
                        ty: resolved_usize,
                    });
                    let elem_place = self.b.project(place, Proj::Index(idx_local));
                    let elem_root = self.compile_structural_node(
                        stmt,
                        elem_place,
                        tree,
                        elem_node,
                        None,
                        depth + 1,
                    )?;
                    let elem_ix = usize::try_from(elem_root).unwrap_or(usize::MAX);
                    if matches!(self.struct_nodes.get(elem_ix), Some(CompiledNode::Elide)) {
                        CompiledNode::Elide
                    } else {
                        CompiledNode::ArrayLoop { idx_place, len_const, one_const, elem_root }
                    }
                }
            }
        };
        let id = u32::try_from(self.struct_nodes.len()).map_err(|_| ElabError::BadPart { stmt })?;
        self.struct_nodes.push(compiled);
        Ok(id)
    }

    /// Allocates or reuses a return-value temporary local of type `ty` for a `DropWith::drop_with` call.
    fn ret_temp(&mut self, ty: PTy) -> Place {
        if let Some(&(_, place)) = self.ret_temps.iter().find(|&&(t, _)| t == ty) {
            return place;
        }
        let decl = LocalDecl { ty, kind: LocalKind::Temp(ExprId(NONE), Role::Value), mutbl: Mutbl::Mut };
        let local = self.b.new_local(decl);
        let place = self.b.local_place(local);
        self.ret_temps.push((ty, place));
        place
    }

    fn plan_parts(&mut self, stmt: Stmt, base: Place, parts: &[Part<'_>]) -> Result<(u32, u32), ElabError> {
        let facts = self.facts;
        self.order.clear();
        for (i, part) in parts.iter().enumerate() {
            if part.path.is_empty() {
                return Err(ElabError::BadPart { stmt });
            }
            self.order.push(i);
        }
        self.order.sort_unstable_by(|&a, &b| {
            let pa = parts.get(a).map_or(&[][..], |p| p.path);
            let pb = parts.get(b).map_or(&[][..], |p| p.path);
            path_order(pa, pb)
        });
        for w in self.order.windows(2) {
            let [i, j] = w else { continue };
            let (Some(a), Some(b)) = (parts.get(*i).map(|p| p.path), parts.get(*j).map(|p| p.path)) else {
                return Err(ElabError::BadPart { stmt });
            };
            if let Some(prefix) = b.get(..a.len())
                && path_order(a, prefix) == Ordering::Equal
            {
                return Err(ElabError::BadPart { stmt });
            }
        }
        let start = u32::try_from(self.steps.len()).map_err(|_| ElabError::BadPart { stmt })?;
        for k in 0..self.order.len() {
            let Some(&ord) = self.order.get(k) else { continue };
            let Some(&part) = parts.get(ord) else { return Err(ElabError::BadPart { stmt }) };
            let mut p = base;
            for f in part.path {
                p = self.b.project(p, Proj::Field { index: f.index, ty: f.ty });
            }
            let Some(last) = part.path.last() else { return Err(ElabError::BadPart { stmt }) };
            if facts.needs_drop(last.ty) == NeedsDrop::No {
                continue;
            }
            let flag = match part.state {
                PartState::Init => None,
                PartState::Maybe => Some(self.flag_for(p)?),
            };
            self.steps.push(Step { place: p, flag });
        }
        let end = u32::try_from(self.steps.len()).map_err(|_| ElabError::BadPart { stmt })?;
        Ok((start, end))
    }

    /// The drop flag of `place`, made the first time it is asked for.
    fn flag_for(&mut self, place: Place) -> Result<u32, ElabError> {
        if let Some(i) = self.flags.iter().position(|f| f.place == place) {
            return Ok(i as u32);
        }
        let view = self.b.body().view();
        let of = view.place(place).map_err(ElabError::Row)?.local;
        let start = self.chains.len() as u32;
        let mut p = place;
        loop {
            self.chains.push(p);
            match self.b.body().view().place(p).map_err(ElabError::Row)?.parent {
                Some(up) => p = up,
                None => break,
            }
        }
        let end = self.chains.len() as u32;
        let bool_ty = self.resolve_bool_ty()?;
        let decl = LocalDecl { ty: bool_ty, kind: LocalKind::DropFlag(of), mutbl: Mutbl::Mut };
        let local = self.b.new_local(decl);
        let flag = self.b.local_place(local);
        self.flags.push(Flag { place, of, flag, chain: Ops { start, end } });
        Ok((self.flags.len() - 1) as u32)
    }

    /// Whether `d` is `place` of flag `i` or a prefix of it.
    fn covers(&self, d: Place, i: usize) -> bool {
        let Some(flag) = self.flags.get(i) else { return false };
        self.chains.get(flag.chain.range()).is_some_and(|c| c.contains(&d))
    }

    /// Writes flag `i`. Only reached with a flag `i`, and `plan` made the constants with the
    /// first flag, so `konst` is set here.
    fn set(&mut self, i: usize, on: bool, span: Span) {
        let Some((off, on_c)) = self.konst else { return };
        let Some(flag) = self.flags.get(i) else { return };
        let c = if on { on_c } else { off };
        self.b.assign(flag.flag, Value::Use(Operand::Const(c)), span);
    }

    /// Clears each flag `p` covers, but the ones `keep` names and the ones the steps test.
    fn clear_under(&mut self, p: Place, steps: Option<(u32, u32)>, keep: Option<u32>, span: Span) {
        for i in 0..self.flags.len() {
            if !self.covers(p, i) || keep == Some(i as u32) {
                continue;
            }
            if let Some((a, b)) = steps
                && self.steps.get(a as usize..b as usize).is_some_and(|s| s.iter().any(|s| s.flag == Some(i as u32)))
            {
                continue;
            }
            self.set(i, false, span);
        }
    }

    fn set_under(&mut self, d: Place, span: Span) {
        for i in 0..self.flags.len() {
            if self.covers(d, i) {
                self.set(i, true, span);
            }
        }
    }

    fn any_under(&self, d: Place) -> bool {
        (0..self.flags.len()).any(|i| self.covers(d, i))
    }

    fn moved(&mut self, o: Operand, span: Span) {
        if self.plant == Plant::KeepFlagAtMove {
            return;
        }
        if let Operand::Move(p) = o {
            self.clear_under(p, None, None, span);
        }
    }

    fn moved_in_value(&mut self, value: Value, span: Span) {
        let v = self.v;
        match value {
            Value::Use(o) | Value::Unary { operand: o, .. } | Value::Cast { operand: o, .. } => self.moved(o, span),
            Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                self.moved(lhs, span);
                self.moved(rhs, span);
            }
            Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                for o in v.ops(operands) {
                    self.moved(o, span);
                }
            }
            Value::Repeat { operand, .. } => self.moved(operand, span),
            Value::Borrow { .. }
            | Value::RawAddr { .. }
            | Value::Len(_)
            | Value::Discriminant(_)
            | Value::SizeOf(_)
            | Value::AlignOf(_)
            | Value::ThreadLocalAddr(_)
            | Value::OffsetOf { .. } => {}
        }
    }

    fn moved_in_terminator(&mut self, kind: StmtKind, span: Span) {
        let v = self.v;
        match kind {
            StmtKind::Call { callee, args, .. } | StmtKind::TailCall { callee, args } => {
                if let Callee::Value(o) = v.callee(callee) {
                    self.moved(o, span);
                }
                for o in v.ops(args) {
                    self.moved(o, span);
                }
            }
            StmtKind::Switch { on, .. } | StmtKind::Do { operand: on, .. } => self.moved(on, span),
            StmtKind::Assert { cond, msg, .. } => {
                self.moved(cond, span);
                for o in v.ops(msg) {
                    self.moved(o, span);
                }
            }
            StmtKind::InlineAsm { operands, .. } => {
                for o in v.ops(operands) {
                    self.moved(o, span);
                }
            }
            _ => {}
        }
    }

    /// An input range of operands, written again for the output.
    fn reops(&mut self, o: Ops) -> Ops {
        self.ops.clear();
        for x in self.v.ops(o) {
            self.ops.push(x);
        }
        self.b.operands(&self.ops)
    }

    fn recases(&mut self, o: Ops) -> Ops {
        self.cases.clear();
        for x in self.v.cases(o) {
            self.cases.push(x);
        }
        self.b.cases(&self.cases)
    }

    fn subsets_at(&mut self, s: Stmt) {
        while let Some(sub) = self.subsets.get(self.next_subset).copied() {
            if sub.at != s {
                break;
            }
            self.b.subset(sub.from, sub.into);
            self.next_subset += 1;
        }
    }

    fn emit(&mut self) -> Result<(), ElabError> {
        let v = self.v;
        if !self.flags.is_empty() {
            for b in 0..v.blocks() {
                let t = v.terminator(Block(b));
                let mut back = false;
                v.for_each_edge(&v.stmt(t).kind, |to, _| back |= to == Block(0));
                if back {
                    return Err(ElabError::EntryReentered { stmt: t });
                }
            }
        }
        // Visit input blocks in statement-start order so loans and subsets (both recorded in
        // original emission order) replay with identical IDs even when blocks were filled out of
        // block-index order.
        let mut block_order: Vec<u32, A> = Vec::with_capacity_in(usize::try_from(v.blocks()).unwrap_or(0), self.alloc);
        for bi in 0..v.blocks() {
            block_order.push(bi);
        }
        block_order.sort_unstable_by_key(|&bi| v.block(Block(bi)).stmts.start);
        for &bi in block_order.iter() {
            let block = Block(bi);
            let row = v.block(block);
            self.b.start(block);
            if bi == 0 {
                for i in 0..self.flags.len() {
                    let Some(flag) = self.flags.get(i) else { continue };
                    let l = flag.of.0;
                    let is_arg = l >= 1 && l <= v.args();
                    let is_out_deref = is_arg
                        && flag.chain.end.saturating_sub(flag.chain.start) > 1
                        && self.facts.is_out_ref(v.local(flag.of).ty);
                    self.set(i, is_arg && !is_out_deref, Span::default());
                }
            }
            for s in row.stmts.start..row.stmts.end - 1 {
                self.statement(Stmt(s))?;
            }
            self.terminator(Stmt(row.stmts.end - 1), row.kind)?;
            let mut i = 0;
            while let Some(p) = self.pending.get(i).copied() {
                self.fill(p);
                i += 1;
            }
            self.pending.clear();
        }
        let mut di = 0;
        while let Some(p) = self.deferred_drop_with.get(di).copied() {
            self.fill(p);
            di += 1;
        }
        self.deferred_drop_with.clear();
        Ok(())
    }

    fn statement(&mut self, s: Stmt) -> Result<(), ElabError> {
        let row = self.v.stmt(s);
        let span = row.span;
        match row.kind {
            StmtKind::Assign { dest, value: Value::Borrow { kind, place, loan } } => {
                let origin = self.v.loan(loan).origin;
                let got = self.b.borrow(dest, kind, place, origin, span);
                self.same(Table::Loans, got.0, loan.0)?;
                self.emitted_input_loans += 1;
            }
            StmtKind::Assign { dest, value: Value::Aggregate { kind, ty, operands } } => {
                let operands = self.reops(operands);
                self.b.assign(dest, Value::Aggregate { kind, ty, operands }, span);
            }
            StmtKind::Assign { dest, value: Value::FormatArgs { template, args } } => {
                let args = self.reops(args);
                self.b.assign(dest, Value::FormatArgs { template, args }, span);
            }
            StmtKind::Assign { dest, value: Value::OffsetOf { ty, fields_start, fields_len } } => {
                let mut names = Vec::with_capacity_in(usize::try_from(fields_len).unwrap_or(0), self.alloc);
                for step in 0..fields_len {
                    names.push(self.v.offset_of_field(fields_start, fields_len, step));
                }
                let (new_start, new_len) = self.b.new_offset_of_fields(&names);
                self.b.assign(dest, Value::OffsetOf { ty, fields_start: new_start, fields_len: new_len }, span);
            }
            other => {
                self.b.push(other, span);
            }
        }
        self.subsets_at(s);
        match row.kind {
            StmtKind::Assign { dest, value } => {
                self.moved_in_value(value, span);
                self.set_under(dest, span);
            }
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                for i in 0..self.flags.len() {
                    if self.flags.get(i).is_some_and(|f| f.of == l) {
                        self.set(i, false, span);
                    }
                }
            }
            StmtKind::Assume(cond) => self.moved(cond, span),
            _ => {}
        }
        Ok(())
    }

    fn terminator(&mut self, s: Stmt, kind: BlockKind) -> Result<(), ElabError> {
        let v = self.v;
        let row = v.stmt(s);
        let span = row.span;
        self.moved_in_terminator(row.kind, span);
        match row.kind {
            StmtKind::Drop { place, target, unwind } => self.drop(s, place, target, unwind, kind, span)?,
            StmtKind::Call { callee, args: in_args, dest, target, unwind } => {
                let args = self.reops(in_args);
                let any_out_flag = v
                    .ops(in_args)
                    .any(|o| self.out_target_of(o).is_some_and(|p| self.any_under(p)));
                let any_dest_flag = dest.is_some_and(|d| self.any_under(d));
                let target = match target {
                    Some(t) if any_dest_flag || any_out_flag => {
                        let r = self.b.new_block(v.block(t).kind);
                        self.pending.push(Pending::CallReturn {
                            block: r,
                            dest,
                            in_args,
                            target: t,
                            span,
                        });
                        Some(r)
                    }
                    _ => target,
                };
                self.b.terminate(StmtKind::Call { callee, args, dest, target, unwind }, span);
            }
            StmtKind::Switch { on, cases, otherwise } => {
                let cases = self.recases(cases);
                self.b.terminate(StmtKind::Switch { on, cases, otherwise }, span);
            }
            StmtKind::Assert { cond, expected, kind: k, msg, target, unwind } => {
                let msg = self.reops(msg);
                self.b.terminate(StmtKind::Assert { cond, expected, kind: k, msg, target, unwind }, span);
            }
            StmtKind::InlineAsm { asm, operands, target, unwind } => {
                let operands = self.reops(operands);
                let target = match target {
                    Some(t) if asm < v.asms() => {
                        let row = v.asm(asm);
                        let mut any_flag = false;
                        for oi in row.ops.start..row.ops.end {
                            if let Some(p) = v.asm_op(oi).out_place
                                && self.any_under(p)
                            {
                                any_flag = true;
                                break;
                            }
                        }
                        if any_flag {
                            let r = self.b.new_block(v.block(t).kind);
                            self.pending.push(Pending::AsmReturn { block: r, asm, target: t, span });
                            Some(r)
                        } else {
                            Some(t)
                        }
                    }
                    other => other,
                };
                self.b.terminate(StmtKind::InlineAsm { asm, operands, target, unwind }, span);
            }
            StmtKind::TailCall { callee, args } => {
                let args = self.reops(args);
                self.b.terminate(StmtKind::TailCall { callee, args }, span);
            }
            StmtKind::Do { operand, dest, resume, cancel } => {
                let resume = if self.any_under(dest) {
                    let r = self.b.new_block(v.block(resume).kind);
                    self.pending.push(Pending::Return { block: r, dest, target: resume, span });
                    r
                } else {
                    resume
                };
                self.b.terminate(StmtKind::Do { operand, dest, resume, cancel }, span);
            }
            other => {
                self.b.terminate(other, span);
            }
        }
        self.subsets_at(s);
        Ok(())
    }

    fn drop(&mut self, s: Stmt, place: Place, target: Block, unwind: Unwind, kind: BlockKind, span: Span) -> Result<(), ElabError> {
        match self.plans.get(s.index()).copied() {
            None | Some(Plan::NotDrop) => return Err(ElabError::Copy { table: Table::Stmts, row: s.0 }),
            Some(Plan::Remove) => {
                self.clear_under(place, None, None, span);
                self.b.terminate(StmtKind::Goto(target), span);
            }
            Some(Plan::Keep) => {
                self.clear_under(place, None, None, span);
                self.b.terminate(StmtKind::Drop { place, target, unwind }, span);
            }
            Some(Plan::Flag(f)) => {
                self.clear_under(place, None, Some(f), span);
                self.drop_one(place, Some(f), target, unwind, kind, span);
            }
            Some(Plan::Parts { start, end }) => {
                self.clear_under(place, Some((start, end)), None, span);
                self.chain(start, end, target, unwind, kind, span);
            }
            Some(Plan::Enum { discr, start, end }) => {
                let first_step = self.arms.get(usize::try_from(start).unwrap_or(0)).map_or(0, |a| a.start);
                let last_step = self.arms.get(usize::try_from(end).unwrap_or(0).saturating_sub(1)).map_or(0, |a| a.end);
                self.clear_under(place, Some((first_step, last_step)), None, span);
                self.b.assign(discr, Value::Discriminant(place), span);
                self.cases.clear();
                for ai in start..end {
                    let Some(arm) = self.arms.get(usize::try_from(ai).unwrap_or(usize::MAX)).copied() else {
                        continue;
                    };
                    let arm_block = self.b.new_block(kind);
                    self.cases.push((arm.discr, arm_block));
                    self.pending.push(Pending::Chain {
                        block: arm_block,
                        start: arm.start,
                        end: arm.end,
                        target,
                        unwind,
                        kind,
                        span,
                    });
                }
                let cases = self.b.cases(&self.cases);
                self.b.terminate(StmtKind::Switch { on: Operand::Copy(discr), cases, otherwise: target }, span);
            }
            Some(Plan::DropWith { spec, flag }) => {
                self.clear_under(place, None, flag, span);
                match flag {
                    None => {
                        if kind == BlockKind::Cleanup && self.plant == Plant::SkipDropWithUnwind {
                            self.b.terminate(StmtKind::Goto(target), span);
                        } else if self.emitted_input_loans == self.v.loans() {
                            self.emit_drop_with(place, spec, target, unwind, kind, span);
                        } else {
                            let dw_block = self.b.new_block(kind);
                            self.b.terminate(StmtKind::Goto(dw_block), span);
                            self.deferred_drop_with.push(Pending::DropWith {
                                block: dw_block,
                                place,
                                spec,
                                target,
                                unwind,
                                kind,
                                span,
                            });
                        }
                    }
                    Some(f) => {
                        let Some(flag_row) = usize::try_from(f).ok().and_then(|i| self.flags.get(i)) else {
                            return Err(ElabError::Copy { table: Table::Stmts, row: s.0 });
                        };
                        let flag_place = flag_row.flag;
                        let guarded = self.b.new_block(kind);
                        let cases = self.b.cases(&[(0, target)]);
                        let on = Operand::Copy(flag_place);
                        self.b.terminate(StmtKind::Switch { on, cases, otherwise: guarded }, span);
                        let item = Pending::GuardedDropWith {
                            block: guarded,
                            flag: f,
                            place,
                            spec,
                            target,
                            unwind,
                            kind,
                            span,
                        };
                        if self.emitted_input_loans == self.v.loans() {
                            self.pending.push(item);
                        } else {
                            self.deferred_drop_with.push(item);
                        }
                    }
                }
            }
            Some(Plan::Structural { root, flag }) => {
                self.clear_under(place, None, flag, span);
                match flag {
                    None => {
                        let dw_block = self.b.new_block(kind);
                        self.b.terminate(StmtKind::Goto(dw_block), span);
                        self.deferred_drop_with.push(Pending::Structural {
                            block: dw_block,
                            root,
                            target,
                            unwind,
                            kind,
                            span,
                        });
                    }
                    Some(f) => {
                        let Some(flag_row) = usize::try_from(f).ok().and_then(|i| self.flags.get(i)) else {
                            return Err(ElabError::Copy { table: Table::Stmts, row: s.0 });
                        };
                        let flag_place = flag_row.flag;
                        let guarded = self.b.new_block(kind);
                        let cases = self.b.cases(&[(0, target)]);
                        let on = Operand::Copy(flag_place);
                        self.b.terminate(StmtKind::Switch { on, cases, otherwise: guarded }, span);
                        self.deferred_drop_with.push(Pending::GuardedStructural {
                            block: guarded,
                            flag: f,
                            root,
                            target,
                            unwind,
                            kind,
                            span,
                        });
                    }
                }
            }
        }
        Ok(())
    }

    /// Emits a compiled structural teardown node (`self.struct_nodes[root]`) into the currently
    /// open block, pushing any newly created continuation/arm/ladder blocks onto
    /// `self.deferred_drop_with`.
    fn emit_structural(
        &mut self,
        root: u32,
        target: Block,
        unwind: Unwind,
        kind: BlockKind,
        span: Span,
    ) {
        let Some(node) = self.struct_nodes.get(root as usize).copied() else {
            self.b.terminate(StmtKind::Goto(target), span);
            return;
        };
        match node {
            CompiledNode::Elide => {
                self.b.terminate(StmtKind::Goto(target), span);
            }
            CompiledNode::NormalDrop { place, flag } => {
                let drop_uw = match kind {
                    BlockKind::Cleanup => Unwind::Terminate,
                    BlockKind::Normal => unwind,
                };
                match flag {
                    None => {
                        self.b.terminate(StmtKind::Drop { place, target, unwind: drop_uw }, span);
                    }
                    Some(f) => {
                        let Some(flag_row) = self.flags.get(f as usize) else {
                            self.b.terminate(StmtKind::Goto(target), span);
                            return;
                        };
                        let flag_place = flag_row.flag;
                        let guarded = self.b.new_block(kind);
                        let cases = self.b.cases(&[(0, target)]);
                        self.b.terminate(StmtKind::Switch { on: Operand::Copy(flag_place), cases, otherwise: guarded }, span);
                        self.deferred_drop_with.push(Pending::Guarded {
                            block: guarded,
                            flag: f,
                            place,
                            target,
                            unwind: drop_uw,
                            span,
                        });
                    }
                }
            }
            CompiledNode::DropWith { place, spec, flag } => match flag {
                None => {
                    self.emit_drop_with(place, spec, target, unwind, kind, span);
                }
                Some(f) => {
                    let Some(flag_row) = self.flags.get(f as usize) else {
                        self.b.terminate(StmtKind::Goto(target), span);
                        return;
                    };
                    let flag_place = flag_row.flag;
                    let guarded = self.b.new_block(kind);
                    let cases = self.b.cases(&[(0, target)]);
                    self.b.terminate(StmtKind::Switch { on: Operand::Copy(flag_place), cases, otherwise: guarded }, span);
                    self.deferred_drop_with.push(Pending::GuardedDropWith {
                        block: guarded,
                        flag: f,
                        place,
                        spec,
                        target,
                        unwind,
                        kind,
                        span,
                    });
                }
            },
            CompiledNode::Seq { start, end } => {
                let n = (end - start) as usize;
                if n == 0 {
                    self.b.terminate(StmtKind::Goto(target), span);
                    return;
                }
                if n == 1 {
                    let Some(&only) = self.struct_seq.get(start as usize) else {
                        self.b.terminate(StmtKind::Goto(target), span);
                        return;
                    };
                    self.emit_structural(only, target, unwind, kind, span);
                    return;
                }
                let ladder = kind == BlockKind::Normal && matches!(unwind, Unwind::Continue | Unwind::Cleanup(_));
                self.blocks.clear();
                for _ in 1..n {
                    let b = self.b.new_block(kind);
                    self.blocks.push(b);
                }
                let rungs = self.blocks.len();
                let mut bottom = target;
                if ladder {
                    for _ in 1..n {
                        let b = self.b.new_block(BlockKind::Cleanup);
                        self.blocks.push(b);
                    }
                    bottom = match unwind {
                        Unwind::Cleanup(c) => c,
                        _ => self.b.new_block(BlockKind::Cleanup),
                    };
                }
                // Schedule steps 1..n and all unwind rungs BEFORE emitting step 0 (which may recurse).
                let first_child = self.struct_seq.get(start as usize).copied().unwrap_or(0);
                let first_to = self.blocks.first().copied().unwrap_or(target);
                let first_uw = if ladder {
                    self.blocks.get(rungs).copied().map_or(unwind, Unwind::Cleanup)
                } else {
                    unwind
                };
                for k in 1..n {
                    let Some(&child) = self.struct_seq.get(start as usize + k) else { continue };
                    let Some(&block) = self.blocks.get(k - 1) else { continue };
                    let to = if k + 1 < n { self.blocks.get(k).copied().unwrap_or(target) } else { target };
                    let uw = if ladder && k + 1 < n {
                        self.blocks.get(rungs + k).copied().map_or(unwind, Unwind::Cleanup)
                    } else {
                        unwind
                    };
                    self.deferred_drop_with.push(Pending::Structural {
                        block,
                        root: child,
                        target: to,
                        unwind: uw,
                        kind,
                        span,
                    });
                }
                if ladder {
                    for k in 0..n.saturating_sub(1) {
                        let Some(&child) = self.struct_seq.get(start as usize + k + 1) else { continue };
                        let Some(&block) = self.blocks.get(rungs + k) else { continue };
                        let to = if k + 1 < n - 1 {
                            self.blocks.get(rungs + k + 1).copied().unwrap_or(bottom)
                        } else {
                            bottom
                        };
                        self.deferred_drop_with.push(Pending::Structural {
                            block,
                            root: child,
                            target: to,
                            unwind: Unwind::Terminate,
                            kind: BlockKind::Cleanup,
                            span,
                        });
                    }
                    if unwind == Unwind::Continue {
                        self.deferred_drop_with.push(Pending::Resume { block: bottom, span });
                    }
                }
                self.emit_structural(first_child, first_to, first_uw, kind, span);
            }
            CompiledNode::Enum { place, discr, start, end } => {
                self.b.assign(discr, Value::Discriminant(place), span);
                self.cases.clear();
                for ai in start..end {
                    let Some(&(discr_val, child)) = self.struct_arms.get(ai as usize) else {
                        continue;
                    };
                    let arm_block = self.b.new_block(kind);
                    self.cases.push((discr_val, arm_block));
                    self.deferred_drop_with.push(Pending::Structural {
                        block: arm_block,
                        root: child,
                        target,
                        unwind,
                        kind,
                        span,
                    });
                }
                let cases = self.b.cases(&self.cases);
                self.b.terminate(StmtKind::Switch { on: Operand::Copy(discr), cases, otherwise: target }, span);
            }
            CompiledNode::ArrayLoop { idx_place, len_const, one_const, elem_root } => {
                self.b.assign(idx_place, Value::Use(Operand::Const(len_const)), span);
                let header_block = self.b.new_block(kind);
                let body_block = self.b.new_block(kind);
                let elem_unwind = if kind == BlockKind::Normal
                    && matches!(unwind, Unwind::Continue | Unwind::Cleanup(_))
                {
                    let uw_header = self.b.new_block(BlockKind::Cleanup);
                    let uw_body = self.b.new_block(BlockKind::Cleanup);
                    let uw_bottom = match unwind {
                        Unwind::Cleanup(c) => c,
                        _ => {
                            let res = self.b.new_block(BlockKind::Cleanup);
                            self.deferred_drop_with.push(Pending::Resume { block: res, span });
                            res
                        }
                    };
                    self.deferred_drop_with.push(Pending::ArrayLoopHeader {
                        block: uw_header,
                        idx_place,
                        body_block: uw_body,
                        target: uw_bottom,
                        span,
                    });
                    self.deferred_drop_with.push(Pending::ArrayLoopBody {
                        block: uw_body,
                        idx_place,
                        one_const,
                        elem_root,
                        header_block: uw_header,
                        unwind: Unwind::Terminate,
                        kind: BlockKind::Cleanup,
                        span,
                    });
                    Unwind::Cleanup(uw_header)
                } else if kind == BlockKind::Cleanup {
                    Unwind::Terminate
                } else {
                    unwind
                };
                self.deferred_drop_with.push(Pending::ArrayLoopHeader {
                    block: header_block,
                    idx_place,
                    body_block,
                    target,
                    span,
                });
                self.deferred_drop_with.push(Pending::ArrayLoopBody {
                    block: body_block,
                    idx_place,
                    one_const,
                    elem_root,
                    header_block,
                    unwind: elem_unwind,
                    kind,
                    span,
                });
                self.b.terminate(StmtKind::Goto(header_block), span);
            }
        }
    }

    /// Emits contextual teardown (`DropWith<C>`) in the currently open block: borrows the context
    /// local into the borrow temporary and calls `callee(move place, move ctx_ref) -> ret_tmp`.
    fn emit_drop_with(
        &mut self,
        place: Place,
        spec_idx: u32,
        target: Block,
        unwind: Unwind,
        kind: BlockKind,
        span: Span,
    ) {
        if kind == BlockKind::Cleanup && self.plant == Plant::SkipDropWithUnwind {
            self.b.terminate(StmtKind::Goto(target), span);
            return;
        }
        let Some(spec) = usize::try_from(spec_idx).ok().and_then(|i| self.drop_withs.get(i)).copied() else {
            return;
        };
        let args = match spec.arg {
            DropWithArg::Borrow { ctx_place, borrow_mut, ctx_ref_local, ctx_ref_place } => {
                let origin = self.b.origin(false);
                self.b.mentions(ctx_ref_local, origin);
                let borrow_kind = if borrow_mut { BorrowKind::Mut } else { BorrowKind::Shared };
                self.b.borrow(ctx_ref_place, borrow_kind, ctx_place, origin, span);
                self.b.operands(&[Operand::Move(place), Operand::Move(ctx_ref_place)])
            }
            DropWithArg::Copy { ctx_place } => {
                self.b.operands(&[Operand::Move(place), Operand::Copy(ctx_place)])
            }
        };
        let call_unwind = match kind {
            BlockKind::Cleanup => Unwind::Terminate,
            BlockKind::Normal => unwind,
        };
        self.b.terminate(
            StmtKind::Call {
                callee: spec.callee,
                args,
                dest: Some(spec.ret_place),
                target: Some(target),
                unwind: call_unwind,
            },
            span,
        );
    }

    /// Ends the open block with one drop of `place`, behind `flag` when it has one.
    fn drop_one(&mut self, place: Place, flag: Option<u32>, target: Block, unwind: Unwind, kind: BlockKind, span: Span) {
        let Some(f) = flag else {
            self.b.terminate(StmtKind::Drop { place, target, unwind }, span);
            return;
        };
        let Some(flag_row) = self.flags.get(f as usize) else { return };
        let flag_place = flag_row.flag;
        let guarded = self.b.new_block(kind);
        let cases = self.b.cases(&[(0, target)]);
        let on = Operand::Copy(flag_place);
        self.b.terminate(StmtKind::Switch { on, cases, otherwise: guarded }, span);
        self.pending.push(Pending::Guarded { block: guarded, flag: f, place, target, unwind, span });
    }

    /// The drops of steps `start..end` from the open block, then `target`; under a ladder when
    /// a normal block may unwind (rule 4 of the module doc).
    fn chain(&mut self, start: u32, end: u32, target: Block, unwind: Unwind, kind: BlockKind, span: Span) {
        let n = (end - start) as usize;
        let ladder = kind == BlockKind::Normal && n >= 2 && matches!(unwind, Unwind::Continue | Unwind::Cleanup(_));
        // links[k - 1]: where step k (0-based) is dropped on the normal path, for k >= 1.
        self.blocks.clear();
        for _ in 1..n {
            let b = self.b.new_block(kind);
            self.blocks.push(b);
        }
        // rungs[k]: the cleanup block step k unwinds into, which drops steps k+1.. .
        let rungs = self.blocks.len();
        let mut bottom = target;
        if ladder {
            for _ in 1..n {
                let b = self.b.new_block(BlockKind::Cleanup);
                self.blocks.push(b);
            }
            bottom = match unwind {
                Unwind::Cleanup(c) => c,
                _ => self.b.new_block(BlockKind::Cleanup),
            };
        }
        for k in 0..n {
            let Some(&step) = self.steps.get(start as usize + k) else { continue };
            let to = if k + 1 < n { self.blocks.get(k).copied().unwrap_or(target) } else { target };
            let uw = if ladder && k + 1 < n {
                self.blocks.get(rungs + k).copied().map_or(unwind, Unwind::Cleanup)
            } else {
                unwind
            };
            if k == 0 {
                self.drop_one(step.place, step.flag, to, uw, kind, span);
            } else if let Some(&block) = self.blocks.get(k - 1) {
                self.pending.push(Pending::Drop { block, place: step.place, flag: step.flag, target: to, unwind: uw, kind, span });
            }
        }
        if ladder {
            for k in 0..n.saturating_sub(1) {
                let Some(&step) = self.steps.get(start as usize + k + 1) else { continue };
                let Some(&block) = self.blocks.get(rungs + k) else { continue };
                let to = if k + 1 < n - 1 { self.blocks.get(rungs + k + 1).copied().unwrap_or(bottom) } else { bottom };
                self.pending.push(Pending::Drop {
                    block,
                    place: step.place,
                    flag: step.flag,
                    target: to,
                    unwind: Unwind::Terminate,
                    kind: BlockKind::Cleanup,
                    span,
                });
            }
            if unwind == Unwind::Continue {
                self.pending.push(Pending::Resume { block: bottom, span });
            }
        }
    }

    fn fill(&mut self, p: Pending) {
        match p {
            Pending::Drop { block, place, flag, target, unwind, kind, span } => {
                self.b.start(block);
                self.drop_one(place, flag, target, unwind, kind, span);
            }
            Pending::Chain { block, start, end, target, unwind, kind, span } => {
                self.b.start(block);
                self.chain(start, end, target, unwind, kind, span);
            }
            Pending::Guarded { block, flag, place, target, unwind, span } => {
                self.b.start(block);
                self.set(flag as usize, false, span);
                self.b.terminate(StmtKind::Drop { place, target, unwind }, span);
            }
            Pending::DropWith { block, place, spec, target, unwind, kind, span } => {
                self.b.start(block);
                self.emit_drop_with(place, spec, target, unwind, kind, span);
            }
            Pending::GuardedDropWith { block, flag, place, spec, target, unwind, kind, span } => {
                self.b.start(block);
                if let Ok(fi) = usize::try_from(flag) {
                    self.set(fi, false, span);
                }
                self.emit_drop_with(place, spec, target, unwind, kind, span);
            }
            Pending::Structural { block, root, target, unwind, kind, span } => {
                self.b.start(block);
                self.emit_structural(root, target, unwind, kind, span);
            }
            Pending::GuardedStructural { block, flag, root, target, unwind, kind, span } => {
                self.b.start(block);
                if let Ok(fi) = usize::try_from(flag) {
                    self.set(fi, false, span);
                }
                self.emit_structural(root, target, unwind, kind, span);
            }
            Pending::ArrayLoopHeader { block, idx_place, body_block, target, span } => {
                self.b.start(block);
                let cases = self.b.cases(&[(0, target)]);
                self.b.terminate(
                    StmtKind::Switch { on: Operand::Copy(idx_place), cases, otherwise: body_block },
                    span,
                );
            }
            Pending::ArrayLoopBody {
                block,
                idx_place,
                one_const,
                elem_root,
                header_block,
                unwind,
                kind,
                span,
            } => {
                self.b.start(block);
                self.b.assign(
                    idx_place,
                    Value::Binary {
                        op: BinOp::Sub,
                        lhs: Operand::Copy(idx_place),
                        rhs: Operand::Const(one_const),
                    },
                    span,
                );
                self.emit_structural(elem_root, header_block, unwind, kind, span);
            }
            Pending::CallReturn { block, dest, in_args, target, span } => {
                self.b.start(block);
                if let Some(d) = dest {
                    self.set_under(d, span);
                }
                for o in self.v.ops(in_args) {
                    if let Some(out_p) = self.out_target_of(o) {
                        self.set_under(out_p, span);
                    }
                }
                self.b.terminate(StmtKind::Goto(target), span);
            }
            Pending::Return { block, dest, target, span } => {
                self.b.start(block);
                self.set_under(dest, span);
                self.b.terminate(StmtKind::Goto(target), span);
            }
            Pending::AsmReturn { block, asm, target, span } => {
                self.b.start(block);
                let row = self.v.asm(asm);
                for oi in row.ops.start..row.ops.end {
                    if let Some(dest) = self.v.asm_op(oi).out_place {
                        self.set_under(dest, span);
                    }
                }
                self.b.terminate(StmtKind::Goto(target), span);
            }
            Pending::Resume { block, span } => {
                self.b.start(block);
                self.b.terminate(StmtKind::Resume, span);
            }
        }
    }
}
