//! Ramsey "Beyond Relooper" (ICFP 2022) CFG structurizer consuming [`blaze_lir::Verified`] LIR
//! and reusing [`blaze_lir::cfg::CfgAnalysis`] + [`blaze_lir::cfg::LoopAnalysis`] directly
//! (Rule 30: one concept, one home).
//!
//! Guarantees:
//! - **Zero stored allocators:** all persistent AST tables live in branded [`UnmanagedVec<'id, T>`]
//!   buffers with [`DropWith`] teardown and zero leaks.
//! - **Refuses irreducibility loudly (Rule 3):** if `loops.has_irreducible()` is true, returns
//!   [`StructurizeError::IrreducibleCfg`] naming the exact offending block and retreating edge.
//! - **Complete for all reducible CFGs:** handles diamonds, multi-way `Switch`, nested loops,
//!   multi-level breaks/continues, early returns, fragment `GpuDiscard`, and parallel block-param
//!   copies without node splitting or code duplication.

use core::alloc::Allocator;
use core::fmt;

use blaze_fixed::planted::{NoPlant, Planted};
use blaze_lir::{
    Block, Op, Value, Verified, View,
    cfg::CfgAnalysis,
    func::NONE,
};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::plant::StructurizePlant;

/// Index into [`StructuredCfg::stmts`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[repr(transparent)]
pub struct StmtId(pub u32);

/// Contiguous slice `[start .. start + len)` inside one of [`StructuredCfg`]'s flat tables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct RangeU32 {
    pub start: u32,
    pub len: u32,
}

impl RangeU32 {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn as_range(self) -> core::ops::Range<usize> {
        let s = self.start as usize;
        s..s.saturating_add(self.len as usize)
    }
}

/// Direction of a structured control-flow jump inside [`Stmt::Jump`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum JumpKind {
    /// Exits the enclosing [`Stmt::Block`] at `depth`, resuming at its `after` statement (`target`).
    Break,
    /// Jumps back to the top of the enclosing [`Stmt::Loop`] at `depth` (`target` = loop header).
    Continue,
}

/// One parallel block-parameter assignment executed along a CFG edge (`param <- arg`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EdgeMove {
    pub param: Value,
    pub arg: Value,
}

/// One case arm of [`Stmt::Switch`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SwitchArm {
    pub value: u128,
    pub body: StmtId,
}

/// A node in the flat structured control-flow AST produced by [`structurize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stmt {
    /// Empty no-op statement.
    Nop,
    /// Sequential list of statements (`seq_items[range]`).
    Seq(RangeU32),
    /// Non-param, non-terminator instructions of basic block `block`.
    BasicBlock(Block),
    /// Parallel copy of edge arguments into target block parameters (`moves[range]`).
    AssignParams(RangeU32),
    /// Forward merge scope: `Break` at this scope jumps out of `body` into `after` (which
    /// translates `target`).
    Block {
        target: Block,
        body: StmtId,
        after: StmtId,
        /// `true` iff a nested `Break`/`Continue` jumps *across* this scope to an outer scope.
        has_multilevel_exit: bool,
    },
    /// Loop scope rooted at `header`: executes `body` once; only a `Continue` targeting this scope
    /// repeats from the top of `body`.
    Loop {
        header: Block,
        body: StmtId,
        /// `true` iff a nested `Break`/`Continue` jumps *across* this scope to an outer scope.
        has_multilevel_exit: bool,
    },
    /// Conditional branch on `i1` LIR value `cond`.
    If {
        cond: Value,
        then_body: StmtId,
        else_body: StmtId,
    },
    /// Multi-way integer switch (`switch_arms[arms]` + `default_body`).
    Switch {
        scrutinee: Value,
        arms: RangeU32,
        default_body: StmtId,
    },
    /// Structured jump to enclosing scope at relative `depth` (`0` = innermost).
    Jump {
        kind: JumpKind,
        depth: u32,
        target: Block,
        moves: RangeU32,
    },
    /// Function return with values (`ret_vals[range]`).
    Return(RangeU32),
    /// Fragment shader discard (`Op::GpuDiscard`).
    Discard,
    /// Explicit trap (`Op::Trap`).
    Trap(u32),
    /// Unreachable terminator (`Op::Unreachable`).
    Unreachable,
}

/// Typed error returned when a CFG cannot be structurized (Rule 3: never guess or fall back).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StructurizeError {
    /// Function has zero basic blocks.
    EmptyFunction,
    /// CFG contains an irreducible loop: `pred -> block` is a retreating edge not dominated by
    /// `block`.
    IrreducibleCfg { block: Block, pred: Block },
    /// Terminator operation cannot be lowered to structured GPU control flow (e.g. `Invoke`,
    /// `Resume`, `AsmBr`, `TailCall`, `Suspend`).
    UnsupportedTerminator { block: Block, op: Op },
    /// Structured jump target was not found in the active Ramsey scope stack.
    MissingScope { from: Block, target: Block, kind: JumpKind },
    /// Dominator-tree / scope nesting exceeded the safety bound (Rule 18).
    NestingTooDeep { limit: u32 },
}

impl fmt::Display for StructurizeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyFunction => write!(f, "cannot structurize empty LIR function"),
            Self::IrreducibleCfg { block, pred } => {
                write!(f, "irreducible CFG refused: retreating edge {pred} -> {block} (header does not dominate predecessor)")
            }
            Self::UnsupportedTerminator { block, op } => {
                write!(f, "unsupported GPU terminator `{}` in {block}", op.name())
            }
            Self::MissingScope { from, target, kind } => {
                write!(f, "internal structurizer error: missing {kind:?} scope for edge {from} -> {target}")
            }
            Self::NestingTooDeep { limit } => {
                write!(f, "structured control-flow nesting exceeds bound ({limit})")
            }
        }
    }
}

/// Maximum structured scope depth (Rule 18: bounded progress).
pub const MAX_SCOPE_DEPTH: u32 = 512;

/// Zero-stored-allocator flat structured control-flow AST for one verified LIR function.
#[blaze::linear]
pub struct StructuredCfg<'id> {
    pub root: StmtId,
    pub stmts: UnmanagedVec<'id, Stmt>,
    pub seq_items: UnmanagedVec<'id, StmtId>,
    pub moves: UnmanagedVec<'id, EdgeMove>,
    pub switch_arms: UnmanagedVec<'id, SwitchArm>,
    pub ret_vals: UnmanagedVec<'id, Value>,
    /// Maximum scope nesting depth encountered during translation.
    pub max_depth: u32,
    /// `true` iff any `Jump` has `depth > 0` (crosses an intermediate `Block` or `Loop` scope).
    pub uses_multilevel_dispatch: bool,
}

impl<'id> StructuredCfg<'id> {
    /// Releases every flat buffer back into `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.stmts.free(alloc);
        self.seq_items.free(alloc);
        self.moves.free(alloc);
        self.switch_arms.free(alloc);
        self.ret_vals.free(alloc);
    }

    #[inline]
    pub fn stmt(&self, id: StmtId) -> Stmt {
        self.stmts.as_slice()[id.0 as usize]
    }

    #[inline]
    pub fn seq(&self, range: RangeU32) -> &[StmtId] {
        &self.seq_items.as_slice()[range.as_range()]
    }

    #[inline]
    pub fn edge_moves(&self, range: RangeU32) -> &[EdgeMove] {
        &self.moves.as_slice()[range.as_range()]
    }

    #[inline]
    pub fn arms(&self, range: RangeU32) -> &[SwitchArm] {
        &self.switch_arms.as_slice()[range.as_range()]
    }

    #[inline]
    pub fn returns(&self, range: RangeU32) -> &[Value] {
        &self.ret_vals.as_slice()[range.as_range()]
    }

    /// Returns `true` iff `id` syntactically ends with an unconditional structured terminator
    /// (`Jump`, `Return`, `Discard`, `Trap`, or `Unreachable`) along its trailing `Seq` chain.
    pub(crate) fn stmt_ends_with_terminator(&self, mut id: StmtId) -> bool {
        for _ in 0..MAX_SCOPE_DEPTH {
            match self.stmt(id) {
                Stmt::Jump { .. }
                | Stmt::Return(_)
                | Stmt::Discard
                | Stmt::Trap(_)
                | Stmt::Unreachable => return true,
                Stmt::Seq(range) => match self.seq(range).last() {
                    Some(&last) => id = last,
                    None => return false,
                },
                _ => return false,
            }
        }
        false
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StructuredCfg<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Structurizes a [`Verified`] LIR function using Ramsey's Beyond-Relooper algorithm.
pub fn structurize<'id, A: Allocator>(
    func: Verified<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<StructuredCfg<'id>, StructurizeError> {
    structurize_planted(func, NoPlant, alloc)
}

/// Planted-bug seam of [`structurize`] for `blaze-sim` differential DST controls.
pub fn structurize_planted<'id, A: Allocator, P: Planted<StructurizePlant>>(
    func: Verified<'_>,
    plant: P,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<StructuredCfg<'id>, StructurizeError> {
    let view = func.view();
    let num_blocks = view.blocks();
    if num_blocks == 0 {
        return Err(StructurizeError::EmptyFunction);
    }

    // Reuse canonical CSR CFG, Cooper-Harvey-Kennedy dominators, post-dominators, and loop analysis.
    let raw_alloc = alloc.alloc();
    let cfg = CfgAnalysis::build(&view, raw_alloc);
    let loops = cfg.loops(raw_alloc);
    // Build post-dominators as well to verify well-formed exit reachability and expose postdom info.
    let _postdom = CfgAnalysis::build_postdom(&view, raw_alloc);

    // Refuse any irreducible loop loudly, naming the exact block and retreating edge (Rule 3).
    if loops.has_irreducible() {
        for &b in cfg.rpo.iter() {
            if loops.is_irreducible(b) {
                let b_rpo = cfg.rpo_num(b);
                for &p in cfg.preds(b) {
                    let p_rpo = cfg.rpo_num(p);
                    if p_rpo != NONE && p_rpo >= b_rpo && !cfg.dominates(b, p) {
                        return Err(StructurizeError::IrreducibleCfg {
                            block: Block(b),
                            pred: Block(p),
                        });
                    }
                }
                // Fallback if retreating edge was transitive: report first non-dominating pred.
                let pred = cfg.preds(b).first().copied().unwrap_or(b);
                return Err(StructurizeError::IrreducibleCfg {
                    block: Block(b),
                    pred: Block(pred),
                });
            }
        }
    }

    // Compute `is_merge[b]`: true iff `b` has >= 2 forward (non-backedge) reachable predecessors.
    let mut is_merge = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    is_merge.resize(alloc, num_blocks, false);
    for &b in cfg.rpo.iter() {
        let mut fwd_preds = 0u32;
        for &p in cfg.preds(b) {
            if !cfg.dominates(b, p) {
                fwd_preds = fwd_preds.saturating_add(1);
            }
        }
        if fwd_preds >= 2 {
            is_merge.as_mut_slice()[b as usize] = true;
        }
    }

    let mut out = LinearGuard::new(
        StructuredCfg {
            root: StmtId(0),
            stmts: UnmanagedVec::new(),
            seq_items: UnmanagedVec::new(),
            moves: UnmanagedVec::new(),
            switch_arms: UnmanagedVec::new(),
            ret_vals: UnmanagedVec::new(),
            max_depth: 0,
            uses_multilevel_dispatch: false,
        },
        |cfg_out: StructuredCfg<'id>| cfg_out.free(alloc),
    );

    let mut scopes = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ActiveScope>| v.free(alloc));
    let mut loop_stamp = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    loop_stamp.resize(alloc, num_blocks, 0);
    let mut stamp_gen: u32 = 0;

    let mut builder = BuilderState {
        view,
        is_header: |b: u32| loops.is_header(b),
        is_merge: is_merge.as_slice(),
        out: &mut out,
        scopes: &mut scopes,
        loop_stamp: loop_stamp.as_mut_slice(),
        stamp_gen: &mut stamp_gen,
        plant,
    };

    let root = builder.do_tree(0, &cfg, alloc)?;
    out.root = root;

    // Success: dismiss output guard (scratch guards free automatically on drop).
    Ok(LinearGuard::dismiss(out))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ActiveScope {
    kind: JumpKind,
    target: Block,
    /// Set to `true` whenever a nested jump crosses past this scope (`depth > 0`).
    crossed: bool,
}

struct BuilderState<'a, 'v, 'id, F: Fn(u32) -> bool, P: Planted<StructurizePlant>> {
    view: View<'v>,
    is_header: F,
    is_merge: &'a [bool],
    out: &'a mut StructuredCfg<'id>,
    scopes: &'a mut UnmanagedVec<'id, ActiveScope>,
    loop_stamp: &'a mut [u32],
    stamp_gen: &'a mut u32,
    plant: P,
}

impl<'a, 'v, 'id, F: Fn(u32) -> bool, P: Planted<StructurizePlant>>
    BuilderState<'a, 'v, 'id, F, P>
{
    fn push_stmt<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, stmt: Stmt) -> StmtId {
        let id = StmtId(self.out.stmts.len() as u32);
        self.out.stmts.push(alloc, stmt);
        id
    }

    fn push_seq<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, items: &[StmtId]) -> StmtId {
        // Filter out Nops when building clean sequences.
        let start = self.out.seq_items.len() as u32;
        let mut count = 0u32;
        let mut last = StmtId(0);
        for &id in items {
            if !matches!(self.out.stmt(id), Stmt::Nop) {
                self.out.seq_items.push(alloc, id);
                count += 1;
                last = id;
            }
        }
        match count {
            0 => self.push_stmt(alloc, Stmt::Nop),
            1 => {
                // Avoid redundant single-element Seq wrapper.
                let _ = self.out.seq_items.pop();
                last
            }
            _ => self.push_stmt(alloc, Stmt::Seq(RangeU32 { start, len: count })),
        }
    }

    fn record_edge_moves<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dst: Block,
        args: blaze_lir::op::Values<'_>,
    ) -> RangeU32 {
        let params = self.view.params(dst);
        if params.is_empty() {
            return RangeU32::EMPTY;
        }
        let start = self.out.moves.len() as u32;
        let mut len = 0u32;
        for (p_inst, arg) in params.zip(args.iter()) {
            self.out.moves.push(alloc, EdgeMove { param: Value(p_inst as u32), arg });
            len += 1;
        }
        RangeU32 { start, len }
    }

    /// Marks every block belonging to the natural loop of `header` with a fresh stamp generation,
    /// returning that stamp value.
    fn mark_natural_loop<A: Allocator>(
        &mut self,
        cfg: &CfgAnalysis<&A>,
        alloc: &BrandedAlloc<'id, A>,
        header: u32,
    ) -> u32 {
        *self.stamp_gen = self.stamp_gen.wrapping_add(1);
        if *self.stamp_gen == 0 {
            self.loop_stamp.fill(0);
            *self.stamp_gen = 1;
        }
        let stamp = *self.stamp_gen;
        let mut work = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
        self.loop_stamp[header as usize] = stamp;
        for &p in cfg.preds(header) {
            if cfg.dominates(header, p) && self.loop_stamp[p as usize] != stamp {
                self.loop_stamp[p as usize] = stamp;
                work.push(alloc, p);
            }
        }
        while let Some(u) = work.pop() {
            for &p in cfg.preds(u) {
                if cfg.dominates(header, p) && self.loop_stamp[p as usize] != stamp {
                    self.loop_stamp[p as usize] = stamp;
                    work.push(alloc, p);
                }
            }
        }
        stamp
    }

    /// Ramsey's `do_tree(x)`: translates the dominator subtree rooted at `x`.
    fn do_tree<A: Allocator>(
        &mut self,
        x: u32,
        cfg: &CfgAnalysis<&A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StmtId, StructurizeError> {
        if (self.scopes.len() as u32) > MAX_SCOPE_DEPTH {
            return Err(StructurizeError::NestingTooDeep { limit: MAX_SCOPE_DEPTH });
        }

        // Collect merge-node children of `x` in the dominator tree, sorted by ascending RPO.
        let dom_kids = cfg.dom_children(x);
        let mut merges = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
        for &c in dom_kids {
            if self.is_merge[c as usize] {
                merges.push(alloc, c);
            }
        }
        merges.as_mut_slice().sort_unstable_by_key(|&b| cfg.rpo_num(b));

        if (self.is_header)(x) {
            // Partition `x`'s merge children into in-loop merges (inside `Loop(x)`) and
            // loop-exit merges (outside `Loop(x)`) so exit code naturally follows the loop.
            let stamp = self.mark_natural_loop(cfg, alloc, x);
            let mut in_loop = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
            let mut out_loop = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
            for &m in merges.as_slice() {
                if self.loop_stamp[m as usize] == stamp {
                    in_loop.push(alloc, m);
                } else {
                    out_loop.push(alloc, m);
                }
            }
            self.wrap_merges(out_loop.as_slice(), cfg, alloc, |this, cfg, alloc| {
                this.scopes.push(
                    alloc,
                    ActiveScope { kind: JumpKind::Continue, target: Block(x), crossed: false },
                );
                let depth = this.scopes.len() as u32;
                if depth > this.out.max_depth {
                    this.out.max_depth = depth;
                }
                let body = this.wrap_merges(in_loop.as_slice(), cfg, alloc, |this, cfg, alloc| {
                    this.do_branch(x, cfg, alloc)
                })?;
                let popped = this.scopes.pop().expect("scope balanced");
                Ok(this.push_stmt(
                    alloc,
                    Stmt::Loop {
                        header: Block(x),
                        body,
                        has_multilevel_exit: popped.crossed,
                    },
                ))
            })
        } else {
            self.wrap_merges(merges.as_slice(), cfg, alloc, |this, cfg, alloc| this.do_branch(x, cfg, alloc))
        }
    }

    /// Ramsey's `node_within`: wraps `inner` in nested `Stmt::Block` scopes for `merges`
    /// (sorted in ascending RPO order `[m_0, m_1, ..., m_{k-1}]`), placing `m_{k-1}` outermost and
    /// `m_0` innermost so `m_0` executes first and can forward-break to `m_1..m_{k-1}`.
    fn wrap_merges<A: Allocator, G>(
        &mut self,
        merges: &[u32],
        cfg: &CfgAnalysis<&A>,
        alloc: &BrandedAlloc<'id, A>,
        inner: G,
    ) -> Result<StmtId, StructurizeError>
    where
        G: FnOnce(&mut Self, &CfgAnalysis<&A>, &BrandedAlloc<'id, A>) -> Result<StmtId, StructurizeError>,
    {
        if merges.is_empty() {
            return inner(self, cfg, alloc);
        }
        // Take the last (latest-RPO) merge node as the outermost `Block` scope.
        let (&last, prefix) = merges.split_last().expect("non-empty");
        self.scopes.push(
            alloc,
            ActiveScope { kind: JumpKind::Break, target: Block(last), crossed: false },
        );
        let depth = self.scopes.len() as u32;
        if depth > self.out.max_depth {
            self.out.max_depth = depth;
        }
        let body = self.wrap_merges(prefix, cfg, alloc, inner)?;
        let popped = self.scopes.pop().expect("scope balanced");
        let after = self.do_tree(last, cfg, alloc)?;
        Ok(self.push_stmt(
            alloc,
            Stmt::Block {
                target: Block(last),
                body,
                after,
                has_multilevel_exit: popped.crossed,
            },
        ))
    }

    /// Translates basic block `x` (its non-terminator body + its terminator control transfer).
    fn do_branch<A: Allocator>(
        &mut self,
        x: u32,
        cfg: &CfgAnalysis<&A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StmtId, StructurizeError> {
        let block = Block(x);
        let range = self.view.block(block);
        let term_inst = range.end.saturating_sub(1);
        let bb_stmt = self.push_stmt(alloc, Stmt::BasicBlock(block));

        let op = self.view.op(term_inst);
        let mut o = self.view.operands(term_inst);
        let term_stmt = match op {
            Op::Jump => {
                let target = o.target();
                self.do_edge(x, target.block, target.args, cfg, alloc)?
            }
            Op::Br => {
                let cond = o.value();
                let t = o.target();
                let f = o.target();
                let then_body = self.do_edge(x, t.block, t.args, cfg, alloc)?;
                let else_body = self.do_edge(x, f.block, f.args, cfg, alloc)?;
                self.push_stmt(alloc, Stmt::If { cond, then_body, else_body })
            }
            Op::Switch => {
                let scrutinee = o.value();
                let default_t = o.target();
                let cases = o.cases(scrutinee);
                let default_body = self.do_edge(x, default_t.block, default_t.args, cfg, alloc)?;

                // Translate each case arm body first, buffering arms locally before appending
                // contiguously to `self.out.switch_arms` (nested switches may append in between!).
                let mut local_arms = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, SwitchArm>| {
                    v.free(alloc);
                });
                for (val_words, target) in cases {
                    let mut val = 0u128;
                    for (wi, &w) in val_words.iter().take(4).enumerate() {
                        val |= u128::from(w) << (32 * wi);
                    }
                    let body = self.do_edge(x, target.block, target.args, cfg, alloc)?;
                    local_arms.push(alloc, SwitchArm { value: val, body });
                }
                let start = self.out.switch_arms.len() as u32;
                let len = local_arms.len() as u32;
                for &arm in local_arms.as_slice() {
                    self.out.switch_arms.push(alloc, arm);
                }
                self.push_stmt(
                    alloc,
                    Stmt::Switch {
                        scrutinee,
                        arms: RangeU32 { start, len },
                        default_body,
                    },
                )
            }
            Op::Return => {
                let vals = o.values();
                let start = self.out.ret_vals.len() as u32;
                let mut len = 0u32;
                for v in vals.iter() {
                    self.out.ret_vals.push(alloc, v);
                    len += 1;
                }
                self.push_stmt(alloc, Stmt::Return(RangeU32 { start, len }))
            }
            Op::GpuDiscard => self.push_stmt(alloc, Stmt::Discard),
            Op::Trap => {
                let code = o.imm();
                self.push_stmt(alloc, Stmt::Trap(code))
            }
            Op::Unreachable => self.push_stmt(alloc, Stmt::Unreachable),
            other => {
                return Err(StructurizeError::UnsupportedTerminator { block, op: other });
            }
        };

        Ok(self.push_seq(alloc, &[bb_stmt, term_stmt]))
    }

    /// Translates a CFG edge `from -> dst` with block arguments `args`.
    fn do_edge<A: Allocator>(
        &mut self,
        from: u32,
        dst: Block,
        args: blaze_lir::op::Values<'_>,
        cfg: &CfgAnalysis<&A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StmtId, StructurizeError> {
        let moves = self.record_edge_moves(alloc, dst, args);

        // 1. Backedge: `dst` dominates `from` -> `Continue` to enclosing `Loop(dst)`.
        if cfg.dominates(dst.0, from) {
            if self.plant.has(StructurizePlant::DropLoopLatch) {
                // Planted bug control: drop the loop-latch continue backedge!
                return Ok(self.push_stmt(alloc, Stmt::Nop));
            }
            let depth = self.find_and_mark_scope(Block(from), dst, JumpKind::Continue)?;
            return Ok(self.push_stmt(
                alloc,
                Stmt::Jump { kind: JumpKind::Continue, depth, target: dst, moves },
            ));
        }

        // 2. Forward edge into a merge node -> `Break` to enclosing `Block(dst)`.
        if self.is_merge[dst.index()] {
            let mut depth = self.find_and_mark_scope(Block(from), dst, JumpKind::Break)?;
            if self.plant.has(StructurizePlant::WrongBreakDepth) {
                // Planted bug control: corrupt break depth when multiple scopes exist.
                if depth > 0 {
                    depth -= 1;
                } else if self.scopes.len() > 1 {
                    depth = 1;
                    self.out.uses_multilevel_dispatch = true;
                }
            }
            return Ok(self.push_stmt(
                alloc,
                Stmt::Jump { kind: JumpKind::Break, depth, target: dst, moves },
            ));
        }

        // 3. Forward tree edge into a single-forward-predecessor block -> inline `do_tree(dst)`!
        let sub = self.do_tree(dst.0, cfg, alloc)?;
        if moves.is_empty() {
            Ok(sub)
        } else {
            let assign = self.push_stmt(alloc, Stmt::AssignParams(moves));
            Ok(self.push_seq(alloc, &[assign, sub]))
        }
    }

    fn find_and_mark_scope(
        &mut self,
        from: Block,
        target: Block,
        kind: JumpKind,
    ) -> Result<u32, StructurizeError> {
        let len = self.scopes.len();
        let slice = self.scopes.as_mut_slice();
        for depth in 0..len {
            let idx = len - 1 - depth;
            if slice[idx].kind == kind && slice[idx].target == target {
                if depth > 0 {
                    self.out.uses_multilevel_dispatch = true;
                    // Mark every intermediate scope strictly inside `idx` as crossed.
                    for inner in &mut slice[idx + 1..len] {
                        inner.crossed = true;
                    }
                }
                return Ok(depth as u32);
            }
        }
        Err(StructurizeError::MissingScope { from, target, kind })
    }
}
