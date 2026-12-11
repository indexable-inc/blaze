//! Opt-In Structural & Well-Founded Termination Checker.
//!
//! Enforced **strictly** on [`FnMode::Ghost`], [`FnMode::Proof`], and [`FnMode::PureTotal`]
//! functions, while explicitly skipping [`FnMode::Runtime`] so actor `loop {}`s, OS drivers, and
//! reactive servers remain completely unrestricted.
//!
//! Verifies:
//! 1. No unbounded `loop {}` inside total (`Ghost`/`Proof`/`PureTotal`) functions.
//! 2. No calls from total functions into potentially diverging [`FnMode::Runtime`] functions.
//! 3. Every direct or mutually recursive SCC of total functions declares a compatible well-founded
//!    `decreases(m1, m2, ...)` measure tuple over [`MeasureDomain::Nat`] (guarded non-negative) or
//!    [`MeasureDomain::StructuralSubterm`].
//! 4. Every non-empty cycle in the SCC strictly decreases lexicographically (computed via exact
//!    Kleene-star closure over the `{Strict, Weak, Bad}` lexicographic relation semiring),
//!    accepting multi-argument lexicographic recursion like Ackermann `(m, n)` and well-founded
//!    mutual recursion while rejecting any non-decreasing cycle with
//!    [`TerminationError::NonDecreasingCycle`].

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use crate::refine::{DischargeResult, LinExpr, PredArena, PredId, VarNames, discharge};

/// Maximum number of functions checked in one termination call graph (fits in a `u64` bitset).
pub const MAX_TERM_FUNCS: usize = 64;
/// Maximum number of directed call edges in one termination call graph.
pub const MAX_TERM_CALLS: usize = 128;
/// Maximum number of components in a lexicographic `decreases(m1, ..., mk)` tuple.
pub const MAX_MEASURE_ARITY: usize = 4;

/// Unique function identifier within a [`TermGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FuncId(pub u16);

/// Execution mode governing whether termination checking is enforced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnMode {
    /// Erased ghost function (`0`-multiplicity) — termination REQUIRED.
    Ghost,
    /// Proof function (`proof fn`) — termination REQUIRED for logical soundness.
    Proof,
    /// Explicitly opt-in total pure function (`#[blaze::total]`) — termination REQUIRED.
    PureTotal,
    /// Normal runtime function (actors `loop {}`, drivers, services) — EXPLICITLY SKIPPED.
    Runtime,
}

impl FnMode {
    /// Returns `true` iff termination checking is enforced for this function mode.
    #[inline]
    #[must_use]
    pub const fn requires_termination(self) -> bool {
        match self {
            Self::Ghost | Self::Proof | Self::PureTotal => true,
            Self::Runtime => false,
        }
    }
}

/// Well-founded order domain for one component of a `decreases(...)` measure tuple.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MeasureDomain {
    /// Natural / non-negative integer (`u64`, `usize`, or refinement-guarded `i128 >= 0`).
    Nat,
    /// Structural subterm of an inductive algebraic data type (finite AST/ADT height).
    StructuralSubterm,
}

/// Tuple of well-founded measure domains declared by `decreases(m1, ..., mk)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeasureSpec {
    domains: [MeasureDomain; MAX_MEASURE_ARITY],
    arity: u8,
}

impl MeasureSpec {
    /// Empty measure (valid for non-recursive total functions and all `Runtime` functions).
    #[inline]
    #[must_use]
    pub const fn none() -> Self {
        Self {
            domains: [MeasureDomain::Nat; MAX_MEASURE_ARITY],
            arity: 0,
        }
    }

    /// Single-component `decreases(m1)` measure.
    #[inline]
    #[must_use]
    pub const fn single(d0: MeasureDomain) -> Self {
        let mut domains = [MeasureDomain::Nat; MAX_MEASURE_ARITY];
        domains[0] = d0;
        Self { domains, arity: 1 }
    }

    /// Two-component lexicographic `decreases(m1, m2)` measure (e.g., Ackermann `(m, n)`).
    #[inline]
    #[must_use]
    pub const fn pair(d0: MeasureDomain, d1: MeasureDomain) -> Self {
        let mut domains = [MeasureDomain::Nat; MAX_MEASURE_ARITY];
        domains[0] = d0;
        domains[1] = d1;
        Self { domains, arity: 2 }
    }

    /// Constructs a measure tuple from a slice of up to [`MAX_MEASURE_ARITY`] domains.
    pub fn from_slice(slice: &[MeasureDomain]) -> Result<Self, TerminationError> {
        if slice.len() > MAX_MEASURE_ARITY {
            return Err(TerminationError::CapacityExceeded);
        }
        let mut domains = [MeasureDomain::Nat; MAX_MEASURE_ARITY];
        for (idx, &dom) in slice.iter().enumerate() {
            domains[idx] = dom;
        }
        let arity = u8::try_from(slice.len()).map_err(|_| TerminationError::CapacityExceeded)?;
        Ok(Self { domains, arity })
    }

    /// Number of measure components (`0..=MAX_MEASURE_ARITY`).
    #[inline]
    #[must_use]
    pub fn arity(&self) -> usize {
        usize::from(self.arity)
    }

    /// Slice of declared measure domains.
    #[inline]
    #[must_use]
    pub fn domains(&self) -> &[MeasureDomain] {
        &self.domains[..usize::from(self.arity)]
    }
}

/// Comparison relation between a callee measure component and the caller's corresponding component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MeasureRel {
    /// Callee measure strictly decreases (`callee_m < caller_m`).
    StrictLt,
    /// Callee measure does not increase (`callee_m <= caller_m`).
    Leq,
    /// Relation is unknown or potentially increasing (e.g., `n + 1` or nested recursive call).
    Unknown,
}

/// Declaration of one function in a [`TermGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuncTermDecl {
    /// Unique function ID.
    pub id: FuncId,
    /// Human-readable function name.
    pub name: &'static str,
    /// Execution mode (`Ghost`, `Proof`, `PureTotal`, or `Runtime`).
    pub mode: FnMode,
    /// Declared `decreases(...)` measure tuple.
    pub decreases: MeasureSpec,
    /// True if the function body contains an unbounded `loop {}` or unmeasured `while`.
    pub has_unbounded_loop: bool,
}

impl FuncTermDecl {
    const EMPTY: Self = Self {
        id: FuncId(0),
        name: "",
        mode: FnMode::Runtime,
        decreases: MeasureSpec::none(),
        has_unbounded_loop: false,
    };
}

/// Directed recursive or non-recursive call edge annotated with component-wise measure relations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallEdgeSpec {
    /// Calling function ID.
    pub caller: FuncId,
    /// Called function ID.
    pub callee: FuncId,
    rels: [MeasureRel; MAX_MEASURE_ARITY],
    guarded: [bool; MAX_MEASURE_ARITY],
    arity: u8,
}

impl CallEdgeSpec {
    const EMPTY: Self = Self {
        caller: FuncId(0),
        callee: FuncId(0),
        rels: [MeasureRel::Unknown; MAX_MEASURE_ARITY],
        guarded: [false; MAX_MEASURE_ARITY],
        arity: 0,
    };

    /// Creates a non-recursive (or unmeasured runtime) call edge with empty measure relations.
    #[inline]
    #[must_use]
    pub const fn plain(caller: FuncId, callee: FuncId) -> Self {
        Self {
            caller,
            callee,
            rels: [MeasureRel::Unknown; MAX_MEASURE_ARITY],
            guarded: [false; MAX_MEASURE_ARITY],
            arity: 0,
        }
    }

    /// Creates a call edge with explicit `(MeasureRel, well_founded_guarded)` per measure component.
    pub fn with_measures(
        caller: FuncId,
        callee: FuncId,
        components: &[(MeasureRel, bool)],
    ) -> Result<Self, TerminationError> {
        if components.len() > MAX_MEASURE_ARITY {
            return Err(TerminationError::CapacityExceeded);
        }
        let mut rels = [MeasureRel::Unknown; MAX_MEASURE_ARITY];
        let mut guarded = [false; MAX_MEASURE_ARITY];
        for (idx, &(rel, is_guarded)) in components.iter().enumerate() {
            rels[idx] = rel;
            guarded[idx] = is_guarded;
        }
        let arity =
            u8::try_from(components.len()).map_err(|_| TerminationError::CapacityExceeded)?;
        Ok(Self {
            caller,
            callee,
            rels,
            guarded,
            arity,
        })
    }

    /// Number of measure components carried by this call edge.
    #[inline]
    #[must_use]
    pub fn arity(&self) -> usize {
        usize::from(self.arity)
    }
}

/// Typed diagnostic emitted when termination checking rejects a total function or cycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TerminationError {
    /// A total (`Ghost`/`Proof`/`PureTotal`) function contains an unbounded `loop {}`.
    UnboundedLoopInTotalFn {
        /// Function containing the unbounded loop.
        func_id: FuncId,
    },
    /// A total function calls a potentially diverging [`FnMode::Runtime`] function.
    TotalCallsNonTotal {
        /// Total caller function.
        caller: FuncId,
        /// Non-total `Runtime` callee function.
        callee: FuncId,
    },
    /// A recursive total function lacks a `decreases(...)` measure.
    MissingDecreasesMeasure {
        /// Recursive function missing a measure.
        func_id: FuncId,
    },
    /// Functions in the same mutually recursive SCC declare incompatible `decreases(...)` tuples.
    IncompatibleMutualMeasure {
        /// First function in the SCC.
        func_a: FuncId,
        /// Second function in the SCC (or call edge arity mismatch).
        func_b: FuncId,
    },
    /// A `MeasureDomain::Nat` strict decrease was claimed without proving non-negativity (`>= 0`).
    UnguardedNatMeasure {
        /// Calling function.
        caller: FuncId,
        /// Called function.
        callee: FuncId,
        /// Zero-based measure component index.
        component: u8,
    },
    /// A direct or mutually recursive cycle in a total function fails to strictly decrease.
    NonDecreasingCycle {
        /// A function participating in the non-decreasing cycle.
        func_id: FuncId,
    },
    /// Call edge references a function ID not registered in the [`TermGraph`].
    UnknownFunc {
        /// Unknown function ID.
        func_id: FuncId,
    },
    /// Registered two functions with the same [`FuncId`].
    DuplicateFuncId {
        /// Colliding function ID.
        func_id: FuncId,
    },
    /// Exceeded fixed `#![no_std]` graph capacity (`MAX_TERM_FUNCS` or `MAX_TERM_CALLS`).
    CapacityExceeded,
}

/// Summary produced by a successful [`check_termination`] run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TerminationReport {
    /// Number of `Ghost`/`Proof`/`PureTotal` functions verified terminating.
    pub total_fns_checked: usize,
    /// Number of cyclic/recursive total functions proved well-founded.
    pub cyclic_total_fns_proved: usize,
    /// Number of `FnMode::Runtime` functions explicitly skipped (unrestricted).
    pub skipped_runtime_fns: usize,
    /// Number of intra-SCC recursive call edges verified.
    pub recursive_edges_verified: usize,
}

/// Fixed-capacity call graph for opt-in termination verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermGraph {
    funcs: [FuncTermDecl; MAX_TERM_FUNCS],
    func_count: usize,
    calls: [CallEdgeSpec; MAX_TERM_CALLS],
    call_count: usize,
}

impl TermGraph {
    /// Creates an empty termination call graph.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            funcs: [FuncTermDecl::EMPTY; MAX_TERM_FUNCS],
            func_count: 0,
            calls: [CallEdgeSpec::EMPTY; MAX_TERM_CALLS],
            call_count: 0,
        }
    }

    /// Registers a function declaration.
    pub fn add_func(&mut self, decl: FuncTermDecl) -> Result<(), TerminationError> {
        if self.find_func_idx(decl.id).is_some() {
            return Err(TerminationError::DuplicateFuncId { func_id: decl.id });
        }
        if self.func_count >= MAX_TERM_FUNCS {
            return Err(TerminationError::CapacityExceeded);
        }
        self.funcs[self.func_count] = decl;
        self.func_count += 1;
        Ok(())
    }

    /// Registers a call edge between two functions.
    pub fn add_call(&mut self, edge: CallEdgeSpec) -> Result<(), TerminationError> {
        if self.call_count >= MAX_TERM_CALLS {
            return Err(TerminationError::CapacityExceeded);
        }
        self.calls[self.call_count] = edge;
        self.call_count += 1;
        Ok(())
    }

    fn find_func_idx(&self, id: FuncId) -> Option<usize> {
        let mut idx = 0usize;
        while idx < self.func_count {
            if self.funcs[idx].id == id {
                return Some(idx);
            }
            idx += 1;
        }
        None
    }
}

impl Default for TermGraph {
    fn default() -> Self {
        Self::new()
    }
}

/// Exact 3-element lexicographic relation semiring over a fixed measure tuple:
/// - `Strict`: `callee <_{lex} caller`
/// - `Weak`: `callee <=_{lex} caller` (not strictly decreasing)
/// - `Bad`: unknown or potentially increasing
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LexEdge {
    Strict,
    Weak,
    Bad,
}

impl LexEdge {
    /// Path composition (`a ; b`): transitivity of `<_{lex}` and `<=_{lex}`.
    #[inline]
    const fn compose(self, next: Self) -> Self {
        match (self, next) {
            (Self::Bad, Self::Strict | Self::Weak | Self::Bad)
            | (Self::Strict | Self::Weak, Self::Bad) => Self::Bad,
            (Self::Strict, Self::Strict | Self::Weak) | (Self::Weak, Self::Strict) => Self::Strict,
            (Self::Weak, Self::Weak) => Self::Weak,
        }
    }

    /// Worst-case path union (`a ⊔ b`) across alternative paths between the same pair of nodes.
    #[inline]
    const fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bad, Self::Strict | Self::Weak | Self::Bad)
            | (Self::Strict | Self::Weak, Self::Bad) => Self::Bad,
            (Self::Weak, Self::Strict | Self::Weak) | (Self::Strict, Self::Weak) => Self::Weak,
            (Self::Strict, Self::Strict) => Self::Strict,
        }
    }
}

fn classify_call_edge(
    caller_decl: &FuncTermDecl,
    edge: &CallEdgeSpec,
) -> Result<LexEdge, TerminationError> {
    let arity = caller_decl.decreases.arity();
    if edge.arity() != arity {
        return Err(TerminationError::IncompatibleMutualMeasure {
            func_a: edge.caller,
            func_b: edge.callee,
        });
    }
    let mut idx = 0usize;
    while idx < arity {
        match edge.rels[idx] {
            MeasureRel::StrictLt => {
                if caller_decl.decreases.domains[idx] == MeasureDomain::Nat && !edge.guarded[idx] {
                    let comp = u8::try_from(idx).unwrap_or(0);
                    return Err(TerminationError::UnguardedNatMeasure {
                        caller: edge.caller,
                        callee: edge.callee,
                        component: comp,
                    });
                }
                // Strict decrease at index `idx` dominates all subsequent components `> idx`.
                return Ok(LexEdge::Strict);
            }
            MeasureRel::Leq => {
                idx += 1;
            }
            MeasureRel::Unknown => {
                return Ok(LexEdge::Bad);
            }
        }
    }
    Ok(LexEdge::Weak)
}

/// Checks termination across `graph`.
///
/// - [`FnMode::Runtime`] functions are explicitly skipped (allowed to loop or recurse freely).
/// - [`FnMode::Ghost`], [`FnMode::Proof`], and [`FnMode::PureTotal`] functions must have no
///   unbounded loops, must not call `Runtime` functions, and every cycle must strictly decrease
///   lexicographically over a well-founded `decreases(...)` measure.
#[must_use = "termination check results must be inspected"]
pub fn check_termination(graph: &TermGraph) -> Result<TerminationReport, TerminationError> {
    let n = graph.func_count;
    let mut total_fns_checked = 0usize;
    let mut skipped_runtime_fns = 0usize;

    // 1. Validate per-function mode and unbounded-loop rules.
    let mut i = 0usize;
    while i < n {
        let decl = graph.funcs[i];
        if decl.mode.requires_termination() {
            if decl.has_unbounded_loop {
                return Err(TerminationError::UnboundedLoopInTotalFn { func_id: decl.id });
            }
            total_fns_checked += 1;
        } else {
            skipped_runtime_fns += 1;
        }
        i += 1;
    }

    // 2. Validate call edges and build total-subgraph adjacency bitsets.
    let mut adj = [0u64; MAX_TERM_FUNCS];
    let mut e_idx = 0usize;
    while e_idx < graph.call_count {
        let edge = graph.calls[e_idx];
        let Some(u) = graph.find_func_idx(edge.caller) else {
            return Err(TerminationError::UnknownFunc {
                func_id: edge.caller,
            });
        };
        let Some(v) = graph.find_func_idx(edge.callee) else {
            return Err(TerminationError::UnknownFunc {
                func_id: edge.callee,
            });
        };
        let caller_total = graph.funcs[u].mode.requires_termination();
        let callee_total = graph.funcs[v].mode.requires_termination();
        if caller_total && !callee_total {
            return Err(TerminationError::TotalCallsNonTotal {
                caller: edge.caller,
                callee: edge.callee,
            });
        }
        if caller_total && callee_total {
            adj[u] |= 1u64 << v;
        }
        e_idx += 1;
    }

    // 3. Warshall transitive closure over the total-function call graph.
    let mut reach = adj;
    let mut k = 0usize;
    while k < n {
        let k_bit = 1u64 << k;
        let rk = reach[k];
        let mut u = 0usize;
        while u < n {
            if (reach[u] & k_bit) != 0 {
                reach[u] |= rk;
            }
            u += 1;
        }
        k += 1;
    }

    // 4. Identify cyclic total functions and verify SCC measure compatibility.
    let mut cyclic = [false; MAX_TERM_FUNCS];
    let mut cyclic_total_fns_proved = 0usize;
    let mut u = 0usize;
    while u < n {
        if graph.funcs[u].mode.requires_termination() && (reach[u] & (1u64 << u)) != 0 {
            if graph.funcs[u].decreases.arity() == 0 {
                return Err(TerminationError::MissingDecreasesMeasure {
                    func_id: graph.funcs[u].id,
                });
            }
            cyclic[u] = true;
            cyclic_total_fns_proved += 1;
        }
        u += 1;
    }

    let mut a = 0usize;
    while a < n {
        if cyclic[a] {
            let mut b = a + 1;
            while b < n {
                if cyclic[b]
                    && (reach[a] & (1u64 << b)) != 0
                    && (reach[b] & (1u64 << a)) != 0
                    && graph.funcs[a].decreases != graph.funcs[b].decreases
                {
                    return Err(TerminationError::IncompatibleMutualMeasure {
                        func_a: graph.funcs[a].id,
                        func_b: graph.funcs[b].id,
                    });
                }
                b += 1;
            }
        }
        a += 1;
    }

    // 5. Populate intra-SCC lexicographic relation matrix.
    let mut mat: [[Option<LexEdge>; MAX_TERM_FUNCS]; MAX_TERM_FUNCS] = [[None; MAX_TERM_FUNCS]; MAX_TERM_FUNCS];
    let mut recursive_edges_verified = 0usize;
    let mut c_idx = 0usize;
    while c_idx < graph.call_count {
        let edge = graph.calls[c_idx];
        let Some(u_idx) = graph.find_func_idx(edge.caller) else {
            return Err(TerminationError::UnknownFunc {
                func_id: edge.caller,
            });
        };
        let Some(v_idx) = graph.find_func_idx(edge.callee) else {
            return Err(TerminationError::UnknownFunc {
                func_id: edge.callee,
            });
        };
        if cyclic[u_idx]
            && cyclic[v_idx]
            && (reach[u_idx] & (1u64 << v_idx)) != 0
            && (reach[v_idx] & (1u64 << u_idx)) != 0
        {
            let lex = classify_call_edge(&graph.funcs[u_idx], &edge)?;
            mat[u_idx][v_idx] = match mat[u_idx][v_idx] {
                Some(existing) => Some(existing.union(lex)),
                None => Some(lex),
            };
            recursive_edges_verified += 1;
        }
        c_idx += 1;
    }

    // 6. Kleene-star closure over each SCC in `{Strict, Weak, Bad}`.
    let mut mid = 0usize;
    while mid < n {
        if cyclic[mid] {
            let mut src = 0usize;
            while src < n {
                if cyclic[src]
                    && let Some(sm) = mat[src][mid]
                {
                    let mut dst = 0usize;
                    while dst < n {
                        if cyclic[dst]
                            && let Some(md) = mat[mid][dst]
                        {
                            let direct = sm.compose(md);
                            let via = match mat[mid][mid] {
                                Some(mm) => direct.union(sm.compose(mm).compose(md)),
                                None => direct,
                            };
                            mat[src][dst] = match mat[src][dst] {
                                Some(cur) => Some(cur.union(via)),
                                None => Some(via),
                            };
                        }
                        dst += 1;
                    }
                }
                src += 1;
            }
        }
        mid += 1;
    }

    // 7. Every cyclic total function must have strictly decreasing self-closure.
    let mut chk = 0usize;
    while chk < n {
        if cyclic[chk] && mat[chk][chk] != Some(LexEdge::Strict) {
            return Err(TerminationError::NonDecreasingCycle {
                func_id: graph.funcs[chk].id,
            });
        }
        chk += 1;
    }

    Ok(TerminationReport {
        total_fns_checked,
        cyclic_total_fns_proved,
        skipped_runtime_fns,
        recursive_edges_verified,
    })
}

/// Bridges the refinement solver ([`crate::refine::discharge`]) into the termination checker:
/// automatically proves whether `callee_expr < caller_expr` (`StrictLt`) or
/// `callee_expr <= caller_expr` (`Leq`), and whether both measures are provably non-negative
/// (`well_founded_guarded == true`) under `assumptions`.
#[must_use = "derived measure relation must be inspected"]
pub fn derive_nat_measure_rel(
    arena: &mut PredArena,
    assumptions: &[PredId],
    caller_expr: &LinExpr,
    callee_expr: &LinExpr,
) -> (MeasureRel, bool) {
    let names = VarNames::new();
    let zero = LinExpr::zero();

    let caller_nonneg = arena
        .ge(*caller_expr, zero)
        .ok()
        .and_then(|g| discharge(arena, assumptions, g, &names).ok())
        .is_some_and(|r| matches!(r, DischargeResult::Proved(_)));

    let callee_nonneg = arena
        .ge(*callee_expr, zero)
        .ok()
        .and_then(|g| discharge(arena, assumptions, g, &names).ok())
        .is_some_and(|r| matches!(r, DischargeResult::Proved(_)));

    let guarded = caller_nonneg && callee_nonneg;

    let strict_lt = arena
        .lt(*callee_expr, *caller_expr)
        .ok()
        .and_then(|g| discharge(arena, assumptions, g, &names).ok())
        .is_some_and(|r| matches!(r, DischargeResult::Proved(_)));
    if strict_lt {
        return (MeasureRel::StrictLt, guarded);
    }

    let weak_le = arena
        .le(*callee_expr, *caller_expr)
        .ok()
        .and_then(|g| discharge(arena, assumptions, g, &names).ok())
        .is_some_and(|r| matches!(r, DischargeResult::Proved(_)));
    if weak_le {
        return (MeasureRel::Leq, guarded);
    }

    (MeasureRel::Unknown, guarded)
}
