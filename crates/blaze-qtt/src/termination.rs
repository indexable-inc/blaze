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
//! 4. Every recursive path eventually decreases lexicographically. At each tuple position,
//!    remove strictly decreasing edges and reconsider only the remaining cycles, thereby
//!    accepting multi-argument lexicographic recursion like Ackermann `(m, n)` and well-founded
//!    mutual recursion while rejecting any non-decreasing cycle with
//!    [`TerminationError::NonDecreasingCycle`].

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use crate::refine::{LinExpr, MAX_ASSUMPTIONS, PredArena, PredId, RefPred, VarNames};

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
        Self { domains: [d0, MeasureDomain::Nat, MeasureDomain::Nat, MeasureDomain::Nat], arity: 1 }
    }

    /// Two-component lexicographic `decreases(m1, m2)` measure (e.g., Ackermann `(m, n)`).
    #[inline]
    #[must_use]
    pub const fn pair(d0: MeasureDomain, d1: MeasureDomain) -> Self {
        Self { domains: [d0, d1, MeasureDomain::Nat, MeasureDomain::Nat], arity: 2 }
    }

    /// Constructs a measure tuple from a slice of up to [`MAX_MEASURE_ARITY`] domains.
    pub fn from_slice(slice: &[MeasureDomain]) -> Result<Self, TerminationError> {
        if slice.len() > MAX_MEASURE_ARITY {
            return Err(TerminationError::CapacityExceeded);
        }
        let mut domains = [MeasureDomain::Nat; MAX_MEASURE_ARITY];
        for (out, &dom) in domains.iter_mut().zip(slice) {
            *out = dom;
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
        self.domains.get(..self.arity()).unwrap_or_default()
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
        for ((out, guard), &(rel, is_guarded)) in rels.iter_mut().zip(&mut guarded).zip(components) {
            *out = rel;
            *guard = is_guarded;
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
    /// A natural measure comparison lacks a non-negativity proof (`>= 0`).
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
///
/// The producer must include every call site (including nested calls) and every possible
/// indirect target. Relations and guards are proof inputs supplied by the producer.
/// A rejected insertion invalidates the graph so a truncated prefix cannot be certified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermGraph {
    funcs: [FuncTermDecl; MAX_TERM_FUNCS],
    func_count: usize,
    calls: [CallEdgeSpec; MAX_TERM_CALLS],
    call_count: usize,
    insertion_error: Option<TerminationError>,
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
            insertion_error: None,
        }
    }

    /// Registers a function declaration.
    pub fn add_func(&mut self, decl: FuncTermDecl) -> Result<(), TerminationError> {
        if let Some(error) = self.insertion_error {
            return Err(error);
        }
        if self.find_func_idx(decl.id).is_some() {
            let error = TerminationError::DuplicateFuncId { func_id: decl.id };
            self.insertion_error = Some(error);
            return Err(error);
        }
        let Some(slot) = self.funcs.get_mut(self.func_count) else {
            self.insertion_error = Some(TerminationError::CapacityExceeded);
            return Err(TerminationError::CapacityExceeded);
        };
        *slot = decl;
        self.func_count += 1;
        Ok(())
    }

    /// Registers a call edge between two functions.
    pub fn add_call(&mut self, edge: CallEdgeSpec) -> Result<(), TerminationError> {
        if let Some(error) = self.insertion_error {
            return Err(error);
        }
        let Some(slot) = self.calls.get_mut(self.call_count) else {
            self.insertion_error = Some(TerminationError::CapacityExceeded);
            return Err(TerminationError::CapacityExceeded);
        };
        *slot = edge;
        self.call_count += 1;
        Ok(())
    }

    fn find_func_idx(&self, id: FuncId) -> Option<usize> {
        self.funcs.iter().take(self.func_count).position(|decl| decl.id == id)
    }
}

impl Default for TermGraph {
    fn default() -> Self {
        Self::new()
    }
}

// Non-reflexive closure: a diagonal bit witnesses a nonempty cycle.
fn transitive_closure(mut reach: [u64; MAX_TERM_FUNCS], n: usize) -> Result<[u64; MAX_TERM_FUNCS], TerminationError> {
    let rows = reach.get_mut(..n).ok_or(TerminationError::CapacityExceeded)?;
    for k in 0..n {
        let via = *rows.get(k).ok_or(TerminationError::CapacityExceeded)?;
        for row in rows.iter_mut() {
            if *row & (1u64 << k) != 0 {
                *row |= via;
            }
        }
    }
    Ok(reach)
}

/// Checks termination across `graph`.
///
/// - [`FnMode::Runtime`] functions are explicitly skipped (allowed to loop or recurse freely).
/// - [`FnMode::Ghost`], [`FnMode::Proof`], and [`FnMode::PureTotal`] functions must have no
///   unbounded loops, must not call `Runtime` functions, and every cycle must strictly decrease
///   lexicographically over a well-founded `decreases(...)` measure.
#[must_use = "termination check results must be inspected"]
pub fn check_termination(graph: &TermGraph) -> Result<TerminationReport, TerminationError> {
    if let Some(error) = graph.insertion_error {
        return Err(error);
    }
    let n = graph.func_count;
    let mut total_fns_checked = 0usize;
    let mut skipped_runtime_fns = 0usize;

    // 1. Validate per-function mode and unbounded-loop rules.
    let funcs = graph.funcs.get(..n).ok_or(TerminationError::CapacityExceeded)?;
    let calls = graph.calls.get(..graph.call_count).ok_or(TerminationError::CapacityExceeded)?;
    for decl in funcs {
        if decl.mode.requires_termination() {
            if decl.has_unbounded_loop {
                return Err(TerminationError::UnboundedLoopInTotalFn { func_id: decl.id });
            }
            total_fns_checked += 1;
        } else {
            skipped_runtime_fns += 1;
        }
    }

    // 2. Validate call edges and build total-subgraph adjacency bitsets.
    let mut adj = [0u64; MAX_TERM_FUNCS];
    let mut endpoints = [None; MAX_TERM_CALLS];
    for (edge, endpoint) in calls.iter().zip(&mut endpoints) {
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
        let caller_total = funcs.get(u).ok_or(TerminationError::CapacityExceeded)?.mode.requires_termination();
        let callee_total = funcs.get(v).ok_or(TerminationError::CapacityExceeded)?.mode.requires_termination();
        if caller_total && !callee_total {
            return Err(TerminationError::TotalCallsNonTotal {
                caller: edge.caller,
                callee: edge.callee,
            });
        }
        if caller_total && callee_total {
            *endpoint = Some((u, v));
            *adj.get_mut(u).ok_or(TerminationError::CapacityExceeded)? |= 1u64 << v;
        }
    }

    // 3. Warshall transitive closure over the total-function call graph.
    let mut reach = transitive_closure(adj, n)?;

    // 4. Identify cyclic total functions and verify SCC measure compatibility.
    let mut cyclic_total_fns_proved = 0usize;
    for (u, (decl, &row)) in funcs.iter().zip(&reach).enumerate() {
        if decl.mode.requires_termination() && (row & (1u64 << u)) != 0 {
            if decl.decreases.arity() == 0 {
                return Err(TerminationError::MissingDecreasesMeasure {
                    func_id: decl.id,
                });
            }
            cyclic_total_fns_proved += 1;
        }
    }

    // 5. Retain individual call sites. Parallel calls can have different proofs.
    let mut recursive_edges_verified = 0usize;
    for (edge, endpoint) in calls.iter().zip(&mut endpoints) {
        if let Some((src, dst)) = *endpoint {
            if *reach.get(dst).ok_or(TerminationError::CapacityExceeded)? & (1u64 << src) == 0 {
                *endpoint = None;
            } else {
                // Equality along all internal edges implies equality across the SCC.
                let measure = funcs.get(src).ok_or(TerminationError::CapacityExceeded)?.decreases;
                if measure != funcs.get(dst).ok_or(TerminationError::CapacityExceeded)?.decreases || edge.arity() != measure.arity() {
                    return Err(TerminationError::IncompatibleMutualMeasure {
                        func_a: edge.caller,
                        func_b: edge.callee,
                    });
                }
                recursive_edges_verified += 1;
            }
        }
    }

    // 6. An infinite path eventually stays inside an SCC. Within that SCC this
    // component never increases, so guarded strict steps occur only finitely often.
    // Any infinite suffix must therefore cycle using only the weak edges. Recompute
    // SCCs before examining the next component: even an unknown suffix is harmless
    // on a path that must cross a strict edge to repeat.
    for component in 0..MAX_MEASURE_ARITY {
        if !reach.iter().take(n).enumerate().any(|(idx, &row)| row & (1u64 << idx) != 0) {
            break;
        }
        let mut weak = [0u64; MAX_TERM_FUNCS];
        for (edge, endpoint) in calls.iter().zip(&mut endpoints) {
            if let Some((src, dst)) = *endpoint {
                if *reach.get(dst).ok_or(TerminationError::CapacityExceeded)? & (1u64 << src) == 0 {
                    *endpoint = None;
                } else {
                    if component >= edge.arity() {
                        return Err(TerminationError::NonDecreasingCycle { func_id: edge.caller });
                    }
                    let relation = *edge.rels.get(component).ok_or(TerminationError::CapacityExceeded)?;
                    if relation != MeasureRel::Unknown
                        && funcs.get(src).ok_or(TerminationError::CapacityExceeded)?.decreases.domains().get(component).ok_or(TerminationError::CapacityExceeded)? == &MeasureDomain::Nat
                        && !*edge.guarded.get(component).ok_or(TerminationError::CapacityExceeded)?
                    {
                        return Err(TerminationError::UnguardedNatMeasure {
                            caller: edge.caller,
                            callee: edge.callee,
                            component: u8::try_from(component)
                                .map_err(|_| TerminationError::CapacityExceeded)?,
                        });
                    }
                    match relation {
                        MeasureRel::StrictLt => *endpoint = None,
                        MeasureRel::Leq => *weak.get_mut(src).ok_or(TerminationError::CapacityExceeded)? |= 1u64 << dst,
                        MeasureRel::Unknown => {
                            return Err(TerminationError::NonDecreasingCycle { func_id: edge.caller });
                        }
                    }
                }
            }
        }
        reach = transitive_closure(weak, n)?;
    }
    for (idx, (decl, &row)) in funcs.iter().zip(&reach).enumerate() {
        if row & (1u64 << idx) != 0 {
            return Err(TerminationError::NonDecreasingCycle { func_id: decl.id });
        }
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
/// Reuses one free predicate slot and leaves the arena unchanged.
#[must_use = "derived measure relation must be inspected"]
pub fn derive_nat_measure_rel(
    arena: &mut PredArena,
    assumptions: &[PredId],
    caller_expr: &LinExpr,
    callee_expr: &LinExpr,
) -> (MeasureRel, bool) {
    if assumptions.len() > MAX_ASSUMPTIONS {
        return (MeasureRel::Unknown, false);
    }

    let names = VarNames::new();
    let mut prove = |pred: RefPred| arena.prove_temporary(assumptions, &pred, &names);

    let zero = LinExpr::zero();
    let Ok(caller_guard) = prove(RefPred::Ge(*caller_expr, zero)) else {
        return (MeasureRel::Unknown, false);
    };
    let Ok(callee_guard) = prove(RefPred::Ge(*callee_expr, zero)) else {
        return (MeasureRel::Unknown, false);
    };
    let guarded = caller_guard && callee_guard;
    match prove(RefPred::Lt(*callee_expr, *caller_expr)) {
        Err(_) => (MeasureRel::Unknown, false),
        Ok(true) => (MeasureRel::StrictLt, guarded),
        Ok(false) => match prove(RefPred::Le(*callee_expr, *caller_expr)) {
            Err(_) => (MeasureRel::Unknown, false),
            Ok(true) => (MeasureRel::Leq, guarded),
            Ok(false) => (MeasureRel::Unknown, guarded),
        },
    }
}
